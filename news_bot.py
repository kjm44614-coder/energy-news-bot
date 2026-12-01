"""
에너지 뉴스 → 텔레그램 채널 자동 게시 봇

흐름: 소스별 RSS 수집 → 키워드/하위주제 분류 → 중복 제거(seen.json) → 텔레그램 전송
환경변수:
  TELEGRAM_BOT_TOKEN  (필수) BotFather에서 받은 토큰
  TELEGRAM_CHAT_ID    (필수) 채널 @username 또는 -100xxxxxxxxxx
  CLAUDE_CODE_OAUTH_TOKEN (권장) Claude Pro 구독 토큰(claude setup-token). 있으면 기사 본문을 읽고
                          '✔ 핵심 / ✔ 키워드'를 한국어로 작성. 1회 실행마다 Claude를 한 번만 호출함
"""
import os
import re
import json
import time
import hashlib
import html
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta
from urllib.parse import quote

import feedparser
import requests

BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID")
CLAUDE_TOKEN = os.environ.get("CLAUDE_CODE_OAUTH_TOKEN")

SEEN_FILE = "seen.json"
LOOKBACK_HOURS = 3      # 이 시간보다 오래된 기사는 무시
MAX_PER_RUN = 15        # 1회 실행당 최대 게시 수 (첫 실행 폭주 방지)
SEND_INTERVAL = 30       # 메시지 간 대기(초) - 텔레그램 rate limit 대응
HEADERS = {"User-Agent": "Mozilla/5.0 (energy-news-bot)"}
BROWSER_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,application/rss+xml,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}
SUMMARY_MODEL = "haiku"              # 요약에 쓰는 Claude 모델 (Pro 사용량을 아끼려고 가장 가벼운 모델)
MAX_ARTICLE_CHARS = 4000             # 기사당 Claude에 넘기는 본문 최대 글자 수
RUN_BUDGET_SEC = 15 * 60             # 봇 1회 실행 시간 예산(초). GitHub 실행 제한(20분) 전에 스스로 마무리
FETCH_WORKERS = 8                    # 매체·기사 본문을 동시에 몇 개씩 가져올지
SHOW_SOURCE = True                  # True로 바꾸면 메시지 맨 아래에 '📰 매체명'을 표시

# ---------------------------------------------------------------------------
# 1) 소스: 도메인 기반 (Google News RSS의 site: 검색을 이용 -> RSS 없는 매체도 커버)
#    공식 RSS 주소를 알고 있으면 DIRECT_FEEDS에 추가하면 더 정확함 (요약문 포함)
# ---------------------------------------------------------------------------
SOURCES = {
    "Reuters": "reuters.com",
    "Montel": "montelnews.com",
    "Energy Intelligence": "energyintel.com",
    "Argus": "argusmedia.com",
    "S&P Global": "spglobal.com",
    "Recharge": "rechargenews.com",
    "PV Magazine": "pv-magazine.com",
    "Canary Media": "canarymedia.com",
    "Energy Storage News": "energy-storage.news",
    "World Nuclear News": "world-nuclear-news.org",
    "NEI Magazine": "neimagazine.com",
    "T&D World": "tdworld.com",
    "Utility Dive": "utilitydive.com",
    "LNG Prime": "lngprime.com",
    "NGI": "naturalgasintel.com",
    "IEA": "iea.org",
    "Rystad": "rystadenergy.com",
    "Wood Mackenzie": "woodmac.com",
    "Nikkei Asia": "asia.nikkei.com",
    "The Guardian": "theguardian.com",
}

DIRECT_FEEDS = {
    # "PV Magazine (RSS)": "https://www.pv-magazine.com/feed/",   # 예시: 직접 확인 후 추가
    "Utility Dive (RSS)": "https://www.utilitydive.com/feeds/news/",
}


# ---------------------------------------------------------------------------
# [추가] 관심 기업 키워드 검색: 매체 제한 없이 Google 뉴스 전체에서 검색
# ---------------------------------------------------------------------------
WATCH_QUERIES = {
    "Bloom Energy": '"Bloom Energy"',
    "Orsted": '"Orsted" OR "Ørsted"',
    "Vestas": '"Vestas"',
    "Nordex": '"Nordex"',
    "Siemens Gamesa": '"Siemens Gamesa"',
    "GE Vernova": '"GE Vernova"',
    "First Solar": '"First Solar"',
}

# 주식 보유 공시·매매 알림 같은 자동 생성 기사 걸러내기
WATCH_NOISE = re.compile(
    r"shares (sold|bought|acquired|purchased) by|"
    r"(increases|boosts|raises|lifts|lowers|trims|cuts|reduces|sells|buys|acquires|takes) (its |a )?(new )?"
    r"(stake|position|holdings) in .{0,40}\b(Inc|Corp|Corporation|Ltd|NYSE|NASDAQ)\b|"
    r"\b13F\b|short interest|unusual options",
    re.I,
)

# [추가] 주가 등락·증시 해설·시장규모 홍보·팩트체크 등 불필요 기사 걸러내기 (모든 매체에 적용)
MARKET_NOISE = re.compile(
    # 주가 등락 (원자재·전력 '가격' 기사는 아래 STOCK_MOVE 규칙에서 따로 처리)
    r"shares (gap|drop|fall|slide|sink|plunge|tumble|jump|rise|soar|surge|rally|climb)|gap (down|up)|"
    r"(stock|share|market|sector|tech|equity) sell-?off|sell-?off (deepens|continues|spreads)|"
    r"\b(AI|tech|energy|solar|clean energy|renewable|utility|nuclear|power|growth|dividend) stocks\b|"
    r"\bstocks (rebound|rally|rallied|rise|rose|fall|fell|slide|slid|surge|surged|tumble|tumbled)|"
    r"fair value|undervalued|overvalued|rating (upgrade|downgrade)|"
    # 애널리스트 목표주가·투자의견, '오늘의 주가 종목' 기사
    r"\$\d[\d,.]*\s?(price )?target|reiterat\w* (a |its )?(buy|sell|hold|overweight|underweight|outperform|neutral)|"
    r"\b(buy|sell|hold|overweight|underweight|outperform) rating|stocks that explain|today[’']?s market|"
    r"stocks (moving|making (big |the biggest )?moves|to watch)|biggest (stock )?movers|"
    r"investors (cool|sour|flee|pile)|AI (power )?trade|"
    # 종목 해설·투자 권유
    r"\bstock\b|blue-?chip|price (target|prediction|forecast)|time to (buy|sell)|"
    r"\b(upgraded|downgraded)\b|\bis\b.{0,40}\bworth \$\d|worth \$[\d,.]+k?\s*(now|today)\b|how (low|high|far) could|how much you would have made|"
    # '$100을 5년 전에 투자했다면' 류의 수익률 계산 기사
    r"\$[\d,]+(\.\d+)?\s*(k\b)?\s*invested|if you (had )?(invested|bought|put)|"
    r"\b\d+\s+years? ago\b.{0,40}\bworth\b|"
    r"\b(beat|outperform(ed)?|trail(ed)?) the (market|s&p)|"
    r"what[’']?s going on with|holds calls|call options|"
    r"\(?\b(NYSE|NASDAQ)\s*:|:\s*(NYSE|NASDAQ)\)|"
    # 주주소송 법무법인 홍보
    r"investigation initiated|investigates the officers|class action|shareholder alert|"
    # 시장규모 리포트 홍보
    r"market (seen|expected|projected|forecast|set) (at|to) (reach |hit |be worth )?(USD ?|US)?\$|"
    r"market (to reach|worth) (USD ?|US)?\$|market size|\bCAGR\b|"
    # 팩트체크
    r"fact ?check",
    re.I,
)
# 'OO falls 8%' 같은 주가 등락 제목. 단, 제목에 price/prices가 있으면(원자재·전력 가격 기사) 차단하지 않음
STOCK_MOVE = re.compile(
    r"\b(falls?|fell|drops?|dropped|slides?|slid|sinks?|sank|plunges?|plunged|tumbles?|tumbled|soars?|soared|"
    r"surges?|surged|rall(y|ies|ied)|climbs?|climbed|jumps?|jumped|rises?|rose|gains?|gained)\s+"
    r"(nearly\s+|about\s+|over\s+|more than\s+)?\d+(\.\d+)?%",
    re.I,
)
PRICE_WORD = re.compile(r"\bprices?\b|revenue|sales|orders|output|demand|installations|capacity|generation|"
                        r"\bbids?\b|investments?|imports|exports|deployments?|emissions|\bcosts?\b|\bload\b|consumption|production", re.I)
# 숫자 없이 주가 급등락을 말하는 표현 (예: 'Bloom Energy Rockets On…', '… soars as analyst says…')
STOCK_VERB = re.compile(
    r"\b(soar(s|ed|ing)?|surg(e|es|ed|ing)|rocket(s|ed|ing)?|skyrocket(s|ed|ing)?|plung(e|es|ed|ing)|tumbl(e|es|ed|ing)|"
    r"slump(s|ed|ing)?|jump(s|ed|ing)?|rall(y|ies|ied|ying)|sink(s|ing)?|sank|spik(e|es|ed|ing)|pop(s|ped)?|"
    r"crater(s|ed)?|nosediv(e|es|ed))\b", re.I)
# 차트·기술적 분석 용어
CHART_TALK = re.compile(
    r"\bbullish\b|\bbearish\b|key resistance|support level|correction low|\bbreakout\b|technical (analysis|outlook)|"
    r"chart (pattern|signals?)|oversold|overbought|went too far", re.I)


def is_market_noise(title: str) -> bool:
    if WATCH_NOISE.search(title) or MARKET_NOISE.search(title):
        return True
    if CHART_TALK.search(title):
        return True
    return bool(STOCK_MOVE.search(title) or STOCK_VERB.search(title)) and not PRICE_WORD.search(title)


# [추가] 홍보성·사회공헌·수상·행사·제품 비교시험 기사 걸러내기 (모든 매체에 적용)
PR_NOISE = re.compile(
    # 기부·사회공헌
    r"\bdonat(e|es|ed|ing|ion|ions)\b|charit|philanthrop|scholarship|volunteer|fundrais|\bgala\b|food bank|"
    # 수상·순위·인증 홍보
    r"\b(wins?|won|receives?|received|earns?|earned|honou?red|named)\b.{0,40}\b(awards?|prizes?|honou?rs?)\b|"
    r"earthshot|best places to work|top workplaces|great place to work|"
    # 제품 비교시험·성능 홍보
    r"comparison test|field test results|outdoor test|empirical (test|data)|yield gain|\d+\s?Wp\b|"
    # 전시회·웨비나·행사 홍보
    r"webinar|trade show|\bbooth\b|exhibition|to showcase|showcases? (at|its|new)|exhibits? at|"
    # 시장조사 업체 홍보성 리포트 기사
    r"market growth (is )?(supported|accelerated|driven|fueled|propelled|boosted) by|market outlook highlights|"
    r"emerging industry trends|industry expansion through|"
    # 기사 아닌 매체 섹션 페이지
    r"^[\w\s&,'-]{0,60}\bnews\s*$",
    re.I,
)

# [추가] 태양광 소재·셀 '연구' 기사 (연구 표현 + 셀·모듈 소재 표현이 함께 있을 때만 차단)
RESEARCH_WORDS = re.compile(
    r"\b(new model|researchers?|scientists?|study|studies|university|laborator(y|ies)|simulation|novel|"
    r"additives?|coatings?|optimi[sz](es|ed|ing)?|may (affect|impact)|could (affect|impact)|impact of|effects? of)\b", re.I)
RESEARCH_TECH = re.compile(
    r"\b(cells?|modules?|perovskite|tandem|wafers?|encapsula\w*|back-?contact|durability|degradation|satellites?|performance)\b", re.I)
# 셀·모듈 효율 기록 기사 (예: 'LONGi sets 34.85% efficiency record for tandem cell')
EFFICIENCY_RECORD = re.compile(
    r"efficiency record|record (conversion )?efficiency|world record .{0,30}(cell|module)|\d+(\.\d+)?\s?% (conversion )?efficiency", re.I)


def is_research_noise(title: str) -> bool:
    if EFFICIENCY_RECORD.search(title):
        return True
    return bool(RESEARCH_WORDS.search(title) and RESEARCH_TECH.search(title))


# [추가] 실제 기사 주소에 아래 경로가 있으면 홍보성 게시물로 보고 버림 (예: pv-magazine.com/press-releases/...)
URL_BLOCK = re.compile(r"/press-releases?/|/sponsored|/partner-content|/brandvoice|/advertorial|/paid-post", re.I)

# [추가] 11/27~30 선별 결과 반영: 중요도 낮은 세부 소식
LOW_VALUE = re.compile(
    # 시공·운송 세부 단계 (터빈 설치 완료, 블레이드 운송 등)
    r"completes? (final |last )?[\w-]{0,15}\s?(turbine|foundation|monopile|cable|jacket) install|installation (is )?complete|"
    r"(turbine|foundation|monopile|blade)s? (transport|delivery|deliveries|logistics)|transport (turbine )?blades?|in two pieces|"
    # 소프트웨어·장비 도입 소식
    r"\b(to use|uses|selects?|selected|deploys?|adopts?|picks?) .{0,40}\bsoftware\b|"
    # 원자재 시황 데이터 리포트
    r"\bspot (trading|prices?|market)\b|\bfutures\b|\bOPIS\b|InfoLink|price (index|assessment|watch|update|report)|"
    # 종목·헤지펀드 매매 해설
    r"\$\d+ (entr(y|ies)|exits?)\b|hedge fund|ken griffin|\bcitadel\b|"
    r"^[^,]{2,40}, [^,]{2,40},? and [^,]{2,40} (gain|benefit|win|rise|rally|surge|jump)s?\b|"
    # 인도 루피 단위 국내 계약 (crore, INR, Rs)
    r"\bcrore\b|\bINR\b|\bRs\.? ?[\d,]+",
    re.I,
)

MIN_TITLE_WORDS = 4   # 'Bloom Energy Corporation'처럼 단어 3개 이하 제목은 버림


def google_news_query_url(query: str) -> str:
    q = quote(f"{query} when:{LOOKBACK_HOURS}h")
    return f"https://news.google.com/rss/search?q={q}&hl=en-US&gl=US&ceid=US:en"


def entry_source(e, default: str) -> str:
    s = e.get("source")
    if default.startswith("[검색]") and s and s.get("title"):
        return s["title"]
    return default

def google_news_url(domain: str) -> str:
    q = quote(f"site:{domain} when:{LOOKBACK_HOURS}h")
    return f"https://news.google.com/rss/search?q={q}&hl=en-US&gl=US&ceid=US:en"


# ---------------------------------------------------------------------------
# 2) 키워드 분류: core(카테고리 진입 조건) + topics(하위 범위)
#    require_topic=True 면 하위 주제까지 맞아야 게시 (노이즈 큰 카테고리용)
# ---------------------------------------------------------------------------
CATEGORIES = {
    "AIDC/Datacenter": {
        "require_topic": True,
        "core": r"data ?cent(er|re)s?|\bAIDC\b|hyperscal|AI (campus|factory|factories)",
        "topics": {
            "딜/투자": r"\bPPA\b|power purchase|supply agreement|acquir|acquisition|merger|\bM&A\b|invest|billion|joint venture|stake|to build|unveil|announce|\bdeals?\b|\$[\d.]+\s?[BM]\b",
            "규제/인허가": r"permit|zoning|moratorium|delay|opposition|residents|water|interconnection|grid connection|regulat|approval|\bban\b|policy",
            "운영 리스크": r"outage|shut ?down|curtail|blackout|grid (access|constraint)|power (shortage|constraint)|fire",
            "전력수요": r"demand|load growth|large.?load|capacity|electricity|power (needs|use|consumption|supply)|\bgrid\b|utilit(y|ies)",
        },
    },
    "Solar": {
        "require_topic": True,
        "core": r"\bsolar\b|photovoltaic|\bPV\b|perovskite|renewable (energy )?(tender|auction|target|projects?)",
        "topics": {
            "공급망": r"polysilicon|wafer|\bcells?\b|module|price|capacity|curtail|cut(s|ting)? output|overcapacity",
            "정책/무역": r"tariff|subsid|tax credit|anti-?dumping|countervailing|Section 232|\bFEOC\b|\b45X\b|\bITC\b|duties|trade|permit",
            "프로젝트": r"\bPPA\b|gigawatt|\bGW\b|\bMW\b|solar (farm|park|project)|solar-plus-storage|hybrid|commission|groundbreaking|energi[sz]ed|online",
            "시장/수요": r"installation|demand|market|decline|slump|boom|forecast|outlook|\bcosts?\b|LCOE",
            "기업/제조": r"factory|facility|manufactur|expan|layoff|bankrupt|acquir|merger|earnings|results|quarterly|guidance",
            "기술": r"efficiency|perovskite|TOPCon|\bHJT\b|tandem|back.?contact|record",
        },
    },
    "Wind": {
        "require_topic": True,
        "core": r"wind (farm|power|turbine|energy|project|park|auction)|offshore wind|onshore wind|Vestas|Siemens Gamesa|Ørsted|Orsted|GE Vernova|Goldwind|Mingyang|Nordex|Vineyard Wind|Revolution Wind|Empire Wind|Sunrise Wind|SouthCoast Wind|Atlantic Shores|US Wind|Coastal Virginia Offshore|Hornsea|Dogger Bank|wind offshore",
        "topics": {
            "프로젝트": r"construction|commission|auction|tender|bid|energi[sz]ed|online|first power|installation|contract|award|\bGW\b|\bMW\b|gigawatt",
            "규제": r"permit|approval|cancel|lease|subsid|stop.?work|revok|suspend|halt",
            "공급망": r"order|backlog|earnings|results|supply chain|blade|nacelle|component|vessel|cable",
            "기업동향": r"acquir|acquisition|merger|\bM&A\b|partnership|joint venture|stake|divest",
            "정책/통상": r"\bEU\b|policy|government|China|Chinese|tariff|trade|security|software|cyber|protest|opposition|lawsuit|court",
        },
    },
    "Fuelcell": {
        "require_topic": True,
        "core": r"fuel ?cells?|Bloom Energy|Plug Power|FuelCell Energy|Ballard Power|Doosan Fuel Cell|\bSOFC\b",
        "topics": {
            "딜/계약": r"data ?cent|contract|agreement|order|deploy|supply|megawatt|\bMW\b|\bGW\b",
            "기술/제품": r"launch|unveil|new (product|model)|efficiency|technology",
            "정책": r"subsid|hydrogen|policy|tax credit|\b45V\b|incentive",
            "실적": r"earnings|results|quarter|backlog|guidance|revenue",
        },
    },
    "Electricity": {
        "require_topic": True,
        "core": r"electricity|power grid|power (price|prices|demand|market)|wholesale power|blackout|power outage|transmission (line|grid|investment)|capacity (market|auction)|peak demand|power ?lines?|\bPJM\b|\bERCOT\b|\bMISO\b|\bCAISO\b|grid operator|(gas|coal|nuclear|power|peaker) plant|\butilit(y|ies)\b",
        "topics": {
            "수급/가격": r"price|prices|wholesale|peak|demand|outage|blackout|shortage|record|spot",
            "정책/규제": r"tariff|rate case|rate hike|regulat|grid plan|transmission|FERC|policy|approv|permit|commission",
            "지정학": r"sanction|security|supply (disruption|cut)|gas|LNG|embargo|geopolit",
            "인프라": r"power plant|new plant|investment|interconnect|substation|build|power ?lines?",
        },
    },
    "Module": {
        "require_topic": False,
        "core": r"(solar|PV) modules?|module (price|prices|maker|makers|manufactur|shipment)|Jinko|\bLONGi\b|\bTrina\b|JA Solar|Canadian Solar",
        "topics": {
            "가격/공급": r"price|prices|capacity|supply|shipment|inventory",
            "무역/정책": r"tariff|duties|origin|anti-?dumping|customs|\bFEOC\b|trade",
            "기업": r"order|expansion|restructur|layoff|loss|bankrupt|plant|factory|earnings|results",
        },
    },
    "Polysilicon": {
        "require_topic": False,
        "core": r"polysilicon|Tongwei|GCL Tech|\bDaqo\b|\bWacker\b|\bOCI\b|Hemlock Semiconductor|silicon metal",
        "topics": {
            "가격/생산": r"price|prices|output|production|inventory|stockpile|utili[sz]ation",
            "정책/무역": r"tariff|export|Section 232|investigation|anti-?dumping|control|duties",
            "기업동향": r"expansion|cut|curtail|shutdown|bankrupt|consolidat|acquir|merger|plant",
        },
    },
    "Bloom Energy": {
        "require_topic": False,
        "core": r"Bloom Energy",
        "topics": {
            "딜/계약": r"data ?cent|contract|agreement|order|deploy|supply|megawatt|\bMW\b|\bGW\b|partnership|\bPPA\b",
            "실적/주가": r"earnings|results|quarter|backlog|guidance|revenue|shares|stock|analyst|price target",
            "기술/제품": r"launch|unveil|new (product|model)|efficiency|technology|electrolyzer|\bSOFC\b",
            "정책": r"subsid|hydrogen|policy|tax credit|\b45V\b|incentive|permit",
            "기업동향": r"acquir|acquisition|merger|joint venture|stake|financing|convertible|investment",
        },
    },
}

# ---------------------------------------------------------------------------
# [추가] 정책/법안 키워드: 모든 카테고리의 정책 하위주제에 한 번에 붙임
# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# [추가] 관심 기업 카테고리 (Bloom Energy 외). 기업명 + 아래 하위주제 중 하나가 맞아야 게시
# ---------------------------------------------------------------------------
WATCH_COMPANY_CORE = {
    "Orsted": r"[OØ]rsted",
    "Vestas": r"\bVestas\b",
    "Nordex": r"\bNordex\b",
    "Siemens Gamesa": r"Siemens Gamesa|\bSGRE\b",
    "GE Vernova": r"GE Vernova",
    # 'the first solar farm' 같은 일반 표현은 제외
    "First Solar": r"(?<!the )(?<!its )(?<!'s )(?<!’s )\bFirst Solar\b"
                   r"(?!\s+(farm|park|project|panel|installation|auction|tender|array|station|power plant)s?\b)",
}
WATCH_COMPANY_TOPICS = {
    "딜/계약": r"contract|agreement|\border|\bdeal\b|supply|award|\bPPA\b|\bMW\b|\bGW\b|gigawatt|partnership|data ?cent",
    "실적": r"earnings|results|quarter|backlog|guidance|revenue|profit|\bloss|outlook|forecast",
    "프로젝트": r"project|wind farm|offshore|onshore|construction|commission|auction|tender|factory|plant|capacity|turbine",
    "정책/규제": r"tariff|subsid|tax credit|policy|permit|lease|cancel|halt|stop.?work|lawsuit|court|ban\b|investigat",
    "기업동향": r"acquir|merger|stake|divest|\bsale\b|\bsells?\b|financing|rights issue|layoff|job cuts|restructur|\bCEO\b|chief executive",
}
for _name, _core in WATCH_COMPANY_CORE.items():
    CATEGORIES[_name] = {"require_topic": True, "core": _core, "topics": dict(WATCH_COMPANY_TOPICS)}

EXTRA_POLICY_KEYWORDS = r"Senat(e|or)|Parliament|National Assembly"

POLICY_TOPICS = {
    "AIDC/Datacenter": "규제/인허가",
    "Solar": "정책/무역",
    "Wind": "규제",
    "Fuelcell": "정책",
    "Electricity": "정책/규제",
    "Module": "무역/정책",
    "Polysilicon": "정책/무역",
    "Bloom Energy": "정책",
    "Orsted": "정책/규제",
    "Vestas": "정책/규제",
    "Nordex": "정책/규제",
    "Siemens Gamesa": "정책/규제",
    "GE Vernova": "정책/규제",
    "First Solar": "정책/규제",
}
for _cat, _topic in POLICY_TOPICS.items():
    if _cat in CATEGORIES and _topic in CATEGORIES[_cat]["topics"]:
        CATEGORIES[_cat]["topics"][_topic] += "|" + EXTRA_POLICY_KEYWORDS

# ---------------------------------------------------------------------------
# [추가] 국가 필터: 제외 국가만 언급되고 주요국은 언급 없으면 게시하지 않음
# ---------------------------------------------------------------------------
MAJOR_COUNTRIES = re.compile(
    r"\bU\.?S\.?A?\b|United States|(?<!Latin )(?<!South )(?<!Central )America|Canada|"
    r"China|Chinese|Japan|Korea|Taiwan|India|Vietnam|Malaysia|Thailand|Indonesia|Philippines|Singapore|"
    r"Europe|\bEU\b|German|France|French|\bUK\b|Britain|British|England|Scotland|Spain|Spanish|Ital|"
    r"Netherlands|Dutch|Poland|Polish|Denmark|Danish|Sweden|Swedish|Norw|Finland|Finnish|Belgi|Ireland|Irish|"
    r"Portugal|Austria|Switzerland|Swiss|Greece|Greek|Czech|Romania|Hungary|"
    r"Australia|New Zealand"
)
EXCLUDED_COUNTRIES = re.compile(
    r"Sri Lanka|Ukrain|Pakistan|Bangladesh|Nepal|Myanmar|Cambodia|\bLaos\b|Mongolia|"
    r"Kazakh|Uzbek|Kyrgyz|Tajik|Turkmen|Afghan|Armenia|Azerbaijan|Moldova|Belarus|"
    r"Estonia|Latvia|Lithuania|Russia|Gazprom|Rosatom|"
    # 중남미 전체 ('New Mexico'는 미국 주, 'British Columbia'는 캐나다라 제외 대상 아님)
    r"Latin America|South America|Central America|Caribbean|\bLatAm\b|"
    r"Brazil|\bChile\b|Chilean|Argentin|Colombia|\bPeru\b|Peruvian|(?<!New )Mexic|Ecuador|Bolivia|Venezuela|"
    r"Uruguay|Paraguay|Guyana|Suriname|Panama|Costa Rica|Guatemala|Honduras|El Salvador|Nicaragua|"
    r"Dominican Republic|Jamaica|\bCuba\b|Cuban|Haiti|"
    r"Serbia|Bosnia|Albania|Kosovo|Macedonia|Montenegro|"
    r"Africa|Nigeria|Kenya|Ghana|Ethiopia|Egypt|Morocco|Zambia|Zimbabwe|Tanzania|Uganda|Senegal|Namibia|Mozambique"
)


def is_excluded_region(text: str) -> bool:
    return bool(EXCLUDED_COUNTRIES.search(text)) and not MAJOR_COUNTRIES.search(text)

COMPILED = {
    name: {
        "require_topic": cfg["require_topic"],
        "core": re.compile(cfg["core"], re.I),
        "topics": {t: re.compile(p, re.I) for t, p in cfg["topics"].items()},
    }
    for name, cfg in CATEGORIES.items()
}


def classify(text: str):
    """[(카테고리, [하위주제,...]), ...] 반환. 매칭 없으면 빈 리스트."""
    hits = []
    for name, cfg in COMPILED.items():
        if not cfg["core"].search(text):
            continue
        topics = [t for t, rx in cfg["topics"].items() if rx.search(text)]
        if cfg["require_topic"] and not topics:
            continue
        hits.append((name, topics))
    return hits


# ---------------------------------------------------------------------------
# 3) 수집 / 중복 제거
# ---------------------------------------------------------------------------
def strip_html(s: str) -> str:
    return html.unescape(re.sub(r"<[^>]+>", " ", s or "")).strip()


def entry_time(e):
    for key in ("published_parsed", "updated_parsed"):
        t = getattr(e, key, None) or e.get(key)
        if t:
            return datetime(*t[:6], tzinfo=timezone.utc)
    return None


def fetch_feed(name: str, url: str):
    try:
        r = requests.get(url, headers=BROWSER_HEADERS, timeout=15)
        r.raise_for_status()
        entries = feedparser.parse(r.content).entries
        if not url.startswith("https://news.google.com"):
            print(f"[INFO] {name}: {len(entries)}건 수집")
        return entries
    except Exception as ex:
        print(f"[WARN] {name} 수집 실패: {ex}")
        return []


def title_key(title: str) -> str:
    norm = re.sub(r"[^a-z0-9]+", "", title.lower())
    return hashlib.sha1(norm.encode()).hexdigest()[:16]


def clean_title(title: str, source: str) -> str:
    # Google News는 제목 끝에 ' - 매체명'을 붙임
    return re.sub(r"\s+-\s+[^-]{2,40}$", "", title).strip()


# ---------------------------------------------------------------------------
# [추가] 같은 소식 묶기: 매체마다 제목이 달라도 같은 소식이면 하나만 게시 (요약 전에 걸러 사용량 절약)
# ---------------------------------------------------------------------------
DUP_WINDOW_HOURS = 48      # 이 시간 안에 이미 올린 소식과 같으면 다시 올리지 않음
DUP_MIN_SHARED = 4         # 공통 핵심 단어가 이만큼 이상이고
DUP_MIN_OVERLAP = 0.6      # 짧은 쪽 제목 단어의 60% 이상이 겹치면 같은 소식으로 봄

_STOP = set("""a an the and or of to in on at for from by with as is are was were be been it its this that
these those into over after amid about says said say report reports reported according new more than up down
how why what who will would could may can could just still also us u.s amp vs via""".split())
_OUTLETS = re.compile(r"\b(reuters|bloomberg|nikkei|cnbc|ft|wsj|guardian|globenewswire|business wire|pr newswire)\b", re.I)


def title_tokens(title: str):
    """제목 → (핵심 단어, 숫자, 고유명사, 제목이 모든 단어 대문자 표기인지)."""
    t = title.replace("’", "'")
    for a, b in (("Ø", "O"), ("ø", "o"), ("Æ", "AE"), ("æ", "ae"), ("Å", "A"), ("å", "a")):
        t = t.replace(a, b)
    t = _OUTLETS.sub(" ", t)
    raw = re.findall(r"[A-Za-z0-9]+(?:\.[0-9]+)?", re.sub(r"'s\b", "", t))
    long_words = [w for w in raw if len(w) > 3 and not w[0].isdigit()]
    title_case = bool(long_words) and sum(w[0].isupper() for w in long_words) / len(long_words) > 0.7
    words, nums, ents = set(), set(), set()
    for i, w in enumerate(raw):
        lw = w.lower().replace("centre", "center")
        if lw in _STOP:
            continue
        if lw[0].isdigit():
            nums.add(lw)
            continue
        if len(lw) > 3 and lw.endswith("s"):
            lw = lw[:-1]
        if len(lw) < 2:
            continue
        words.add(lw)
        if i > 0 and w[0].isupper():
            ents.add(lw)
    return words, nums, ents, title_case


def same_story(a, b) -> bool:
    (wa, na, ea, tca), (wb, nb_, eb, tcb) = a, b
    if na and nb_ and not (na & nb_):          # 숫자가 서로 다르면(500MW vs 1GW) 다른 소식
        return False
    # 문장형 제목끼리: 각자에만 있는 고유명사가 있고 공통 고유명사가 3개 미만이면 다른 소식 (Oracle 계약 vs AEP 계약)
    if not tca and not tcb and (ea - wb) and (eb - wa) and len(ea & eb) < 3:
        return False
    shared = len(wa & wb)
    ratio = shared / max(1, min(len(wa), len(wb)))
    return (shared >= DUP_MIN_SHARED and ratio >= DUP_MIN_OVERLAP) or (shared >= 5 and ratio >= 0.5)


# ---------------------------------------------------------------------------
# [추가] 후속 분석 기사 차단: 최근 48시간 안에 올린 소식의 핵심 고유명사를 2개 이상 공유하면서
#        분석·해설 형식(How big…, What it means, Why…, analysis 등)인 기사는 올리지 않음
# ---------------------------------------------------------------------------
FOLLOWUP_MARKERS = re.compile(
    r"^how (big|much|important|significant|large)\b|^what\b|^why\b|^is\b|^can\b|^will\b|\bexplained\b|\banalysis\b|"
    r"what (it|this|that|the deal) means|what to know|here[’']?s (what|why|how)|\bimplications?\b|by the numbers|"
    r"deep dive|\bexplainer\b|could (mean|change|reshape|transform)|\bdwarfs?\b|\btimes (what|the|bigger|larger)\b|"
    r"\bbigger than\b|\btakeaways?\b|the case for|what[’']?s next|\bQ&A\b|\bopinion\b|\bcommentary\b|"
    r"breaking down|\bunpack|\bput (into|in) (context|perspective)|\bin context\b|\?\s*$|\?\s", re.I)
# 고유명사로 보지 않을 흔한 단어 (에너지 업계 일반 용어 포함)
_GENERIC = set("""energy power data center centre ai fuel cell cells solar wind offshore onshore grid plant plants project
projects deal deals plan plans use uses using system systems texas campus gw mw gigawatt megawatt billion million company
companies firm firms new big huge massive major report reports says said order orders contract supply market markets stock
stocks shares share price prices year years month quarter week day news group corp inc ltd co global world us usa american
build building built capacity demand electricity utility utilities battery storage gas nuclear hydrogen time times three two
one four five had has have installed late early about what how why who more most than over into after before
here there much many made make makes own owning going goes go get gets got still now today tonight sign signs signed
monday tuesday wednesday thursday friday saturday sunday first last next say week weeks could would should may might
biggest winner winners loser losers mean means behind inside""".split())


def story_entities(title: str) -> set:
    words = title_tokens(title)[0]
    return {w for w in words if w not in _GENERIC and len(w) >= 3}


def is_followup(it, posted_entities) -> bool:
    if it.get("source") == "Utility Dive" and any(c == "UtilityDive" for c, _ in it.get("hits", [])):
        return False                                   # Utility Dive 홈 기사는 항상 게시
    if not FOLLOWUP_MARKERS.search(it["title"]):
        return False
    ents = story_entities(it["title"])
    return any(len(ents & p) >= 2 for p in posted_entities)


def source_rank(it) -> int:
    """같은 소식이면 등록 매체(Reuters, Utility Dive 등)를 검색으로 들어온 매체보다 우선."""
    src = it["source"]
    return 0 if (src in SOURCES or src in DIRECT_FEEDS or src == "Utility Dive") else 1


def load_seen():
    try:
        with open(SEEN_FILE) as f:
            return json.load(f)
    except Exception:
        return {}


def save_seen(seen: dict):
    cutoff = time.time() - 14 * 86400
    title_cutoff = time.time() - DUP_WINDOW_HOURS * 3600
    seen = {k: v for k, v in seen.items()
            if v > (title_cutoff if k.startswith("t|") else cutoff)}
    with open(SEEN_FILE, "w") as f:
        json.dump(seen, f)


def collect():
    feeds = {n: google_news_url(d) for n, d in SOURCES.items()}
    feeds.update(DIRECT_FEEDS)
    feeds.update({f"[검색] {n}": google_news_query_url(q) for n, q in WATCH_QUERIES.items()})
    cutoff = datetime.now(timezone.utc) - timedelta(hours=LOOKBACK_HOURS)
    items = []
    with ThreadPoolExecutor(max_workers=FETCH_WORKERS) as pool:
        results = list(pool.map(lambda kv: (kv[0], fetch_feed(kv[0], kv[1])), feeds.items()))
    for name, entries in results:
        for e in entries:
            ts = entry_time(e)
            if ts and ts < cutoff:
                continue
            title = clean_title(e.get("title", ""), name)
            if (not title or is_market_noise(title) or PR_NOISE.search(title) or is_research_noise(title)
                    or LOW_VALUE.search(title)):
                continue
            if len(title.split()) < MIN_TITLE_WORDS:
                continue
            summary = strip_html(e.get("summary", ""))
            hits = classify(f"{title} {summary}")
            if not hits:
                continue
            if is_excluded_region(f"{title} {summary}"):
                continue
            items.append({
                "source": entry_source(e, name), "title": title, "link": e.get("link", ""),
                "time": ts or datetime.now(timezone.utc), "hits": hits, "summary": summary,
            })
    items.sort(key=lambda x: x["time"])
    items = fetch_utilitydive_home() + items
    return items


# ---------------------------------------------------------------------------
# 4) 번역(선택) / 텔레그램 전송
# ---------------------------------------------------------------------------
def resolve_google_news_url(url: str) -> str:
    """Google 뉴스 RSS 링크(news.google.com/rss/articles/...)를 실제 기사 주소로 바꿈. 실패하면 원래 주소."""
    if "news.google.com" not in url:
        return url
    try:
        from bs4 import BeautifulSoup
        art_id = url.split("?")[0].rstrip("/").split("/")[-1]
        r = requests.get(f"https://news.google.com/articles/{art_id}", headers=BROWSER_HEADERS, timeout=10)
        r.raise_for_status()
        div = BeautifulSoup(r.text, "html.parser").select_one("c-wiz > div[data-n-a-sg]")
        if not div:
            return url
        sig, ts = div["data-n-a-sg"], div["data-n-a-ts"]
        req = [["Fbv4je",
                '["garturlreq",[["X","X",["X","X"],null,null,1,1,"US:en",null,1,null,null,null,null,null,0,1],'
                f'"X","X",1,[1,1,1],1,1,null,0,0,null,0],"{art_id}",{ts},"{sig}"]']]
        r = requests.post(
            "https://news.google.com/_/DotsSplashUi/data/batchexecute",
            headers={"content-type": "application/x-www-form-urlencoded;charset=UTF-8", **BROWSER_HEADERS},
            data=f"f.req={quote(json.dumps([req]))}",
            timeout=10,
        )
        r.raise_for_status()
        chunk = json.loads(r.text.split("\n\n")[1])[:-2]
        real = json.loads(chunk[0][2])[1]
        return real if real.startswith("http") else url
    except Exception as ex:
        print(f"[WARN] 구글뉴스 링크 해독 실패: {ex}")
        return url


def fetch_article_text(url: str) -> str:
    """기사 페이지에서 본문 문단만 뽑아옴. 유료벽·차단이면 빈 문자열."""
    try:
        from bs4 import BeautifulSoup
        r = requests.get(url, headers=BROWSER_HEADERS, timeout=12)
        r.raise_for_status()
        soup = BeautifulSoup(r.text, "html.parser")
        for t in soup(["script", "style", "nav", "header", "footer", "aside", "form", "figure", "noscript"]):
            t.decompose()
        root = soup.find("article") or soup.find("main") or soup.body or soup
        paras = [p.get_text(" ", strip=True) for p in root.find_all("p")]
        paras = [p for p in paras if len(p) > 40]
        return "\n".join(paras)[:MAX_ARTICLE_CHARS]
    except Exception as ex:
        print(f"[WARN] 본문 수집 실패: {ex}")
        return ""


SUMMARY_SYSTEM = "너는 에너지 산업 뉴스를 한국어로 정리하는 애널리스트다. 지시받은 JSON 배열만 출력하고 다른 말은 하지 않는다."

SUMMARY_PROMPT = """아래 [기사 목록]의 각 기사를 읽고, 기사마다 핵심과 키워드를 한국어로 써서 JSON 배열 하나만 출력해.

[{{"id": 1, "핵심": "...", "키워드": ["...", "..."]}}, ...]

[핵심 작성 규칙]
- 1~2문장, 120자 안팎. 개조식 말투로 '~함', '~임', '~전망'처럼 끝냄
- 누가, 무엇을, 얼마나(용량·금액·날짜 등 숫자)를 우선으로 넣음
- 기사에 없는 내용은 절대 추측하지 않음. 본문이 없으면 제목과 RSS 요약에 있는 사실만 1문장으로 씀. '본문이 없어', '확인 불가', '세부 내용 미공개' 같은 설명은 절대 쓰지 않음

[키워드 작성 규칙]
- 4~6개. 띄어쓰기 없는 한국어 명사 위주 (예: 데이터센터규제, 요금보호, AI데이터센터전력)
- 국가·주·기업·기관명은 그대로 포함 (예: 캘리포니아, CPUC, 블룸에너지)

[예시]
제목: California tightens oversight of data center energy use, grid costs
출력 항목: {{"id": 1, "핵심": "뉴섬 캘리포니아 주지사가 9월 21일 데이터센터 법안 7건에 서명. 전력·용수·토지이용 정보 공개를 강화하고, 계통 비용을 데이터센터가 부담하도록 함", "키워드": ["캘리포니아", "데이터센터규제", "요금보호", "CPUC", "AI데이터센터전력"]}}

[기사 목록]
{articles}
"""


def prepare_article(it):
    """구글뉴스 링크를 실제 주소로 바꾸고 본문을 붙여둠."""
    it["link"] = resolve_google_news_url(it["link"])
    it["body"] = fetch_article_text(it["link"])
    print(f"[INFO] 본문 {len(it['body'])}자 확보: {it['title'][:60]}")


def summarize_batch(items, timeout: int = 300) -> dict:
    """여러 기사를 Claude(구독 토큰)에 한 번에 보내 요약. {순번: {'핵심','키워드'}} 반환. 실패하면 빈 dict."""
    if not items:
        return {}
    if not CLAUDE_TOKEN:
        print("[INFO] CLAUDE_CODE_OAUTH_TOKEN 없음 → 요약 없이 제목만 게시")
        return {}
    exe = shutil.which("claude")
    if not exe:
        print("[WARN] claude 명령을 찾지 못함 → 요약 없이 제목만 게시")
        return {}
    blocks = []
    for i, it in enumerate(items, 1):
        blocks.append(
            f"--- id: {i}\n제목: {it['title']}\n매체: {it['source']}\n"
            f"RSS 요약: {(it.get('summary') or '(없음)')[:800]}\n본문:\n{it.get('body') or '(본문 없음)'}"
        )
    prompt = SUMMARY_PROMPT.format(articles="\n\n".join(blocks))
    env = {k: v for k, v in os.environ.items() if k not in ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN")}
    cmd = [exe, "-p", "--model", SUMMARY_MODEL, "--tools", "", "--system-prompt", SUMMARY_SYSTEM,
           "--no-session-persistence", "--output-format", "text",
           "표준입력으로 받은 지시와 기사 목록대로 JSON 배열만 출력해."]
    try:
        r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=timeout, env=env)
        if r.returncode != 0:
            print(f"[WARN] Claude 호출 실패(코드 {r.returncode}): {(r.stderr or r.stdout)[-500:]}")
            return {}
        data = json.loads(re.search(r"\[.*\]", r.stdout, re.S).group(0))
        out = {}
        for d in data:
            core = str(d.get("핵심", "")).strip()
            if core:
                kws = [str(k).strip() for k in d.get("키워드", []) if str(k).strip()]
                out[int(d.get("id"))] = {"핵심": core, "키워드": kws}
        print(f"[INFO] Claude 요약 {len(out)}/{len(items)}건 완료")
        return out
    except Exception as ex:
        print(f"[WARN] 요약 실패: {ex}")
        return {}


def build_message(it, s=None) -> str:
    s = s or {}
    lines = [f"<b>{html.escape(it['title'])}</b>"]
    if s:
        lines += ["", "<b>✔ 핵심</b>", html.escape(s["핵심"])]
        if s["키워드"]:
            lines += ["", "<b>✔ 키워드</b>", html.escape(", ".join(s["키워드"]))]
    lines += ["", f'<a href="{html.escape(it["link"])}">원문보기</a>']
    if SHOW_SOURCE or not s:
        lines.append(f"📰 {html.escape(it['source'])}")
    return "\n".join(lines)


def send_telegram(text: str) -> bool:
    url = f"https://api.telegram.org/bot{BOT_TOKEN}/sendMessage"
    payload = {"chat_id": CHAT_ID, "text": text, "parse_mode": "HTML",
               "link_preview_options": {"is_disabled": True}}
    for _ in range(3):
        r = requests.post(url, json=payload, timeout=20)
        if r.status_code == 200:
            return True
        if r.status_code == 429:
            time.sleep(r.json().get("parameters", {}).get("retry_after", 10) + 1)
            continue
        print(f"[ERR] 텔레그램 {r.status_code}: {r.text}")
        return False
    return False


def main():
    if not BOT_TOKEN or not CHAT_ID:
        raise SystemExit("TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID 환경변수를 설정하세요.")
    t0 = time.time()
    left = lambda: RUN_BUDGET_SEC - (time.time() - t0)
    seen = load_seen()

    # 1) 아직 안 보낸 후보 모으기 (제목이 완전히 같은 것 제외)
    cands, keys = [], set()
    for it in collect():
        key = title_key(it["title"])
        if key in seen or key in keys:
            continue
        keys.add(key)
        it["key"] = key
        it["tok"] = title_tokens(it["title"])
        cands.append(it)

    # 2) 같은 소식 묶기: 최근 48시간 안에 올린 소식과 같거나, 이번 후보끼리 같은 소식이면 하나만 남김
    recent = [title_tokens(k[2:]) for k in seen if k.startswith("t|")]
    posted_entities = [story_entities(k[2:]) for k in seen if k.startswith("t|")]
    groups = []
    for it in cands:
        if any(same_story(it["tok"], r) for r in recent):
            seen[it["key"]] = time.time()          # 이미 올린 소식 → 다시 잡히지 않게 기록
            print(f"[INFO] 이미 올린 소식과 같아 제외: {it['title'][:70]}")
            continue
        if is_followup(it, posted_entities):
            seen[it["key"]] = time.time()
            print(f"[INFO] 후속 분석 기사라 제외: {it['title'][:70]}")
            continue
        posted_entities.append(story_entities(it["title"]))   # 이번 실행의 앞선 기사도 기준에 포함
        for g in groups:
            if any(same_story(it["tok"], m["tok"]) for m in g):
                g.append(it)
                break
        else:
            groups.append([it])
    picked = []
    for g in groups:
        best = min(g, key=lambda x: (source_rank(x), x["time"]))
        for other in g:
            if other is not best:
                seen[other["key"]] = time.time()
                print(f"[INFO] 같은 소식이라 제외: [{other['source']}] {other['title'][:60]}")
        picked.append(best)
    picked = picked[:MAX_PER_RUN]

    # 3) 실제 기사 주소 확인 → 홍보성 주소는 버림(다시 잡히지 않게 seen에 기록)
    print(f"[INFO] 후보 정리 완료 {len(picked)}건 ({int(time.time() - t0)}초 경과)")
    with ThreadPoolExecutor(max_workers=FETCH_WORKERS) as pool:
        list(pool.map(prepare_article, picked))
    print(f"[INFO] 본문 수집 완료 ({int(time.time() - t0)}초 경과)")
    kept = []
    for it in picked:
        if URL_BLOCK.search(it["link"]):
            print(f"[INFO] 홍보성 주소라 제외: {it['link']}")
            seen[it["key"]] = time.time()
            continue
        kept.append(it)
    picked = kept

    save_seen(seen)   # 여기까지 걸러낸 기록을 먼저 저장

    # 4) Claude로 한 번에 요약 (남은 시간이 부족하면 건너뛰고 제목만 게시)
    send_time = SEND_INTERVAL * max(0, len(picked) - 1) + 60
    if left() - send_time > 90:
        summaries = summarize_batch(picked, timeout=int(min(300, left() - send_time - 30)))
    else:
        print("[WARN] 시간이 부족해 이번 실행은 요약 없이 게시")
        summaries = {}
    print(f"[INFO] 요약 단계 완료 ({int(time.time() - t0)}초 경과)")

    # 5) 전송 (메시지 사이 간격 SEND_INTERVAL초)
    sent = 0
    for i, it in enumerate(picked, 1):
        if sent:
            if left() < SEND_INTERVAL + 20:
                print(f"[WARN] 시간 예산 소진: 남은 {len(picked) - i + 1}건은 다음 실행에서 게시")
                break
            time.sleep(SEND_INTERVAL)
        if send_telegram(build_message(it, summaries.get(i))):
            seen[it["key"]] = time.time()
            seen["t|" + it["title"]] = time.time()      # 같은 소식 판별용으로 제목 보관
            sent += 1
            save_seen(seen)                              # 보낼 때마다 저장 (중간에 멈춰도 중복 게시 방지)
    save_seen(seen)
    print(f"게시 {sent}건 (총 {int(time.time() - t0)}초)")


# ---------------------------------------------------------------------------
# Utility Dive 홈 화면: 메인 기사 + Top stories 5개 (키워드와 무관하게 전부 게시)
# ---------------------------------------------------------------------------
UTILITYDIVE_HOME = "https://www.utilitydive.com/"


def fetch_utilitydive_home():
    try:
        from bs4 import BeautifulSoup
        r = requests.get(UTILITYDIVE_HOME, headers=BROWSER_HEADERS, timeout=20)
        r.raise_for_status()
        soup = BeautifulSoup(r.text, "html.parser")
    except Exception as ex:
        print(f"[WARN] Utility Dive 홈 수집 실패: {ex}")
        return []

    picks = []
    h1 = soup.find("h1")
    a = h1.find("a", href=True) if h1 else None
    if a and "/news/" in a["href"]:
        picks.append(("메인기사", a))

    head = soup.find(lambda t: t.name in ("h2", "h3") and t.get_text(strip=True).lower() == "top stories")
    if head:
        for tag in head.find_all_next(["h2", "h3"]):
            if tag.name == "h2":
                break
            a = tag.find("a", href=True)
            if a and "/news/" in a["href"]:
                picks.append(("TopStories", a))

    if not picks:
        print(f"[WARN] Utility Dive 홈에서 기사를 찾지 못했습니다 (응답 {len(r.text)}자). 차단 또는 구조 변경 가능성")
    else:
        print(f"[INFO] Utility Dive 홈: 메인·Top stories {len(picks)}건 확인")

    items = []
    for label, a in picks:
        title = a.get_text(" ", strip=True)
        items.append({
            "source": "Utility Dive",
            "title": title,
            "link": requests.compat.urljoin(UTILITYDIVE_HOME, a["href"]),
            "time": datetime.now(timezone.utc),
            "hits": classify(title) + [("UtilityDive", [label])],
        })
    return items

if __name__ == "__main__":
    main()
