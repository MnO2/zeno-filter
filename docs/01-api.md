# 01　Rust 公開契約

單行程、記憶體內、可擴張的近似 membership multiset。適合用於查詢昂貴 backing store 前的負查詢過濾。僅當 insert 已成功且宿主發布順序正確時，negative 才能跳過底層查詢。positive 必須查精確資料。v1 接收均勻的完整 64-bit digest，位元序 MSB first。消費者負責同一組穩定的雜湊和 seed，切換必須由權威資料重建。不得丟入遞增 ID，除非在測試碰撞。無內建 key 儲存、payload、準確頻率、磁碟格式、WAL、收縮或並行擴張。

Rust 2021、stable，MSRV 1.85，package 暫名 zeno-filter，lib zeno_filter，64-bit Linux/macOS。std、零 runtime dependencies、#![forbid(unsafe_code)]。App 以 RwLock 包住整次操作即可共享。核心不保留 raw keys 或完整 digest，不用 unsafe impl Send/Sync。VM 另列 Linux 實驗 crate，不能混入 portable 核心。

## 簽名（省略實作）
```rust
pub enum Regime { Fixed, Widening }
pub struct Config { /* private */ }
impl Config {
    pub fn new(q:u8, slot_bits:u8, growth_steps:u8) -> Self;
    pub fn with_regime(self, regime:Regime) -> Self;
    pub fn with_load_permille(self, threshold:u16) -> Self;
    pub fn with_max_q(self, limit:u8) -> Self;
    pub fn with_auto_grow(self, enabled:bool) -> Self;
    pub fn validate(&self) -> Result<(), ConfigError>;
}
pub struct ZenoFilter { /* private */ }
impl ZenoFilter {
    pub fn new(cfg:Config) -> Result<Self, Error>;
    pub fn insert_hash(&mut self,h:u64) -> Result<(), Error>;
    pub fn may_contain_hash(&self,h:u64) -> bool;
    pub fn remove_known_hash(&mut self,h:u64) -> Result<(), Error>;
    pub fn grow_one(&mut self) -> Result<(), Error>;
    pub fn len(&self) -> u64;
    pub fn is_empty(&self) -> bool;
    pub fn clear(&mut self);
    pub fn stats(&self) -> Stats;
    pub fn validate(&self) -> Result<(), InvariantError>;
}
#[non_exhaustive]
pub enum Error {
    InvalidConfig(ConfigError), Full, CapacityLimit, HashBitsExhausted,
    WidthLimit, CountOverflow, LayoutOverflow, ScratchLimit,
    Allocation, NoMatch, Corrupted,
}
```

- Config::new 使用 Fixed、900‰、auto_grow=true、max_q=40。Config::default() = new(12,16,2)。6≤q≤max_q≤40，4≤w≤32，q+w−1≤64，r∈{1,2,3,4,8}，500≤threshold≤950。ConfigError 逐項指出範圍與輸入，建構前先擴大整數再算。只檢查目前可建狀態，未來可能提前達錯誤上限。公開型別 Debug（不傾印內容），錯誤 Display+Error，Config/Stats/Regime Copy、Eq。不可用 log2(f64) 算地址。
- insert 成功增加一個 occurrence，含相同 hash 或相同前綴；任何 may_contain=true 都不能當成「已存在」而省略 insert。len 為成功加減的邏輯份數，與 distinct keys、nonempty physical slots 分開。不得把推斷的 counter 當作精確次數提供。
- **刪除前提** 呼叫者能從精確 multiset 證明 h 至少有一份。remove_known_hash 只消耗一份，最後一份刪除後仍可能 positive；某次 insert 因不能成長而清理過後，到下次成長前，刪除不再留下殘跡。完全無可匹配項回 NoMatch；若刪除不存在的假陽性，可能刪到其他鍵，無法承諾不漏報。這是語意前提，不得因此發生 UB、下溢或 panic。len=0 禁刪；歸零時清除所有殘記號。需要一般 remove 的宿主應以精確索引判定。失敗時保留正確更新順序，寧可停用 filter。
- grow_one 強制一步，即使空表或 auto_grow 關閉。auto 以實際 physical used（含 counter、marker）為基準。寫入前若 used*1000 ≥ N*threshold 則先成長，單次寫入可稍微越過門檻，下一次前重查。另查插入後實際位移尾端與增量，空間不足先規劃成長，auto 關閉回 Full。不能成長時（auto 關閉、達上限或配置失敗），須先清理延遲刪除，仍在門檻以上才回錯；因此被拒時，已刪除的項目不再佔用任何槽。連續擴張有界，不能在同 epoch 無限重試。delete 亦可能因 placeholder 增加槽位，遇配置失敗按同一錯誤契約。clear 重置內容、保留目前幾何和可重用配置，重置累計統計。
- Result::Err 不得部分加入或刪除、漏掉既有鍵、留下壞 metadata。失敗前已完整提交的 growth 可以保留，公開文件須說明。單步 grow_one 回錯時舊幾何及語意不變。預先驗證 checked arithmetic、try_reserve 和容量計畫。Allocation 針對可回報配置失敗，不承諾 OS OOM 生存。正常輸入不 panic，內部 invariant 違反不可悄悄回 false。重建前 fail open。
- Stats 為 #[non_exhaustive]，pub q,slot_bits,epoch,growth_steps,periods:u8，pub slots,len,used_slots,allocated_slots,blocks,capacity_bytes,directory_bytes,marker_slots,growths,moved_entries,peak_scratch_bytes:u64。capacity_bytes 包含 directory 與 allocator requested capacity，另報額外尾端空間及 metadata，不重複加總。分清目前值與累積值。主計數 checked，純 telemetry 可 saturate。validate 檢查 run、marker、目錄、計數與合法槽，報錯含 index 與類別，不含原始鍵。
- get/insert/delete 以預期常數查單 run 為目標，惡意偏斜、長 cluster、void、grow 會增加成本。同步擴張可能長時間停頓。不可宣稱硬即時、無限容量、恆定 FPR 或絕對記憶體上限。

## 必做 doctest
```rust
use zeno_filter::{Config, ZenoFilter};
let mut f = ZenoFilter::new(Config::new(8, 8, 4))?;
let digest = 0x91ab_f37d_1020_0042;
f.insert_hash(digest)?;
f.grow_one()?;
f.insert_hash(digest)?;
f.remove_known_hash(digest)?;
assert_eq!(f.len(), 1);
assert!(f.may_contain_hash(digest));
# Ok::<(), zeno_filter::Error>(())
```
