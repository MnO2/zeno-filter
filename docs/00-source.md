# 00　論文與程式碼對照

Hyuhng Min Kim、Navid Eslami、Niv Dayan，[Zeno Filter: To Infinity in Tiny Steps](https://nivdayan.github.io/zeno_filter.pdf)，PACMMOD 4(3), 251，SIGMOD 2026，[DOI](https://doi.org/10.1145/3802128)。閱讀版本 SHA-256 為 6bd94ee19a8b9ea35b29c899364e647321e78872845a6043c3b2b4dbac8822b9。

[官方倉庫固定版本](https://github.com/heyminkim/Zeno/tree/ce1042265236cdaa39763f5af01a52d03f9c38d7)。下表的 L 為本地 [include/zenofilter.hpp](../reference/upstream/include/zenofilter.hpp) 行號。reference/upstream 僅含這個 header、其五個本地相依標頭、README、BSD-3-Clause LICENSE。以 reference/SHA256SUMS 核對。原文/實作、Rust 選擇及待驗主張要分開記錄。此快照只供開發對照，排除於 Rust 發行套件，保留原始聲明。不要執行上游全套 scripts 或下載資料作為一般測試的一部分。

| 依據 | 實作讀法與 Rust 決策 |
|---|---|
| §§1–3，Fig.1–4 | RSQF、InfiniFilter 與 Aleph 是背景。分開量穩態空間、擴張額外峰值和 void 輔助成本。Zeno 用 hash 高位 quotient，犧牲有效 payload 的最高位。 |
| README 與 L1400–1512、[實驗入口 L84](https://github.com/heyminkim/Zeno/blob/ce1042265236cdaa39763f5af01a52d03f9c38d7/bench/exp_fractional_expansion.cc#L84) | README 範例傳 (20,8)，實際第一參數是 q，第二是 q+w。欲取 4096 slots、實體 8 bit，呼叫 (12,20,0,r,Default,0,0.9)。新鍵有效 7 bit。constructor 預設 auto_resize 關，wrapper 另開。 |
| L1033–1153、1541–1673、2826–2920 | insert_unary、sanitize_hash、check_fingerprint。Default 以 MurmurHash64A 對本機 8 bytes 雜湊。kKeyIsHash 跳過內部編碼，不能把 raw u64 digest 當該旗標輸入。Rust 直接接完整 hash，兩端比對採 probe 輸出的 hash。 |
| §4.1 Fig.5、L1674–1710、2041、2450–2545 | C++ 中間 N 以 double 逐步相乘取整；映射乘累積比，反算 ceil，週期結尾回到 2 的冪。Rust 以固定表與整數映射消除跨平台浮點邊界。官方 q=8,r=4 前五個 N 實測為 256,304,361,429,512；Rust 為 256,304,362,430,512。邏輯 prefix 可比較，slot ID 不能逐一比。 |
| §4.2 Listing 1、L939–955、1457–1499、4000–4014 | directory 每層交替倍增 data block 數量、大小。kUnitOffsetBits 為 0，按 64 槽基本單位定位，勿依過時註解寫死 4096。xnslots 額外留約 10√N，不能視為不會溢出。 |
| Fig.7、iterator.hpp L181–414、L1790–2548、4746–4786 | 倒序看舊 canonical run。中間 epoch 整 run 搬移，period 解碼再分流。widening 使用新舊寬度和低位緩衝。Rust 不複製特定 6144 常數。另見 [VM](https://github.com/heyminkim/Zeno/blob/ce1042265236cdaa39763f5af01a52d03f9c38d7/include/zenofiltervm.hpp) 的 mmap/mremap 路徑。 |
| §4.3 Fig.8–9、L2140–2380、3365–3689、3690–3942 | 論文 B=全一、C=全一減一。C++ 局部變數 A=全一、B=全一減一。singleton 在實體升序掃描讀到後者再前者。不得以變數名稱推論語意。普通項刪最長匹配，再處理 void。 |
| L2949–3364、4159–4745、4822–4962 | 位元欄位、rank/select、run shift 與可變計數。offset=255 慢路徑要回推，勿截斷。counter 0、1、2、3、remainder=0、全一都有分支。 |
| §4.4、pc.hpp、L1294–1301、4015–4158 | 區域預設 4096 slots，擴張涉及來源和目的群。partition counter 暫存至越過 100，load 讀 global。單執行緒 shim 仍可能遲觸發。Rust 精確計數，排他寫入，不搬用 detach、跨區 lock 或非原子競爭。 |
| §5 Fig.10–17、§6 | 對應實驗見 05。論文使用 16-bit 實體 slot、預設 α=.9。fixed FPR 會隨 period 增長；widening 是分布假設下的分析。有限 hash 和位址空間均有上限。 |
| L2551–2825、[bench wrapper](https://github.com/heyminkim/Zeno/blob/ce1042265236cdaa39763f5af01a52d03f9c38d7/bench/zenofilter_template.hpp) | contract 路徑另建 filter；wrapper 的 contract 為空，remove 回傳 true。不能以 wrapper 成功證明刪除或收縮正確。 |

## 本地 C++ 觀察

執行 ./scripts/reference.sh。Apple Silicon、C++20 -O2、單執行緒 kNoLock，arm 使用空的 immintrin.h 走原碼既有 scalar fallback，macOS 另提供固定 CPU 0 的 sched_getcpu。未修改上游標頭。非 Linux x86 原生效能數據。

- 固定 48 筆、q=8,w=4,r=2，強制成長 10 次，11 個狀態各查 4096 個 key。Python 獨立檢查 11-bit 前綴集合，45,056 次皆符合。最初 4096 個 seed=0 digest 已存 harness/upstream-hashes.txt。
- 自動擴張 q=8,w=16,r=4，4096 次插入，各檢查點回查至今所有 key，觀察見 reference/default.csv。只檢查列出的點，不能由此推論任意工作負載 FPR=0。
- **單獨診斷** ./scripts/reference.sh 4 4。原探針在第 1617 次插入檢查點 N=2435 多次出現數百個 false negatives（數量不固定），返回時曾停滯。保存一次 stdout 於 reference/observed-4-4.csv。現行探針發現 miss 就 _Exit(3)，外層另有 10 秒 timeout。這是當前環境的反例，未定位根因，不能外推原生 Linux。請在 x86 Linux 匯出第一個 miss 與操作序列，以 ASan、UBSan、不同優化層重測；保留所有結果。Rust 必須對相同 digest 序列零漏報。官方異常不可當成預期 Rust 答案。
- **r=8**　`benches/official.cpp` 以 q=8、w=16、r=8 自動擴張，2026-12-22 在同一台 Apple Silicon 上 15 次全部當掉：斷言失敗（例如 `find_first_empty_slot` 的 `t >= 0`）或記憶體區段錯誤。記錄逐步擴張的那次，在第 406 筆的第 7 次擴張之後發生。根因未定位，不能外推原生 Linux。
