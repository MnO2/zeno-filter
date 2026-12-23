# 02　核心演算法與資料布局

## 1　幾何（geometry.rs）

p 為完成的倍增期數，q=q₀+p，B=2^q，e∈[0,r)。w 是實體寬度，fresh payload f=w−1。N 為 canonical slots，另有 overflow tail 與 directory 尾塊浪費。**每期 r 步翻倍**，r=4 的近似相對容量為 1、1.1892、1.4142、1.6818、2。

採離散化變體，方便形式化與跨架構重現。N=⌊2^(q+e/r)⌋，由 scripts/schedule.py 整數根生成 harness/schedule.csv。生成並提交常數 Rust 表，測試逐項對照，build.rs 不需 Python。設 i 為 digest 的前 q bits，s=⌊i·N/B⌋，反算 i=⌈s·B/N⌉，再檢查 forward(i)==s，否則此處是 gap。乘積用 u128。N≥B 使映射嚴格遞增，無原像的槽不能設 occupied，但可容納 displacement。中間步從舊 s 還原 i 再用新 N 計算，禁止把 s 連續相乘取整。論文 Fig.5 q=2、r=2 的示意映射請獨立測，離散版 3→3，論文 3→4，這是有意的幾何差異。q=8 的 362 與 361 也要測。

e+1<r 時只移 run，保留內容與 w。否則 e 歸零、q 加一、p 加一。Fixed 不變寬，Widening 用官方離散 w₀+2⌊log₂(p+1)⌋，只提高新插入的有效位數。事先檢查 q、w、digest 位數、索引、bytes，依序報 CapacityLimit、WidthLimit、HashBitsExhausted、LayoutOverflow。w 的增加不能杜撰任何舊 hash bits。

## 2　語意與字碼（tests/support/prefix_model.rs、codec.rs）

獨立參考模型在插入當下只記長 k=q+w−1 的 digest 前綴 token。實際儲存普通項是 quotient 隱含在 run、餘下 m=k−q>0 bits 存在槽內，從 MSB 依次為 w−m−1 個 1、一個 0、m 個 data bits。以有效長度比較 digest 接續 q 的高 m bits。fresh 的第一個 bit 是 0。例 w=5，0|1011，倍增後 quotient 末位加 1，槽成 10|011。若同時變寬到 7，則為 1110|011。m=1 時消耗最後一位轉 singleton。先辨認 marker 避免對全一資料算無效 shift。

period 結束時非空 payload 取 MSB d，放到新 quotient 2i+d，剩餘 bits 不變。舊 void 缺乏 d，兩個子地址都必須涵蓋。普通 token 的有效前綴在整個生命週期不變。無刪除且沒有新插入時，任何查詢結果在擴張前後相同，包含 false positives。

每個 run 先按編碼值升序存普通項，後存 marker 語法。相同碼保留 multiplicity。早期每份一槽，正式版需壓縮 counter；對照 L4822–4962，測 remainder=0、非零、B/C、count=1/2/3/4 與進位。若自訂格式要提出自定界證明、容量界和位元成本，不能依賴獨立 hash map。decode 必受 run_end 限制，損壞回錯，禁止跨 run 讀。擴張拆分、delete 重編碼都要計實際槽位。

## 3　RSQF（storage.rs、table.rs、rank_select.rs、runs.rs）

64 slots 一個基本 block。occupied:u64 對應 canonical，runends:u64 對應 physical，offset 記前面 runs 佔據本塊起點的延伸量。位元 j 以 LSB=0。先用 usize offset 作基準，再壓縮並以最大值作重新計算 sentinel，必須能非遞迴地找回長 displacement。原規格用 u8、255，現用 u16、65535，理由見 decisions.md D14。每塊 64w 位的 payload 恰為 w 個 u64，可用安全 byte slice + from_le_bytes 避免未對齊讀。跨字讀寫保持兩側不變。若為了對齊使用額外空間須計入 stats，每 64 slots 有 18 bytes metadata，即 2.25 bits/slot（論文的 u8 offset 為 17 bytes、2.125）。

全域第 j 個 occupied 對應第 j 個 runend。run start=max(s,前一個實際 run end+1)，第一個 run 從 s 開始。快速定位用本塊 occupied inclusive rank、位移後的 runend select（從 0 算），超出當塊就扣 popcount 繼續。occupied=0 不代表 physical slot 空。插入尋找下一個可用 physical hole，payload、runend 依正確方向移位，occupied 只在建刪 run 改動。刪除左移直到 gap 或下一個未位移 run，不得移至 canonical 左邊。先以全重算驗證受影響 offset，再最佳化。禁止 circular wrap。尾部預留 ceil(10√N) 只作 heuristic，不足需可擴充，所有容量計算有界。

## 4　Directory（storage.rs）

Q=64。slot s → unit u=s/64，lane=s%64。j=u+1，l=floor(log₂j)，a=⌊l/2⌋，b=⌈l/2⌉，base=2^a·(2+(l mod 2))−2，inside=(j−2^l)>>b，directory index=base+inside，unit_offset=j mod 2^b。第 l 層有 2^a 個 data blocks，每個 2^b 個基本 blocks。用 Vec<DataBlock> 持有各自有 allocation 的 packed Vec<u8>，不得為每個基本 block 配置。擴張只追加需要的 data blocks，directory 自身 realloc 峰值單列。記錄每個 block 的 layout version，不能用新 w 解讀舊 payload。測 u=0..10 與每個 2^l−1 前後。

## 5　反向原地擴張（growth.rs）

1. plan(next) 只讀驗證幾何、最終與中間最大 physical 尾端、counter 展開、void 複製、位寬、可配置性與 scratch 上界。可先做兩趟不保存整份搬遷清單。記憶體不足在破壞舊資料前退出。必要時明確回 ScratchLimit。不可把完整影子 filter 或全鍵表包裝成 in-place。
2. 先用 out-of-place 版本做 differential baseline。in-place 以**舊 canonical** 從大到小逐 run 解碼，先存 predecessor，再摘除來源，再插入目的。零號和目的等於來源都必測。中間 epoch 不拆 run；period 對每項分流。不能只用目的 canonical≥來源證明安全，physical shift、同一 block 新舊 layout、未決 void 邊界都需額外不變量。
3. 建立 processed suffix / unread prefix 分界。任何寫入觸到未讀 bytes 前都要有可恢復副本；分界追蹤用邏輯位置，不保留 Vec 指標。widening 逐 data block 轉換，允許單一過渡塊與受界 scratch。小塊同源同目的需獨立測試。每次提交前 verify 目標 rank、run 數及 logical copies。
4. 禁止在 destructive phase 進行可能回 Err 的配置。設計可採預配置尾塊、單一可重用 scratch 與有界 run chunks。若 widening 需逐塊配置，採可恢復的 per-block layout（先等價 widening，保留舊有效 m，成功後才做 q 轉換，失敗可退回舊幾何），另證混合 layout 安全；若做不到，必須標為 out-of-place 實驗版。沒有可證安全的低峰值方案前不可聲稱完成。
5. 只在一致狀態更新公開幾何；刪除和插入使用同一 growth plan。固定工作量下報額外峰值、最大 cluster、scratch 與失敗次數。預期 O(√N) 目錄不代表 adversarial run 或 stack 必然是 O(√N)。

## 6　Void 與刪除（void.rs）

用論文記號 B=2^w−1、C=B−1。長度一 A 在同一 run 用 C 後接 B escape，長度 2 為 BB，4 為 BCCB。長度 2^d 的序列對應對齊的**原始 quotient** 區間，不是 stretched 槽的相鄰物理位置。跨 runs 的 B/C 與同 run 內的 escape 要先按計數文法解碼。重疊區間為相同、包含或互斥。先刪最長 matching 普通項，再選最短匹配 void，A 優先於 B、B 優先於 C。不得按第一個命中的碼刪除。

- M2 用明示 dyadic intervals 做測試基線。M4 先達成無外表、自定界、可 eager 刪整序列的 packed 版本。Eager 需解析最內層相容序列，先完整 decode 測試，之後才做局部掃描。禁止生產版依賴原始 key side table。
- M5 完成論文 lazy。A 可直接消耗一份。C 可少一份；B 不可直接抹掉造成界線消失，保留邊界並在 run 尾追加已刪標誌，必要時插入 C delimiter。處理最後一個 C、所有覆疊層消失及多重計數，依 Fig.9 與 L3690–3942 先寫完整 transition table，再填 code。不能把 placeholder 視為新的 live occurrence。
- 於 period 的逆向掃描以原 quotient 奇端 push，偶端 close，追蹤 active、缺少份數、delimiters 與待清項，先消除最短被刪序列，再倍增存活者。空 run 也可能代表缺口，需處理連續空白。中間 epoch 只搬完整 marker stream。若無法從局部證明，退到 eager 並列為待完成，不能用猜測清除仍有 live key 的 token。每一條 transition 以小域窮舉和獨立模型驗證；lazy 殘留可以多報，絕不漏報。
