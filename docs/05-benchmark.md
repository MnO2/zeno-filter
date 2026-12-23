# 05　效能實驗與決策

核心問題是**相同可接受 FPR 下，少掉多少峰值記憶體，代價是多少次搬移與多大的寫入停頓**。若 filter 與 cache 共用固定預算，量測整體 disk reads 和 p99。不要用 throughput 一個數字決定預設 r。

## 公平性

先用 correctness pass 篩掉任一漏報、錯誤刪除、容量提前耗盡或輸入不相同的組別，失敗照列。release binary 每個 trial 獨立行程，每組預先產生相同 digest。Rust 預雜湊與 C++ Default 包含 hash 成本不可混算。端到端採相同 key，Rust 測試程式另計相同 MurmurHash64A 轉換；純 filter 測試記錄前處理邊界，不得不經查證改傳 kKeyIsHash。相同 nominal w 及相同 measured FPR 各做一組。真值由精確 key set 判定，包含 digest collision 的測試另報。記錄官方 commit、架構、shim、編譯旗標、實際 growth checkpoints、seed、資料雜湊與 allocator。

| 實驗 | 比較與驗收 | 論文 |
|---|---|---|
| E1 | q₀=8、w=16、α=.9，r=1/2/3/4，另加 8。每一步前後量 N/used、N/len、moved/insert、負查詢和正查詢。α=.75/.85/.90/.95。對照理想 2^(1/r)/α 與 g/(g−1)，不要當成實測 RSS。 | Fig.10 |
| E2 | 相同 logical 算法 out-of-place、segmented in-place、固定分頁、官方 directory C++，Linux VM 獨立。比較 live 與 peak，標出同時存在的目錄、尾塊、scratch、widening 舊塊。 | Fig.11 |
| E3 | Fixed/Widening 同 w₀，w=4/8/12/16，按 period 和出生 cohort 回查，記 payload 長度分布、void、FPR、bits/key。4 bit 當壓力測試。 | Fig.12 |
| E4 | 同資料量比較固定 64 slots、4 KiB 與幾何目錄。directory pointers、reserved bytes、尾端浪費、load/cache misses、查詢 ns。對 log N 作 log-log 圖。 | Fig.13 |
| E5 | 小 w、r=1，至少 8 個完整 period，逆序合法刪除、交錯刪除、相同 prefix churn。對比 eager、lazy 與可取得的 Aleph。報 marker slots、cleanup、最慢刪除、殘片及 retained capacity。v1 不做 contract，不能宣稱重現原文四次縮容。 | Fig.14 |
| E6 | 排他 v1 單執行緒為基線。可量 RwLock 外包 1/2/4/8 readers + writer 的 pause。論文 region locks、VM 與並行 expansion 另案，避免錯誤重現宣稱。 | Fig.15 |
| E7 | 比較相同 trace 的 scalable Bloom、RSQF/Infini/Aleph、固定容量 filter（已知終點，另標）、可用官方基線。無 delete 支援者只跑 insert/query。 | Fig.16 |
| E8 | 先以 synthetic 512-byte records 和固定 cache budget 模擬，再視可用性跑 WiredTiger Books/OSM。原文每組 100M、8-byte key + 504-byte value、filter+pool 預算 1%、1/64 到全量。扣除 filter 真實 peak 並列 disk I/O，不把模擬當資料庫實測。 | Fig.17 |

## 可重現 runner（M7）

新增 cargo bench --bench growth 及獨立 bench driver。小型 PR 僅校驗 digest、分支覆蓋和 smoke。正式 uniform、mixed、churn 採 n=2^16,2^20,2^24，q₀=8/12，r=1/2/4/8，seed=7/42/2026，固定 w=16，另抽典型點掃其他參數。勿跑所有維度笛卡兒積。偏斜使用熱 key 重複與高位集中兩種，明列驗證差異。每個組合拋棄式暖機、至少七次獨立重跑、輪替 baseline，分吞吐、延遲、記憶體、FPR 四個 pass。生成/解析、oracle、檔案輸出均在計時區外。預載 trace 佔用另報，不能把 exact set 算成 filter。

- 吞吐含所有 grow 時間，另列 steady ns/op、growth duration、每次最大停頓、p50/p95/p99/p99.9、最差單步、搬移項數和真實 bytes copied。樣本不足 100 個預期尾端事件不報該 percentile。growth 少時逐次報值。
- 記憶體使用獨立 process 的 allocation 計數器捕捉 grow 內短峰，另記 RSS 高水位、10ms 採樣、current virtual bytes。macOS 與 Linux 統一換 bytes。peak_extra=峰值−max(前,後)，扣除外部資料後報 peak filter bytes、8·bytes/len。另列 unique-key 分母，空集合以 NA 表示。比較前確認 allocator 是否保留釋放頁。
- 查詢於剛擴張及緊鄰擴張前各做 100k positive/negative latency probes。FPR 另以 disjoint uniform negatives 至少 1M，稀有事件以先導樣本決定**另一次固定**樣本量（目標約 200 FP，上限 100M），報分子、分母、Wilson 95% CI。零命中也報上界。不要把公式 (4)(5) 當對抗性輸入保證。
- results/<commit>/<case>/ 保留 manifest.json、raw.csv、growth.csv、summary.md、reproduce.sh。每列至少 trial,seed,impl,q0,w0,r,alpha,regime,epoch,period,len,distinct,slots,used,ns,fp,negatives,fn,dir_bytes,heap_live,heap_peak,rss_peak,scratch_peak,relocations。統計 paired ratio、median/IQR、bootstrap 95% CI。記錄 CPU/OS/rustc -Vv/flags/commit/allocator。不得將作者倍率當 Rust 結果。
- 第一版交付 peak-vs-pause 與 FPR-vs-bits/key 圖、最適 r 的 workload 表和輸的案例。相同機器上相對上版 throughput 退步 >10%、峰值 >10% 或 p99 >15% 且重跑 CI 支持時，先定位再發版。門檻為專案建議，正確性錯誤無容忍值。
