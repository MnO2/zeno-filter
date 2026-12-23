# 04　驗收工具與故障案例

## 現成命令

- ./scripts/check.sh bootstrap　rustfmt、Rust 自測、2048 筆 golden trace 生成與精確 multiset 重播、整數表再生、Lean build 和 axiom audit。此模式無 candidate。
- ./scripts/reference.sh　核對官方檔案 SHA-256，在臨時目錄編譯 C++，先做固定 cohort 的完整前綴 oracle，再跑自動擴張。指定 w r 例如 ./scripts/reference.sh 8 2。4 4 為獨立異常診斷，勿讓 CI 預期它一定失敗。
- ./scripts/check.sh candidate　M1 先建立 Cargo.toml、Cargo.lock、src/lib.rs，並由 tests/contract.rs 接上共用套件。會連接 harness/subject.rs、跑 release replay、clippy、debug/release 測試、明確要求 candidate_contract 真有執行、rustdoc。candidate 失敗不可改 golden 逃避。
- 自訂 trace：rustc --edition 2021 -O harness/trace.rs -o /tmp/zeno-trace，再執行 /tmp/zeno-trace churn 42 2048。支援 insert、mixed、churn、duplicates、hot。欄位 seq,op,hash，seq 從零、I/D/Q 與 16 位十六進位。hot 專測高位偏斜。replay.rs 預設僅精確檢查刪除合法性及統計，--cfg candidate 時另查所有 positive 與最終 live，多報另計，不要求不存在者一定 negative。計時另做。

harness/contract.rs 的 cohort 以低負載強制跨 5 個 period，r=1,2,3,4,8，fixed/widening，遍歷 2048 個出生前綴。collision 同時驗證最長匹配和多份刪除。churn 三 seed 各 4096 edits。regression 讀固定 C++ digest 序列，含第 1617 次。bootstrap 只執行兩個獨立單元測試，真實候選才跑以上套件。全域 oracle 與 candidate 的 prefix 判斷必須獨立，嚴禁以 production helpers 代替測試規格。

## Opus 必補的測試

| ID | case 與預期 |
|---|---|
| T01 | q=5/6/40/41、w=3/4/32/33、q+w−1=64/65、r=0/1/3/8/9、α 邊界。巨大配置只跑純 planner。auto off 觸發 Full、強制空表成長、錯誤不丟 live。 |
| T02 | 對 schedule.csv 全 630 列做 table diff。q≤13 全 slot inverse，大域取 0、1、B−1、所有二冪附近與隨機。s=0 原地不動仍只處理一次。 |
| T03 | 任意 lane、跨 u64、63/64/65、offset 在上限前後（單元測試上限 255，`tests/properties.rs` 走真實的 65535）、空洞、長 run 跨至少 5 block、尾端集中、rank/select 與朴素逐 bit 模型。 |
| T04 | 所有 w=4..10 普通字碼、marker、0、counter 邊界、跨 digit、減到零、截斷或非法串。decode 應有界停止，不能 panic 或誤吞下一筆。 |
| T05 | Fig.5、7，小域正向搬移 mutant 必被抓。無更新強制擴張前後所有查詢相同；保留 old cohort，插入 fresh 對照 widening 不使舊 token 憑空增位。 |
| T06 | 兩鍵同 prefix 不同 suffix，先舊後新，兩種刪除順序。用只有一份長一份短的最小反例驗證刪最短會漏報。不可假設最後刪除必為 negative。 |
| T07 | A、BB、BCCB、兩側相接、巢狀、同寬多重覆蓋、刪頭尾/中間、最後 C、刪光一個 run、跨 gap 和空 run 的逆掃。lazy 與 eager 比每一個 live，再清理並比語意。 |
| T08 | 每個 allocation site 注入第 k 次失敗，含 grow、delete 需要額外 slots、widening。逐步對照 logical len、舊鍵查詢與 validate，修復後可繼續操作。 |
| T09 | 預先準備單一超長 cluster、全 0、全 1、密集重複、極低 max_q，驗證有界終止。用 instrumentation 禁止 production 保存全 digest、全表影子或把 missing 隱藏為永遠 true。 |
| T10 | C++ 校驗 digest、independent prefix oracle、4/4 異常重播。禁止用 C++ 結果推翻已知 live 集。 |
| T11 | 各自對 clear、合法查詢、失敗重試、max_q 關閉、連續 N 變化做 property tests。抽樣查詢的 fresh FPR 用統計區間，不以單次差異作錯誤。 |

PR 跑固定種子、縮小域窮舉（4–6 位 digest toy model、序列 I/D/G 長度 ≤5、每一步全查），缺失刪除獨立列為負例。nightly 至少 100 × 10k legal edits，30 分鐘 stateful fuzz，記錄 seed、初始參數、shrunk trace、epoch、第一個錯值。加入跳過 void 子分支、錯用最短 fingerprint、offset 截斷、少消耗一位、提前改 w、跳過 slot 0 六個 mutation。CI 分 stable/MSRV、debug/release、Lean、Linux x86_64、macOS ARM64，Miri 跑縮小案例。標記所有未實測平台。
