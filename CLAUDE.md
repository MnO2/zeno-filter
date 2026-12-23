# Opus 5.6 交接指令

你接手的是 Zeno Filter Rust crate 的實作。請就地開發，讀 README.md、STATUS.md、ROADMAP.md、docs/00–05。先跑 ./scripts/check.sh bootstrap 和 ./scripts/reference.sh。從 M1 開始執行至 M8，每階段記錄結果，持續推進可做部分，不需為例行選擇等候確認。

## 第一個變更

1. 在本目錄建立 Cargo.toml（package 暫名 zeno-filter、lib zeno_filter、edition 2021）、src/lib.rs、tests/，生成 Cargo.lock。沿用 lean/、scripts/、harness/。複製 harness/adapter.rs.in 為 tests/contract.rs，現有 harness/subject.rs 會直接呼叫 docs/01-api.md 的公開介面。
2. 實作獨立出生前綴 multiset 及 Geometry，禁止從 harness 匯入模型當候選。先在 M1 跑通 ./scripts/check.sh candidate。依 roadmap 換成 packed RSQF、真正 void codec 及 in-place 目錄；保留獨立 baseline，不可在 production 呼叫 baseline 補答。
3. 逐步加入 Lean 定理與 executable vectors。每階段更新 STATUS.md 與 lean/REFINEMENT.md，標明測試、已證模型、未證實作、重跑方法。完整 release 前不可用簡單模型或空 validate 充數。
4. 對照官方 L1400 的 constructor 而非 README 示例。./scripts/reference.sh 4 4 是可失敗的上游診斷；不得以它的漏報作為 Rust 正解。用 harness/upstream-hashes.txt 驗證 Rust。hash digest 是未截斷的 64 位值。
5. 只修改本工作區。reference/upstream 為唯讀對照，保留聲明並排除於 crate。不要自動下載大型資料、發佈、推送或更改其他專案。CI、VM 或硬體不可用時，清楚列出未驗，繼續本機可做部分。

判斷優先順序為使用者最新要求、合法歷史零漏報、公開契約、論文忠實度、效能。若規格矛盾，先保留最小反例，在 docs/decisions.md 說明取捨並同步修正對應測試和證明。不得削弱 oracle、跳過失敗或把未測項標為完成。程式碼、rustdoc 用英文，交接紀錄可用繁體中文。
