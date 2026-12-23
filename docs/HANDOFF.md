# Zeno Filter · Rust 實作交接包

> 這是實作開始前的原始說明，保留供查。目前狀態見 [STATUS.md](../STATUS.md)，crate 使用說明見 [README.md](../README.md)。

目標是讓 membership filter 每 r 次擴張翻倍，降低常駐及擴張瞬間的記憶體成本。最重要的驗收條件是在合法的插入與刪除歷史下，任何仍存活的鍵都不能漏報。

**從 [CLAUDE.md](../CLAUDE.md) 開始，按 [ROADMAP.md](../ROADMAP.md) 推進，進度見 [STATUS.md](../STATUS.md)。** 現有內容為規格、驗收工具、官方 C++ 對照及 Lean 4 起始模型。Rust 實作從 M1 開始。

| 文件 | 用途 |
|---|---|
| [00　論文與官方原始碼](00-source.md) | 固定 commit、關鍵行號、上游反例、設計差異 |
| [01　公開 API](01-api.md) | digest 契約、重複、刪除前提、配置與錯誤 |
| [02　核心結構](02-engine.md) | RSQF、位元格式、stretch、反向原地搬遷、void |
| [03　Lean 4](03-lean.md) | 七個起始引理、證明順序、合法歷史與模型邊界 |
| [04　測試](04-validation.md) | oracle、差分、故障注入、回歸與 CI |
| [05　Benchmark](05-benchmark.md) | 論文八組實驗、峰值、停頓、FPR、退版判定 |

## 快速開始

需要 stable Rust、rustfmt、clippy、Python 3.9+、elan 的 leanprover/lean4:v4.36.0、C++20 編譯器、shasum。工具鏈安裝後可離線跑 M0。

```sh
./scripts/check.sh bootstrap
./scripts/reference.sh
# M1 建好 crate 及 adapter 後
./scripts/check.sh candidate
```

上游小槽寬異常請另跑 ./scripts/reference.sh 4 4，這不是必須通過的官方測試。Rust 必須通過該 digest 序列的零漏報驗收。reference/upstream 的六個直接相關標頭來自 [Zeno](https://github.com/heyminkim/Zeno/tree/ce1042265236cdaa39763f5af01a52d03f9c38d7)，沿用 [BSD-3-Clause 聲明](../reference/upstream/LICENSE)。本包未決定未來 Rust crate 的發行授權。

## 可直接貼給 Opus 的提示

> 請依 CLAUDE.md 和 ROADMAP.md 在此實作 Zeno Filter。先跑 bootstrap 和官方預設 reference，由 STATUS.md 的 M1 開始，把 Rust crate、Lean 4、測試與 benchmark 做完。逐階段記錄結果，不要停在 reference model，也不要自動發佈。
