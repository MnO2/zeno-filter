# 目前進度

M0 至 M8 的本機部分已完成，引擎沒有已知的正確性錯誤，crate 尚未發布。各里程碑的退出條件見 [ROADMAP.md](ROADMAP.md)，每個階段做了什麼、當時怎麼驗證見 [docs/history.md](docs/history.md)，設計取捨見 [docs/decisions.md](docs/decisions.md)，證明涵蓋的範圍與已知落差見 [lean/REFINEMENT.md](lean/REFINEMENT.md)。

這份檔案只寫現況。每階段結束時更新這裡，並把細節加到 `docs/history.md` 最後。

## 最近一次驗證　2026-12-24

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。公理僅 propext、Classical.choice、Quot.sound | `./scripts/check.sh candidate` |
| 突變 | 45 個全部被抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 5,000 × 10,000 次操作，種子 95510001，通過 | `ZENO_SOAK_CASES=5000 ZENO_SOAK_SEED=95510001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 147,097 次、`hostile` 377,502 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| CI | `84f4d9d`：Linux 上六項全部通過，含 45 個突變、MSRV、Miri 與官方 C++。macOS 15 沒有執行，GitHub 派不出執行機，整次因此標為失敗。macOS 上次通過是 `8b9dd36` | [執行紀錄](https://github.com/MnO2/zeno-filter/actions/runs/51665324257) |
| Nightly | `50b9bf0`：長歷史 1,000 × 10,000 次操作，兩個 fuzz 目標各 30 分鐘，通過。用的是加量前的設定 | 每晚 UTC 03:17 |

- 證明只涵蓋 Lean 模型。與 Rust 的對應靠共同向量和測試。
- 效能數字見 `docs/benchmarks.md`，大多早於 D14 至 D17 的改動，沒有重跑。各次改動的影響記在 `docs/history.md`。

## 尚未驗證

- **Linux、x86-64 的效能**　功能測試已在 CI 通過，速度與記憶體沒有量測。
- **最近兩次重構在 GitHub 上的結果**　`84f4d9d` 還缺 macOS；之後的改動還沒推送。
- **改過的 `nightly.yml`**　語料快取與 50,000 組長歷史還沒在 GitHub 上執行過。快取要到第二晚才看得出有沒有接續。
- **E6（並行）、E8（儲存引擎）、VM**　依規格另案，未做。
- **Aleph、InfiniFilter 對照**　沒有可用的基線，E5、E7 以立即刪除版、整表複製版、可擴充 Bloom 與固定容量版代替。
- **硬體快取失誤計數**　macOS 需要額外權限，E4 只量時間與大小。
- **官方 C++ 4/4 漏報的根因**　未定位。Rust 在同一 digest 序列零漏報。
- **官方 C++ r=8 當掉的原因**　未調查。15 次全部以斷言失敗或記憶體區段錯誤結束，基準中列為失敗組。
- **安靜機器上的計時**　量測時負載為 11–16（12 核心）。報告以 CPU 時間為主，離散度與信賴區間都有列出。

## 發布前需要決定

- 是否發布到 crates.io。repository 網址已填，README 內的相對連結要靠它才能在 crates.io 上使用。
