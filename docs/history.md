# 階段紀錄

各階段完成當時的紀錄，依時間排列，新的加在最後。數字與「尚未」等說法都以當時為準，目前狀態見 [STATUS.md](../STATUS.md)。

## M0　2026-12


- Apple Silicon 上 bootstrap 通過。Rust 兩項獨立自測、2048 事件 replay、630 列幾何表、Lean 4.36.0 七個基礎引理的公理稽核。僅在外部暫存目錄以一次性模型驗證 candidate 指令接線，未交付該替身。
- ./scripts/reference.sh 預設成功，45,056 次固定 cohort 查詢符合前綴模型。./scripts/reference.sh 4 4 出現漏報和原始程序停滯，案例見 docs/00-source.md。此處沒有原生 Linux、VM 或並行測量。
- 在真正的 Cargo crate 建立前，./scripts/check.sh candidate 應以 exit 2 拒絕驗收。不是 bootstrap 失敗。

## M1　2026-12-22　完成

- 範圍：公開 API、設定檢查、整數幾何、錯誤型別、以出生前綴 multiset 實作的第一版引擎。該引擎之後移到 `tests/support/prefix_model.rs`，只作獨立對照。
- 檔案：`Cargo.toml`、`src/{lib,config,error,geometry,schedule}.rs`、`scripts/gen_schedule_rs.py`、`tests/{contract,config}.rs`、`lean/Zeno/{Schedule,Geometry,Tokens}.lean`。
- 結果：`./scripts/check.sh candidate` 通過，candidate 誤報 4/512。
- 測試：T01 `tests/config.rs`；T02 `geometry::tests`（630 列、小域全反算、大域邊界）；T06 `deletes_consume_the_longest_prefix`。
- 證明：P1 幾何、P2 前綴 token 與合法歷史不漏報，公理僅 propext、Classical.choice、Quot.sound。只涵蓋模型。

## M2–M6　2026-12-22　完成

正式引擎是 packed RSQF，不呼叫任何基線。

| 階段 | 內容 | 主要測試 | 證明 |
|---|---|---|---|
| M2 | 非壓縮 runs 與 out-of-place 擴張，保留在 `tests/support/runs_model.rs` | `tests/models.rs` 兩模型與正式引擎逐步比對；突變 `forward-move` 被 17 項測試抓到 | – |
| M3 | 64 槽單位、rank/select、位移、offset 飽和、尾端追加、獨立 validator | `table::tests`、`rank_select::tests`、`codec::tests`、`validate_detects_damage` | P3、P4 |
| M4 | 自定界 void 標記區，無側表 | `small_void_forests_exhaustively`、`split_matches_the_interval_definition` | P5 |
| M5 | 延遲刪除與倍增前清理 | `lazy_equals_eager`、`short_operation_strings_exhaustively` | P5 |
| M6 | 幾何目錄、原地擴張、逐塊變寬 | `in_place_equals_out_of_place`、`every_allocation_can_fail`、`shrinking_runs_leave_room`、`tests/memory.rs` | P6 |

- 證明只涵蓋 Lean 模型。與 Rust 的對應靠測試，已知落差列在 `lean/REFINEMENT.md`。
- 設計取捨與最小例子見 `docs/decisions.md`。

## M7　2026-12-22　本機可做部分完成

| 項目 | 結果 | 重跑 |
|---|---|---|
| P7 端到端證明 | `query_no_false_negatives` 等，公理僅 propext、Classical.choice、Quot.sound | `python3 scripts/audit.py` |
| Lean 與 Rust 共同向量 | 6 組、4742 個操作，答案與每個佔用槽的位置、內容全部一致 | `python3 scripts/lean_vectors.py`，再跑 `cargo test --features internals --test lean_vectors` |
| T11 屬性測試 | clear、拒絕後重試、max_q、槽數表、誤報率落在理論值 5σ 內 | `cargo test --test properties` |
| 長歷史 | 1,000 × 10,000 次合法操作，與兩個模型同步，通過 | `ZENO_SOAK_CASES=1000 cargo test --release --test soak -- --ignored`（未設時跑 100 組） |
| Fuzz | 兩個目標各 30 分鐘，`legal` 569,271 次、`hostile` 3,333,398 次，無失敗 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri | `tests/small.rs` 通過 | `cargo +nightly miri test --test small` |
| 突變 | 17 個全部被抓到，含規格要求的六個與 `forward-move`。以指名的失敗測試、當掉或用滿 120 秒 CPU 為準，逾時不算抓到 | `python3 scripts/mutants.py` |
| CI | `.github/workflows/` 已寫，當時從未執行。首次結果見「首次 CI 與 Linux」 | – |
| 基準 | E1–E5、E7 完成，跑完的組別零漏報。結果與圖表見 `docs/benchmarks.md`，原始資料在 `results/src-683adf2491aa/`（不進版本控制） | `python3 scripts/bench.py all`，約 8 分鐘 |

這個階段靠測試找到並修正的問題：

- 突變 `plan-without-lead` 起初存活。補上 `shrinking_runs_leave_room`：倍增使前面的 run 變短時，後面的 run 必須有退路。程式原本就正確，缺的是測試。
- 偏斜資料下，刪除一筆的時間是叢集長度的平方（6,000 筆時 28 µs）。`Table::lower_offsets` 改為一次走訪，降到 2 µs。

基準的主要發現：

- 原地擴張的額外峰值接近 0（加寬槽位時 2.5%），另建新表是 52–95%，單步時間約為原地的兩倍。
- 每次倍增分 2 步的最長停頓最短。再多只省記憶體，不縮短停頓，因為每一步都改寫整張表。
- 較差的情況：只插入時 Bloom filter 快 5–11 倍；事先知道最終數量時，固定大小的表更快、誤報率低 13–22 倍；偏斜 digest 很慢。
- 量測前修正了三個基準缺陷：官方版被逐筆計時又獨自負擔雜湊、E5 初始表格放不下資料、E1 把測試鍵算進過濾器記憶體。

## M8　2026-12-22　發行候選備妥，未發布

- `README.md`、`README.zh-TW.md`、`CHANGELOG.md`、`NOTICE.md`、rustdoc、`examples/`。原本的交接說明移到 `docs/HANDOFF.md`。
- `cargo package` 成功，63 個檔案、198 KiB。解包後以全部 feature 重跑測試與範例，通過。
- 授權為 MIT OR Apache-2.0（2026-12-22 決定），全文在 `LICENSE-MIT`、`LICENSE-APACHE`，著作權人寫作「The zeno-filter authors」。
- `Cargo.toml` 仍設 `publish = false`，等 repository 網址確定。

## 檢視與修正　2026-12-22

專案已納入本機 git，未設遠端。全面檢視後，`src/` 沒有找到正確性錯誤，演算法未改動。修正與補充：

| 項目 | 內容 | 重跑 |
|---|---|---|
| 基準漏查漏報 | `steps` 的漏報只寫在 growth 紀錄、彙整時沒看，`latency` 完全沒查。現在每種量測都查全部的鍵，漏報時以狀態 3 結束，`bench.py` 跟著失敗。原有 36 組設定補驗，零漏報 | `python3 scripts/bench.py smoke` |
| 突變誤判 | 300 秒逾時原本算抓到，機器忙時會掩蓋存活的突變。改以 CPU 時間限制無限迴圈，其他沒有結論的情況都算失敗 | `python3 scripts/mutants.py` |
| 誤報率公式 | README 原式漏掉步數的影響，最多低估約 1.8 倍。新式與 84 個期末實測點相差在 7% 內（槽寬 8–16） | `python3 scripts/bench.py fpr` |
| 窄槽位變慢 | 新增 `narrow` 基準。4 位元每次倍增叢集約加倍，2^21 槽時查無 1.8 µs；8 位元到 2^23 槽時間未變慢。取捨見 `docs/decisions.md` D12 | `python3 scripts/bench.py narrow`，約 1 分鐘 |
| 變寬上限 | 起始槽寬 31–32、29–30、27–28 位元分別只能倍增 0、2、6 次，寫入文件並由 `widening_from_wide_slots_ends_growth_early` 釘住 | `cargo test --lib geometry` |
| D3 的窮舉測試 | 文件稱有窮舉，實際只有抽樣。補上 `every_smaller_mark_fits` | `cargo test --lib codec` |
| MSRV 1.85 | 全部測試、doctest 通過，基準與範例可建置。未在此版本跑 clippy | `cargo +1.85 test --all-features` |

同日整理程式，行為不變：

- 整份複製的擴張與立即刪除移到 `src/filter/baseline.rs`，只在測試與 `internals` 下編譯。正式的刪除路徑不再有條件編譯分支，filter 也少一個欄位。`internals::set_eager_deletes` 改為 `internals::remove_eagerly`。
- offset 的飽和只在 `Table::put_offset` 一處處理。`check.rs` 刻意獨立，仍自行計算。
- 單元測試與整合測試共用 `tests/support/rng.rs`；`gen_schedule_rs.py` 沿用 `schedule.py` 的整數根，兩份輸出與原本逐位元相同。
- 刪除沒人用的 `Settled::consumed`、`RunsModel::{uncompressed_slots, heap_bytes}`、`PrefixModel::clear`。
- 核對：11 組設定在整理前後的槽位、標記與搬移量相同，插入、查詢、刪除的 CPU 時間沒有可見差異。長歷史以新種子重跑 1,000 組，通過。

## 不能擴張時刪除騰不出空間　2026-12-22　已修正

- **問題**：延遲刪除只在倍增前清理。到達 `max_q` 或關閉自動擴張後，刪掉的 void 永遠佔著槽，插入一直回 `CapacityLimit` 或 `Full`。w=4、`max_q`=12 的滿表刪掉 200 筆後，一筆也插不進去。答案沒有錯，沒有漏報。
- **修正**：插入無法擴張時先清理，仍在門檻以上才回錯。之後的刪除當場結清，直到下次擴張。理由、替代方案與量測見 `docs/decisions.md` D13。公開簽名不變。
- **先前為何沒抓到**：相關測試只倍增兩次，還沒有 void；`Lockstep` 把任何插入錯誤都當成正常拒絕。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 重現 bug 的測試 | `room_made_by_removing_voids_is_usable`、`churn_at_the_limit` 在舊引擎失敗，現在通過 | `cargo test --release --test config --test models` |
| 對照測試 | `removes_settle_at_once_when_full` 逐槽比對；窮舉操作字串與非法刪除測試加入清理操作 | `cargo test --release --lib filter` |
| 更嚴的 `Lockstep` | 只接受容量類的拒絕，被拒後的答案須與模型完全相同 | 同第一列 |
| 證明 | 新增 `clean_refines`、`remove_clean_refines`、`clean_query_le` 等，主定理的歷史現在包含不倍增的清理。只涵蓋模型 | `python3 scripts/audit.py` |
| 共同向量 | 增為 8 組、6095 個操作，原有 6 組未變 | `python3 scripts/lean_vectors.py`，再跑 `cargo test --features internals --test lean_vectors` |
| 突變 | 新增 3 個，20 個全部被抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 原本的產生器幾乎不會塞滿表格。改寫後，種子 1–100 的歷史有 22 組被拒，其中 16 組當時有 void。200 × 10,000 次操作通過；拿掉修正則失敗 | `ZENO_SOAK_CASES=200 cargo test --release --test soak -- --ignored` |
| Fuzz | `legal` 也改用較小的 `max_q`。兩個目標各 75 秒，80,844 與 155,798 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri | `tests/small.rs` 通過，但這段歷史太小，不會塞滿表格 | `cargo +nightly miri test --test small` |

`docs/benchmarks.md` 的數字是修正前的引擎量的，沒有重跑。從程式碼看，一般情況下插入路徑不變，刪除 void 時多一次布林判斷。

## 檢視後的小修正　2026-12-23

引擎行為不變，`./scripts/check.sh candidate` 通過。

- `bench.py` 的來源雜湊原本漏了 `tests/support/heap.rs` 和 `harness/upstream-hashes.txt`，兩者都會編進基準程式。補上後已與編譯器列出的輸入核對。同一份程式碼的來源 id 會和以前不同，舊的結果目錄不受影響。
- 基準程式建置失敗時，`bench.py` 會顯示編譯錯誤，不再只有結束代碼。
- `insert_hash` 與 `remove_known_hash` 的 rustdoc 列出所有可能的錯誤，`docs/01-api.md` 的 `Error` 補上 `Corrupted`（D7 新增，當時漏列）。

## 清理與 offset 加寬　2026-12-23

審視後依序修正兩個小錯、清理程式，再把每個單位的 offset 由 1 byte 改為 2 bytes。答案、誤報率與公開介面不變。

**修正**

- `internals::remembered_bits` 的說明寫反了：刪掉的 void 會立刻從計數中消失，不會等到清理。`lazy_equals_eager` 現在逐步比對這個計數。
- 有 Bloom 組當掉時，`bench.py` 的誤報率彙整會跟著當掉，後面的項目不會執行。原因是失敗紀錄的參數 `fpr` 被當成量測值。參數改名為 `target`，失敗組一律不進彙整，仍列在失敗清單。

**清理**

- 移除 `Table::close` 多餘的一次清位、`shift_up` 與 `shift_down` 沒人用的傳回值。同一週期內的標記槽數改由 `growth::plan` 接手。
- 刪除與 `tests/contract.rs` 內容相同的 `harness/adapter.rs.in`。`Lockstep::new` 不再重複接收 `Config` 已有的參數。
- `bench.py` 的來源 id 改由編譯器列出的輸入檔計算，不再手動維護清單。各項目的工作清單與改寫前逐項相同。
- `Error::ScratchLimit` 依決定保留。

**offset 加寬**　理由、代價與界線見 `docs/decisions.md` D14。4 位元、2^21 槽時查無由 1,781 降到 50 ns；偏斜 digest 65,536 筆時由 6.5 µs 降到 0.03 µs。每 64 槽多 1 byte。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。向量未變 | `./scripts/check.sh candidate` |
| 新測試 | `displacement_beyond_the_stored_offset` 讓位移超過 65,535。單元測試的上限降為 255，小表格也會飽和 | `cargo test --test properties` |
| 證明 | `offset_saturation_refines` 改為對任意上限成立。只涵蓋模型 | `python3 scripts/audit.py` |
| 突變 | 新增 `offset-wraps`，21 個全部被抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 300 × 10,000 次操作，種子 910001，通過 | `ZENO_SOAK_CASES=300 ZENO_SOAK_SEED=910001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 314,842 次、`hostile` 571,251 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| Linux | 只有 `cargo check --target x86_64-unknown-linux-gnu`，通過 | – |
| 基準 | `narrow`、`memory`、`fpr` 與 `skew` 重跑，零漏報。唯一的失敗組是已知會當掉的官方 C++ r=8 | `python3 scripts/bench.py narrow memory fpr`；`skew` 屬於 `timing` |

`docs/benchmarks.md` 其餘的計時仍是 1 byte offset 時量的，沒有重跑。直接對照時，8 與 16 位元槽看不出差別。

## 首次 CI 與 Linux　2026-12-23

專案推送到 <https://github.com/MnO2/zeno-filter>，`ci.yml` 首次執行。引擎沒有改動。以下是 `1d882d4` 的結果，見[執行紀錄](https://github.com/MnO2/zeno-filter/actions/runs/51440680018)；前一個 commit `6db63db` 的結果相同。

| 工作 | 平台 | 結果 |
|---|---|---|
| `./scripts/check.sh candidate`、growth 基準、範例、`cargo package` | Ubuntu 24.04，x86-64 | 通過 |
| 同上 | macOS 15，ARM64 | **寫下時仍在排隊，沒有結果** |
| MSRV 1.85 的 `--all-features --lib --tests` | Ubuntu 24.04 | 通過 |
| Miri，只跑 `tests/small.rs` | Ubuntu 24.04 | 通過 |
| 突變，21 個 | Ubuntu 24.04 | 全部被抓到 |
| `./scripts/reference.sh`，官方 C++ | Ubuntu 24.04 | 通過 |

- growth 基準在 CI 只確認能跑完，數字沒有採用。`docs/benchmarks.md` 仍全部來自 Apple Silicon。
- `Cargo.toml` 填上 `repository`。`publish = false` 保留，等決定發布再移除。

## 資料損壞時不再悄悄丟掉 digest　2026-12-23

**問題**　release 版的擴張與清理遇到解不開的 run，會把解不開的部分當成空的寫回去，`grow_one` 回 `Ok`，之後該 run 的 digest 查不到。刪除找到相符的項目就停，不管同一個 run 後面是否損壞，拿掉該項目後可能讓 run 又能解碼，受損的 digest 同樣查不到。正常操作走不到這裡，要記憶體損壞或引擎另有缺陷才會發生。

**修正**　倍增與清理在寫入任何資料之前先檢查，有問題就回 `Error::Corrupted`，幾何、標記與答案都不變。不能擴張後的刪除讀到解不開的 run 時也回 `Corrupted`；原本會照錯的標記修改並回 `Ok`，但沒有觀察到因此漏報。所有刪除都先確認整個 run 能解碼。插入不需要改，理由見 D15。合法歷史的行為與公開介面不變。取捨見 `docs/decisions.md` D15。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。定理與向量未變，模型不含損壞的資料 | `./scripts/check.sh candidate` |
| 新測試 | `growth_refuses_a_damaged_run`、`growth_refuses_a_run_at_a_gap`、`removes_at_once_ignore_no_damage`、`removes_refuse_a_damaged_run`。四項在修正前的引擎上都失敗 | `cargo test --lib` |
| 突變 | 新增 5 個，26 個全部被抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 60 × 10,000 次操作，種子 8880001，通過 | `ZENO_SOAK_CASES=60 ZENO_SOAK_SEED=8880001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 35 秒，`legal` 75,176 次、`hostile` 172,299 次（同時在跑突變測試），無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| 速度 | 插入看不出差別，刪除慢 2%～3%，一般擴張約慢 1%。四分之三的 void 待清理時，那一次倍增慢 8%（w=4）與 15%（w=9） | 一次性腳本交錯執行修改前後的 `growth` 基準，未收進專案 |

- `docs/benchmarks.md` 的數字沒有重跑。新的 5 個突變還沒在 Linux 上跑過。

## run 配對錯位時不再悄悄丟掉 digest　2026-12-24

**問題**　前一節只擋住解不開的 run。`occupied` 或 run-end 錯一個位元時，後面的 run 會配到別人的終點，多數仍能解碼，`grow_one` 照樣回 `Ok`，之後幾乎所有 digest 都查不到。要記憶體損壞或引擎另有缺陷才會發生。

**修正**　`growth::plan` 與 `void::clean_up` 改用 `Table::checked_runs` 走訪，配對不符就在寫入前回 `Error::Corrupted`。合法歷史的行為與公開介面不變。取捨見 `docs/decisions.md` D15。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。定理與向量未變 | `./scripts/check.sh candidate` |
| 新測試 | `growth_refuses_runs_that_do_not_pair_up` 逐一翻轉兩種位元，另試終點前移、後移與 run 移到終點之後，在修正前的引擎上失敗。`histories_go_on_after_failed_allocations` 讓配置失敗後不立刻重試，補上變寬到一半就繼續操作的情況，引擎原本就正確 | `cargo test --lib` |
| 測試修正 | `growth_refuses_a_run_at_a_gap` 的 run 會少一槽，改為先被新檢查攔下，突變 `skip-run-at-gap` 因此存活。現在移動已被推離原位的 run，槽數不變，也涵蓋清理 | 同上 |
| 突變 | 新增 6 個，32 個全部被抓到。`ignore-lost-slots` 起初存活，補上終點前移後抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 100 × 10,000 次操作，種子 61200001，通過 | `ZENO_SOAK_CASES=100 ZENO_SOAK_SEED=61200001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 116,441 次、`hostile` 213,133 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| 速度 | 一般擴張慢 0%～3%。四分之三的 void 待清理時，那一次倍增在 w=4 看不出差別，w=9 慢 3%～8%。機器同時有其他工作 | 一次性腳本交錯執行修改前後的 `growth` 基準，未收進專案 |

- `ci.yml` 新增一項，在 stable 上檢查 fuzz 目標的格式並以 clippy 編譯。本機通過，還沒在 GitHub 上跑過。
- `Error` 的 rustdoc 改正：被拒的插入可能讓先前已刪除的 digest 不再為真。`docs/benchmarks.md` 的數字沒有重跑。
- `tests/memory.rs` 偶爾失敗，修改前後都有（同一執行檔 400 次中 2～3 次，機器忙碌時）。已於下一節修正。

## 記憶體測試偶發失敗　2026-12-24　已修正

- **問題**　`tests/support/heap.rs` 計算整個程序的配置量。測試框架的執行緒若同時配置記憶體，就會被算進來。加上記錄後重跑 1,500 次，4 次失敗多出的位元組都與其他執行緒的配置量完全相同。引擎沒有問題。
- **修正**　每條執行緒各自計數。`other_threads_do_not_count` 釘住這一點，換回舊的計數方式會失敗。引擎與斷言的界線都沒有改動。
- **驗證**　機器忙碌時，修正前 3,000 次失敗 6 次，修正後 4,000 次全部通過。`./scripts/check.sh candidate` 與 MSRV 1.85 通過。基準程式共用這個計數器，5 組設定輸出的記憶體欄位與修正前相同。突變測試沒有重跑。

## 清理的時間改為與表格大小成正比　2026-12-24

**問題**　清理延遲的刪除時，每縮短一個標記區就把後面整段叢集往左搬一格，叢集越長搬越多次。4 位元槽的表格每大 4 倍，清理時間變成 5～9 倍，與文件說的「成正比」不符。答案一直是對的。

**修正**　第一趟只在原地改小端點計數，第二趟重算 `inside` 並一次壓緊，與擴張共用 `growth::spread`。不需要額外記憶體，不會中途失敗，公開介面、答案與每個槽的內容都不變。取捨與量測見 `docs/decisions.md` D16；D13 的比較表以新引擎重量。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。向量未變 | `./scripts/check.sh candidate` |
| 新測試 | `settling_matches_the_definition` 以列出全部 void 的獨立算法逐槽比對 1,876 次清理，其中 40 次有找不到 void 的非法刪除，並確認清理沒有搬動叢集。另有 `ends_are_lowered_in_place`、`spreading_closes_gaps` | `cargo test --lib` |
| 新舊對照 | 開發時以原型和舊版清理比對約 4,900 次隨機清理，逐槽相同。舊版沒有留在專案裡 | – |
| 證明 | 新增 `lower_ends_refines`、`lower_marks_fit`、`compact_refines`，`cleanup_exact` 放寬。只涵蓋模型，落差見 `lean/REFINEMENT.md` 第 11 點 | `python3 scripts/audit.py` |
| 突變 | 新增 9 個，41 個全部被抓到。`keep-spent-section`、`settle-by-shifting` 只有新測試抓得到 | `python3 scripts/mutants.py` |
| 長歷史 | 1,000 × 10,000 次操作，種子 70250001，通過 | `ZENO_SOAK_CASES=1000 ZENO_SOAK_SEED=70250001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 272,291 次、`hostile` 516,818 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| 速度 | 四分之三的 void 待清理時，w=4、2^20 槽由 238 降到 39 ms，2^22 槽由 2,207 降到 164 ms。一般擴張的指令數多 0%～0.4%。幾乎全空的表格，那一次倍增慢 2%～9% | 一次性腳本，未收進專案 |

- `docs/benchmarks.md` 的數字沒有重跑。
- 首次在 GitHub 上執行的 `fuzz` 工作（`a6479a9`）失敗在 clippy 那一步。GitHub 用 Rust 1.101，本機的 1.97 沒有問題，改用 1.100.1 就重現：新規則 `chunks_exact_to_as_chunks` 擋下兩個目標，而 `fuzz/Cargo.toml` 沒有宣告最低版本，所以規則會套用。已改用 `as_chunks`，在 1.97、1.100.1 與 nightly 1.99 都通過。看不到 GitHub 的完整紀錄，原因相同是推定。修正後的 `bb73fc5` 在 GitHub 上通過。

## 記憶體不足時不再先掃整張表　2026-12-24

**問題**　檢視整個專案後，沒有找到會影響答案的錯誤，但有三類小問題：記憶體不足時，每次被拒的插入都先讀完整張表才發現配置不到；幾處文件落後於現況；工具有幾個小缺口。

**修正**　`grow_one` 改為先保留必要的 block、變寬、清零，再清理延遲的刪除並規劃。公開介面、答案與每個槽的內容不變。取捨與量測見 `docs/decisions.md` D17。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。定理與向量未變，新的落差見 `lean/REFINEMENT.md` 第 12 點 | `./scripts/check.sh candidate` |
| 新測試 | `growth_allocates_before_it_reads`、`growth_makes_room_for_a_long_tail` | `cargo test --lib` |
| 突變 | 新增 3 個，44 個全部被抓到。`no-room-for-tail` 起初存活：規劃後補 block 的路沒有測試走到，補上第二項測試後抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 5,000 × 10,000 次操作，種子 88120001，通過 | `ZENO_SOAK_CASES=5000 ZENO_SOAK_SEED=88120001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 152,903 次、`hostile` 282,733 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| 速度 | 2^22 槽時，被拒的插入由 8.8 ms 降到低於 0.05 µs，變寬失敗時由 53 ms 降到 8 µs。成功的插入與擴張，指令數多 0.1%～0.5% | 一次性腳本，未收進專案 |

- `bench.py` 先檢查全部項目名稱，再開始建置與量測。
- 兩份 README 的範例納入 `cargo test`（`src/lib.rs` 的 `Readme`）。
- `nightly.yml`：fuzz 接續前一晚的語料，跑完以 `cargo fuzz cmin` 精簡；長歷史由 1,000 組增為 50,000 組，種子間隔同步加大，避免相鄰兩晚重疊。精簡指令在本機試過，快取要等 GitHub 執行才知道。
- 更新兩份 README 的突變數與 CI 平台、`ROADMAP.md` 的 M7，並在 `docs/benchmarks.md` 註明「Removing old entries」是 D16 之前量的。數字沒有重跑。

**CI**　前一個 commit `bb73fc5` 的 `ci` 全部通過（[執行紀錄](https://github.com/MnO2/zeno-filter/actions/runs/51644058803)），包括首次等到執行機的 macOS 15 工作，以及 Linux 上的 41 個突變。`nightly` 於同日在 `50b9bf0` 首次執行並通過（長歷史 1,000 × 10,000 次操作，兩個 fuzz 目標各 30 分鐘）。

## 擴張與清理共用的程式移到 table 層　2026-12-24

重構，行為不變：公開介面、答案、每個槽的內容與錯誤都和之前相同。

- `growth::spread` 改為 `Table::spread`，連同 `BitsOut` 移到 `src/table.rs`；搬移槽的 `move_up`、`move_down` 移到 `src/storage.rs`。`void.rs` 不再依賴 `growth.rs`。
- 由上往下走訪 run 原本有兩套：`RunsDown`，以及 `growth.rs` 的 `EndsDown` 加上 `gather` 的內層迴圈。現在只剩 `RunsDown`，`next` 只讀，`take_next` 讀過就把位元清掉。
- `Directory` 的 `read`、`write`、`shift_up`、`shift_down` 標上 `#[inline]`。它們原本能內嵌進呼叫者，只是碰巧分在同一個編譯單元；搬移後不再如此，連沒改過的插入路徑都多了 3% 指令。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。定理與向量未變，只改了一段註解 | `./scripts/check.sh candidate` |
| 突變 | 4 個改指向新位置，新增 `leave-old-bits`，45 個全部被抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 5,000 × 10,000 次操作，種子 93410001，通過 | `ZENO_SOAK_CASES=5000 ZENO_SOAK_SEED=93410001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 159,140 次、`hostile` 382,806 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| 速度 | 8 組設定（插入、刪除、擴張）的指令數少 1.0%～2.6%，CPU 時間看不出差別，使用槽數與抽查的答案相同 | 一次性腳本，未收進專案 |

**前一節的 CI**　`8b9dd36` 的 `ci` 全部通過，包括 macOS 15，以及 Linux 上的 44 個突變（[執行紀錄](https://github.com/MnO2/zeno-filter/actions/runs/51656180739)）。

## 統一 run 的表示、合併延遲刪除的狀態、拆開大檔　2026-12-24

重構，行為不變：公開介面、答案、每個槽的內容與錯誤都和之前相同。

- 原本有兩個型別描述同一件事：`Run`（終點含在內）與 `Place`（終點可能沒有），互轉寫了四次。現在只有 `Run`，終點不含在內，空的 run 表示「如果有，會從這裡開始」。`splice`、`Entries::new`、`longest_match` 直接收 `Run`，`decode_entry` 與 `Marks::decode` 的終點也改為不含在內，到處的 `end + 1 - start` 隨之消失。
- `deferred` 與 `settle_at_once` 合成 `enum Deletes { Deferred(u64), AtOnce }`。兩者不能同時成立，原本靠一個 `debug_assert!`，現在由型別保證。
- `src/filter/tests.rs` 由 1,202 行拆成三檔：配置失敗的測試在 `tests/memory.rs`，資料損壞的在 `tests/damage.rs`，其餘留在原處。搬移時一字未改，已逐項比對。
- `STATUS.md` 只留現況，各階段的紀錄原文移到這份檔案。
- 刪除沒有用到的 Lean 引理 `Wf.weaken`、`Matched.perm`、`digits_lt`。`scripts/audit.py` 要求的定理都不受影響。

| 項目 | 結果 | 重跑 |
|---|---|---|
| 總驗收 | 通過，含 Lean 稽核與共同向量。要求的定理與向量未變 | `./scripts/check.sh candidate` |
| 突變 | 5 個配合新寫法改了比對或替換的文字，錯誤本身不變。45 個全部被抓到 | `python3 scripts/mutants.py` |
| 長歷史 | 5,000 × 10,000 次操作，種子 95510001，通過 | `ZENO_SOAK_CASES=5000 ZENO_SOAK_SEED=95510001 cargo test --release --test soak -- --ignored` |
| Fuzz | 兩個目標各 60 秒，`legal` 147,097 次、`hostile` 377,502 次，無失敗。遠短於 M7 的 30 分鐘 | `cargo +nightly fuzz run legal`（另有 `hostile`） |
| Miri、MSRV 1.85 | 通過。Miri 只跑 `tests/small.rs` | `cargo +nightly miri test --test small`、`cargo +1.85 test --all-features --lib --tests` |
| 速度 | 8 組設定（插入、刪除、擴張）的指令數差 −0.3%～+0.6%，CPU 時間看不出差別，使用槽數與抽查的答案相同 | 一次性腳本，未收進專案 |

**前一節的 CI**　`84f4d9d` 在 Linux 上的六項全部通過，包括 45 個突變。macOS 15 的工作排隊 15 分鐘後被 GitHub 取消，訊息是「The job was not acquired by Runner of type hosted」，從未開始執行，整次因此標為失敗（[執行紀錄](https://github.com/MnO2/zeno-filter/actions/runs/51665324257)）。
