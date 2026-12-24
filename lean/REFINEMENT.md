# Lean 模型與 Rust 的對應

Lean 4.36.0，只用 Std。重跑：

```bash
python3 scripts/audit.py
```

```bash
python3 scripts/lean_vectors.py
```

```bash
cargo test --features internals --test lean_vectors
```

第一個指令建置全部證明並稽核公理，只允許 `propext`、`Classical.choice`、`Quot.sound`，拒絕 `sorry`、`admit`、`native_decide` 和自訂公理。

## 這些證明說了什麼，沒說什麼

- **已證**：下列 Lean 模型的定理。模型的步驟與 Rust 同順序、同編碼。
- **以測試連接**：Rust 是否真的執行模型的步驟。同一份操作檔讓模型和 Rust 各跑一次，逐一比對查詢答案、刪除結果，以及每個佔用槽的位置與內容。這是有限的測試，不是證明。
- **沒有**：Rust 原始碼的機器驗證、編譯器、配置器、FPR 統計、效能。不可寫成「Rust 已被形式化驗證」。

主定理 `query_no_false_negatives`：從空 filter 出發的任何合法歷史（插入、刪除當時仍有效的 digest、中間步、不倍增的清理、倍增與變寬）之後，每個仍有效的 digest 查詢都為真。前提只有 `q+f ≤ n`、`f ≥ 1`，以及倍增後仍有足夠 digest 位元（Rust 在不足時回 `HashBitsExhausted`）。`trace_example` 給出滿足前提且用到 void 的具體歷史。

## 對照表

| 層 | 定理 | 內容 | Rust | 連接測試 |
|---|---|---|---|---|
| P1 | `inverse_on_image` `gap_rejected` `epoch_monotone` `period_child_ge_old` `product_fits_u128` `schedule_sound` `directory_*` | 槽映射可逆、位移只向右、630 列表格正確、目錄位址分解 | `geometry.rs` `schedule.rs` `storage.rs` | `geometry::tests`、`directory_addresses_are_dense` |
| P2 | `delete_longest_preserves_matching` `well_formed_trace_no_fn` 與兩個反例 | 前綴 token 與刪最長者的交換論證 | 規格層 | `tests/models.rs` |
| P3 | `decode_encode` `encode_decode` `marker_disjoint` `code_order` `covers_iff` | 槽碼與剩餘位元一一對應、與標記不重疊、升序即長者在前、比對即前綴判斷 | `make_code` `payload_bits` `covers` | `every_code_round_trips` 等 |
| P3 | `sacrifice_code` `widen_preserves_known_bits` | 倍增只把首位移入 quotient；變寬不杜撰位元 | `sacrifice` | `sacrifice_keeps_the_prefix_and_child_order` |
| P3 | `counter_roundtrip` `digit_count_fits` `decode_consumes_positive` `markers_roundtrip` `run_roundtrip` | 計數、標記區與整個 run 可還原，解碼必前進 | `encode_entry` `decode_entry` `Marks::{encode,decode}` | `counted_entries`、`marks_round_trip_and_never_grow_when_lowered` |
| P3 | `packed_set_get` `other_bits_unchanged` `widen_refines` | 寫一槽不動其他位元；重新排列後內容相同 | `Directory::{get,set}` `widen_block` | `packed_access_touches_one_slot`、`widening_keeps_contents_with_mixed_layouts` |
| P4 | `rank_select_inverse` `run_bounds` `append_decode` | 兩個點陣加 offset 足以找回 run 的首尾與內容 | `Table::find` | `random_splices_match_the_naive_layout` |
| P4 | `offset_saturation_refines` | offset 存到上限為止，上限值代表重算，任何較早的精確 offset 都能算回真值。對任意上限成立，Rust 用 65535，單元測試用 255 | `true_offset` | `saturated_offsets`、`displacement_beyond_the_stored_offset` |
| P4 | `insert_slot` `erase_decode` `shift_preserves_others` `shift_ends` `shift_offsets` | 插入或移除一槽只移動到第一個空槽為止，offset 恰好各加一 | `Table::{open,close}` | `random_splices…`、`boundary_shapes` |
| P5 | `dyadic_laminar` `singleton_escape` `innermost_is_longest` `void_double_cover` | 標記計數即 void 區間；端點比穿過者短；倍增可就地完成 | `Marks::split` | `split_matches_the_interval_definition` |
| P5 | `defer_live` `defer_consume` `singles_consume` | 延遲刪除的狀態轉換 | `Marks::{is_live,consume}` | `short_operation_strings_exhaustively` |
| P5 | `scan_refines` `ends_after` `recount_refines` `cleanup_exact` | 兩趟清理恰好得到存活 void 的精確標記，合法歷史無未配對刪除。第一趟之後的 `inside` 偏高多少都不影響結果 | `void::{match_deletes,recount_inside}` | `settling_matches_the_definition`、`lazy_equals_eager`、`small_void_forests_exhaustively` |
| P5 | `lower_ends_refines` `lower_marks_fit` | 端點可以原地改小：長度、`singles`、`drops` 不變，`inside` 只會偏高，可連續改多次。標記變少時編碼不會變長 | `codec::lower_ends` `Marks::encode` | `ends_are_lowered_in_place`、`every_smaller_mark_fits` |
| P5 | `eager_delete_refines` `settled_need` | 立即刪除與批次清理都不讓其他 digest 失去覆蓋 | `void::remove_shortest` | 同上 |
| P6 | `plan_fits` `gather_refines` `unread_prefix_protected` `backward_cursor_decreases` `spread_refines` `migrate_once` | 在規劃的頂端之內，原地搬移不覆寫未讀資料，每個 run 恰好到位一次 | `growth::{plan,gather}` `Table::spread` | `in_place_equals_out_of_place` |
| P6 | `compact_refines` | 每個 run 都不變長時，一趟往左壓緊不會覆寫還沒讀的 run，空的 run 消失，其餘恰好到位 | `Table::spread`（由 `void::recount_inside` 呼叫） | `spreading_closes_gaps` |
| P6 | `stretch_preserves` `sacrifice_refines` | 改寫後的 run 列表就是新狀態的實體映像 | `commit` | 同上與共同向量 |
| P6 | `error_preserves_live` | 變寬中途停在任何一塊，所有槽的內容不變 | `growth::prepare` | `every_allocation_can_fail`、`growth_allocates_before_it_reads` |
| P6 | `image_wf` `physical_run` | 經 offset、rank/select 與解碼查到的 run，正是狀態中的 run | 整體布局 | 共同向量逐槽比對 |
| P7 | `run_trace_refines` `query_no_false_negatives` `len_matches_live` `legal_step_succeeds` | 端到端 | `filter.rs` | `tests/contract.rs`、`tests/models.rs` |
| P7 | `clean_refines` `clean_query_le` | 不倍增也能清理：每個有效 digest 仍有 token，此後沒有待清理的刪除，誤報只減不增 | `ZenoFilter::{make_room,stop_deferring}` | `churn_at_the_limit`、共同向量 `full-r1` `full-r2` |
| P7 | `remove_clean_refines` | 沒有其他待清理刪除時，刪除後立刻清理仍正確，且不留待清理者 | `void::remove_shortest` | `removes_settle_at_once_when_full`、同上兩組向量 |
| P7 | `no_delete_grow_query_iff` `double_query_le` | 無延遲刪除時擴張不改變任何答案；有則誤報只減不增 | `grow_one` | `growth_never_changes_answers` |

規格 03 的 `lazy_preserves_cover` 由 `remove_refines` 與 `live_query` 共同給出，`cleanup_refines` 由 `cleanup_exact` 與 `settled_need` 給出，`erase_decode`、`append_decode` 等其餘名稱照用。

不變量採計數形式：`need V g k v` 是 `v` 底下必須由更短 token 覆蓋的 digest 數，根節點為 0 即「每個 digest 有自己的 token」。它取代 P2 的顯式配對，使刪除、延遲與清理都化為線性算術。

## 模型與程式的已知落差

以下只有 Rust 測試，沒有證明：

1. 模型逐 quotient 處理；Rust 跳過沒有 run 的 quotient，並把右端相同的區間合併成一格堆疊。
2. 模型一次讀完整個 run 再寫。Rust 對長 run 分段複製，來源與目的重疊時用旋轉在原地重排（`partition`）。
3. 模型的 `insert_slot` 一次處理一槽；Rust 的 `splice` 重複執行。沒有把「連續多槽改寫」與「重新編碼後的 run」合成單一定理。
4. 模型把 occupied、run-end、offset 當成函式。Rust 在擴張時逐字組取出與寫回這些點陣。
5. 槽以自然數位元運算定義；Rust 以 little-endian 位元組與 u64 讀寫。
6. 模型的計數與變長整數沒有上限；Rust 以 `MAX_COUNT` 檢查。
7. 各層定理以相同的定義銜接，但沒有「Rust 記憶體的每一步都對應模型一步」的單一定理。
8. 非法刪除（`surplus`）與負載判斷不在模型內，包括何時擴張、何時改為清理。模型只證明清理在任何時候都安全。
9. 模型的「當場結清」是刪除後掃過全部 quotient 的 `clean`；Rust 的 `remove_shortest` 只找出最短的 void 並改它覆蓋的 run。兩者結果相同只有逐槽測試。
10. 模型的狀態一律可解碼，occupied 與 run-end 必定成對，沒有損壞的資料。`Error::Corrupted` 的各條路徑（`docs/decisions.md` D15）只有測試；合法狀態必定通過 `Table::checked_runs`，也只有測試。
11. 清理的三段各自有證明：標記的配對與重算、端點原地改小、run 往左壓緊。沒有一條定理把它們合成「記憶體中的清理得到 `clean` 的實體映像」，靠 `settling_matches_the_definition` 與共同向量連接。模型的第一趟先收集全部配對再一次扣除端點，Rust 邊走邊扣。
12. 模型不含 block 的配置順序。Rust 先附加空的 block、變寬，再清理與規劃，失敗時丟掉附加的 block（`docs/decisions.md` D17）。清理不會用到它們，依據是 `compact_refines` 的往左壓緊，但「丟掉後內容不變」只有測試與 `debug_assert`。
