# 03　Lean 4 驗證計畫

Lean 4.36.0、Std。執行 python3 scripts/audit.py。現有 [Model](../lean/Zeno/Model.lean) 只證七個局部性質。尤其 token_swap 只是 list associativity 的拼接引理，沒有證明整個刪除演算法。目標是逐層證明**合法歷史不漏報**，另列 packed Rust 與模型間尚未驗證的假設。

## 三層語意

1. Exact：以 occurrence ID 區分重複插入，live 為有限的 (id,64-bit digest) 集合。合法刪除必有 matching occurrence；失敗操作不改 live。ID 只存在 proof/test。
2. Tokens：出生時儲存 q+w−1 個最高位形成一個前綴，保留 multiplicity。查詢看是否存在涵蓋 digest 的前綴。有效 token 多重集 T 與 live 需有一對一 matching，保證每個 digest 被指派的 token 覆蓋。**不要求該 token 必須仍由原來那個元素擁有**。
3. Physical：unary code、RSQF slots、directory、void runs。無 lazy 時 decode 等於 T 的語意。lazy 期間以 simulation relation 表示仍受保護的 live multiset 及未清理的殘片。不能只證 present 的集合包含關係，因為未來刪除仍需 multiplicity。

刪除交換論證。已知 x 在 live，assigned prefix a 涵蓋 x。最長匹配 b 也涵蓋 x，因此 a 是 b 的前綴。若 b 原本屬於另一個 y，則 y 也由 a 覆蓋。把 y 指派給 a，消耗 b 和 x 即可。如果 a、b 是相同字串仍須區分兩份 occurrence。void 中 shortest sequence 對應最長 prefix。不得把 may_contain 當成合法性前提。

## 定理順序與對應

| 層級 | 模組與必證項目 | Rust 對照 |
|---|---|---|
| P0 已有 | slot_lt、strict_slot、identity_slot、no_left、sacrifice、void_cover、token_swap。只對 Nat 與 List Bool。 | 位址、拼接 |
| P1 Geometry | inverse_on_image：B>0、B≤N、i<B ⇒ ceil(slot(B,N,i)·B/N)=i。gap_rejected、epoch_monotone、period_child_ge_old、directory_decompose_inverse、product_fits_u128。用表格不等式 N^r≤2^(qr+e)<(N+1)^r 校驗。 | geometry、storage |
| P2 Tokens | matches_prefix、prefix_chain、insert_extends_matching、delete_longest_preserves_matching、well_formed_trace_no_fn。加上合法重複刪除及無效輸入不在保證內的反例。 | 參考模型 |
| P3 Codec | decode_encode、marker_disjoint、counter_roundtrip、decode_consumes_positive、packed_set_get、other_bits_unchanged、widen_preserves_known_bits。 | codec |
| P4 RSQF | rank_select_inverse、run_bounds、offset_saturation_refines、append_decode、erase_decode、shift_preserves_others。完整 Wf 驗證 hole、順序、tail、rank 對應。 | block、runs |
| P5 Void | dyadic_laminar、singleton_escape、markers_roundtrip、innermost_is_longest、eager_delete_refines、lazy_preserves_cover、cleanup_refines。對邊界與同層重複分開歸納。 | void |
| P6 Growth | stretch_preserves、sacrifice_refines、void_double_cover、backward_cursor_decreases、unread_prefix_protected、migrate_once、widen_refines、error_preserves_live。 | growth |
| P7 EndToEnd | run_trace_refines、query_no_false_negatives、no_delete_grow_query_iff、len_matches_live。 | lib |

主要 statement 示意：

```text
ValidTrace ops → Run init ops final → Live h ops → MayContain final h
Wf s → NoDeferred s → Grow s s' → ∀ h, MayContain s h ↔ MayContain s' h
Sim s L → LegalDelete h L → Remove s h s' → Sim s' (eraseOne L h)
Sim s L → FailedEdit s s' → Sim s' L
```

growth 用處理過 suffix、未讀 prefix、過渡 scratch 和待處理 marker stack 的 disjoint ownership 作 loop invariant。證明所有 token 的前綴聯集與計數等價，再證物理排列。P6 若只證 out-of-place，明確標示。FPR 的統計、實體 allocator 高水位、效能和 Rust 編譯器不包含在該定理內。

## 持續稽核

新增模組匯入 lean/Zeno.lean，每階段把主要 theorem 寫入 lean/Audit.lean，擴充 scripts/audit.py 的 required。只許 propext、Classical.choice、Quot.sound，禁 sorry/admit、自訂 axiom、native_decide。稽核前提能滿足，禁止把待證結論包進 Wf。M3 起以共同 I/D/Q/G 文字向量對 Lean executable 與 Rust 逐步 diff，附 lean/REFINEMENT.md 對照 theorem、前提、Rust 函式、測試及未證部分。模型證明與 Rust 測試需分別陳述，不能宣稱 Rust 已機器驗證。
