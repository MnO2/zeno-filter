from pathlib import Path
import re, subprocess
root = Path(__file__).resolve().parents[1] / "lean"
for path in [root/"Zeno.lean", root/"Main.lean", *(root/"Zeno").rglob("*.lean")]:
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()):
        raise SystemExit(f"review proof escape in {path}")
subprocess.run(["lake","build"],cwd=root,check=True)
audit = subprocess.check_output(["lake","env","lean","Audit.lean"],cwd=root,text=True)
print(audit,end="")
want = set(re.findall(r"^#print axioms (\S+)$",(root/"Audit.lean").read_text(),re.M))
required = {"Zeno."+n for n in """
slot_lt strict_slot identity_slot no_left sacrifice void_cover token_swap
inverse_on_image gap_rejected epoch_monotone period_child_ge_old product_fits_u128
slots_in_period schedule_rows_valid schedule_rows_length schedule_sound
directory_decompose_inverse directory_inside_lt directory_levels_adjacent
matches_prefix prefix_chain insert_extends_matching delete_longest_preserves_matching
longest_spec trace_matched well_formed_trace_no_fn
delete_shortest_counterexample illegal_delete_counterexample duplicate_example
val_toBits toBits_val prefix_iff_val decode_encode encode_decode marker_disjoint code_order
covers_iff sacrifice_code counter_roundtrip digit_count_fits decode_consumes_positive
varint_roundtrip markers_roundtrip lower_ends_refines lower_marks_fit run_roundtrip packed_set_get other_bits_unchanged
widen_refines widen_preserves_known_bits
rank_select_inverse select_rank rank_reach run_at run_bounds append_decode
offset_saturation_refines offset_zero shift_preserves_others shift_ends shift_offsets
insert_slot erase_decode
need_compose demand_le_path need_insert need_erase_below need_erase_longest eager_delete_refines
dyadic_laminar singleton_escape void_double_cover innermost_is_longest defer_live defer_consume
singles_consume scan_refines ends_after recount_refines settled_path cleanup_exact settled_need
gather_refines unread_prefix_protected backward_cursor_decreases spread_refines plan_fits
compact_refines migrate_once error_preserves_live image_wf physical_run stretch_preserves sacrifice_refines
sim_empty insert_refines remove_refines no_pending double_refines clean_refines
remove_clean_refines clean_query_le live_query no_delete_grow_query_iff
double_query_le step_refines run_trace_refines query_no_false_negatives len_matches_live
legal_step_succeeds trace_example memo_run
""".split()}
seen=set()
for line in audit.splitlines():
    hit=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not hit or (hit[2] and set(hit[2].split(", ")) - {"propext","Quot.sound","Classical.choice"}):
        raise SystemExit(f"unexpected audit output {line}")
    seen.add(hit[1])
if seen != want or not required <= seen:
    raise SystemExit("missing audited declarations")
