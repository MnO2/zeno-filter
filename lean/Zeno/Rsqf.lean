import Zeno.Codec
/-! P4: runs in physical slots, located by rank and select.

A table is a list of runs, each with its canonical slot and its slots' contents,
in ascending canonical order. Everything physical is derived from that list, and
the theorems show that the bitmaps and offsets are enough to find it again. -/
namespace Zeno

/-! ### Rank and select over a bitmap -/

def positions (P : Nat → Bool) (n : Nat) : List Nat := (List.range n).filter P
def rank (P : Nat → Bool) (n : Nat) : Nat := (positions P n).length
/-- Position of the `k`-th set bit below `n`, from zero. -/
def select (P : Nat → Bool) (n k : Nat) : Option Nat := (positions P n)[k]?

theorem positions_succ (P : Nat → Bool) (n : Nat) :
    positions P (n + 1) = positions P n ++ if P n then [n] else [] := by
  simp only [positions, List.range_succ, List.filter_append]
  congr 1
  cases h : P n <;> simp [h]

theorem positions_prefix (P : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    positions P m <+: positions P n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact List.prefix_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h' | h'
    · rw [show m = n + 1 by omega]; exact List.prefix_refl _
    · exact (ih h').trans (by rw [positions_succ]; exact List.prefix_append _ _)

theorem rank_select_inverse (P : Nat → Bool) {n s : Nat} (hs : P s = true) (hn : s < n) :
    select P n (rank P s) = some s := by
  have p : positions P (s + 1) <+: positions P n := positions_prefix P hn
  rw [positions_succ, hs] at p
  simp only [ite_true] at p
  obtain ⟨t, ht⟩ := p
  unfold select rank
  rw [← ht, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem select_rank {P : Nat → Bool} {n k s : Nat} (h : select P n k = some s) :
    P s = true ∧ s < n ∧ rank P s = k := by
  have hm : s ∈ positions P n := List.mem_of_getElem? h
  have hp : P s = true ∧ s < n := by
    simp only [positions, List.mem_filter, List.mem_range] at hm; exact ⟨hm.2, hm.1⟩
  refine ⟨hp.1, hp.2, ?_⟩
  have h2 := rank_select_inverse P hp.1 hp.2
  have nd : (positions P n).Nodup := (List.nodup_range).filter _
  unfold select at h h2
  obtain ⟨b, hb⟩ := List.getElem?_eq_some_iff.mp h2
  exact (List.Nodup.getElem?_inj b nd).mp (h2.trans h.symm)

theorem rank_mono (P : Nat → Bool) {m n : Nat} (h : m ≤ n) : rank P m ≤ rank P n :=
  (positions_prefix P h).length_le

theorem rank_succ (P : Nat → Bool) (n : Nat) :
    rank P (n + 1) = rank P n + if P n then 1 else 0 := by
  unfold rank; rw [positions_succ]; split <;> simp

/-- No set bits in a range, no change in rank. -/
theorem rank_const {P : Nat → Bool} {m n : Nat} (h : m ≤ n)
    (no : ∀ i, m ≤ i → i < n → P i = false) : rank P n = rank P m := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h' | h'
    · rw [show m = n + 1 by omega]
    · rw [rank_succ, no n h' (by omega), ih h' (fun i h1 h2 => no i h1 (by omega))]; simp

theorem rank_none {P : Nat → Bool} {n : Nat} (no : ∀ i, i < n → P i = false) :
    rank P n = 0 := by
  rw [rank_const (Nat.zero_le n) (fun i _ h => no i h)]; rfl

/-! ### Physical layout -/

/-- Canonical slot and contents. -/
abbrev RunAt := Nat × List Nat

/-- Canonical slots ascend and no run is empty. -/
def Wf : Nat → List RunAt → Prop
  | _, [] => True
  | lo, (s, c) :: rs => lo ≤ s ∧ c ≠ [] ∧ Wf (s + 1) rs

/-- Is `s` an occupied canonical slot? -/
def occ (rs : List RunAt) (s : Nat) : Bool := rs.any fun r => r.1 == s

/-- Does a run end at physical slot `p`? `next` is the first slot not yet taken. -/
def fin : Nat → List RunAt → Nat → Bool
  | _, [], _ => false
  | next, (s, c) :: rs, p => p + 1 == max s next + c.length || fin (max s next + c.length) rs p

/-- Contents of physical slot `p`, `none` if it is free. -/
def cell : Nat → List RunAt → Nat → Option Nat
  | _, [], _ => none
  | next, (s, c) :: rs, p =>
    let start := max s next
    if start ≤ p ∧ p < start + c.length then c[p - start]?
    else cell (start + c.length) rs p

/-- First slot after all runs with canonical slot below `b`. -/
def reach : Nat → List RunAt → Nat → Nat
  | next, [], _ => next
  | next, (s, c) :: rs, b => if s < b then reach (max s next + c.length) rs b else next

theorem Wf.weaken {lo lo' : Nat} {rs : List RunAt} (h : lo' ≤ lo) (w : Wf lo rs) : Wf lo' rs := by
  match rs with
  | [] => trivial
  | (s, c) :: rs => exact ⟨Nat.le_trans h w.1, w.2⟩

theorem occ_low {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {s : Nat} (h : s < lo) :
    occ rs s = false := by
  induction rs generalizing lo with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨s', c⟩ := r
    have := w.1
    simp only [occ, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨show s' ≠ s by omega, ih w.2.2 (by omega)⟩

theorem fin_low {next lo : Nat} {rs : List RunAt} (w : Wf lo rs) {p : Nat} (h : p < next) :
    fin next rs p = false := by
  induction rs generalizing next lo with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    have := List.length_pos_iff.mpr w.2.1
    simp only [fin, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨by omega, ih w.2.2 (by omega)⟩

theorem reach_ge (next : Nat) (rs : List RunAt) (b : Nat) : next ≤ reach next rs b := by
  induction rs generalizing next with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [reach]; split
    · exact Nat.le_trans (by omega) (ih _)
    · exact Nat.le_refl _

/-- Runs with canonical slot below `b` are exactly those ending before `reach`:
the number of set bits agrees in both bitmaps. This holds for any point between
`reach` and the end of the next run, in particular for the slot
`max b (reach b)` that a stored offset denotes. -/
theorem rank_reach {next lo : Nat} {rs : List RunAt} (w : Wf lo rs) (b : Nat) :
    rank (fin next rs) (max b (reach next rs b)) = rank (occ rs) b := by
  induction rs generalizing next lo with
  | nil =>
    rw [rank_none (P := fin next []) (fun _ _ => rfl), rank_none (P := occ []) (fun _ _ => rfl)]
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    obtain ⟨h1, h2, h3⟩ := w
    have cl := List.length_pos_iff.mpr h2
    simp only [reach]
    split
    · rename_i hs
      have ih := ih (next := max s next + c.length) h3
      generalize hN : max s next + c.length = N at *
      have ge := reach_ge N rs b
      -- One more end at `N - 1` and one more occupied slot at `s`.
      have addOne : ∀ {P Q : Nat → Bool} {x n : Nat}, x < n → P x = true → Q x = false →
          (∀ i, i ≠ x → P i = Q i) → rank P n = rank Q n + 1 := by
        intro P Q x n hx hP hQ hne
        have low : rank P x = rank Q x := by
          have : ∀ m, m ≤ x → rank P m = rank Q m := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm; rw [rank_succ, rank_succ, ihm (by omega), hne m (by omega)]
          exact this x (Nat.le_refl _)
        have hi : ∀ m, x < m → rank P m = rank Q m + 1 := by
          intro m
          induction m with
          | zero => omega
          | succ m ihm =>
            intro hm
            rw [rank_succ, rank_succ]
            by_cases e : m = x
            · subst e; rw [low, hP, hQ]; simp
            · rw [ihm (by omega), hne m e]; omega
        exact hi n hx
      rw [addOne (P := fin next ((s, c) :: rs)) (Q := fin N rs) (x := N - 1) (by omega)
        (by simp [fin, hN]; omega) (fin_low h3 (by omega))
        (by
          intro i hi
          simp only [fin, hN]
          have : (i + 1 == N) = false := by simp; omega
          rw [this]; rfl)]
      rw [addOne (P := occ ((s, c) :: rs)) (Q := occ rs) (x := s) hs (by simp [occ])
        (occ_low h3 (by omega))
        (by
          intro i hi
          have : (s == i) = false := by simp; omega
          simp [occ, this])]
      rw [ih]
    · rename_i hs
      have wf : Wf s ((s, c) :: rs) := ⟨Nat.le_refl _, h2, h3⟩
      rw [rank_none (P := occ _) (fun i hi => occ_low wf (by omega)), rank_none]
      · intro i hi
        simp only [fin, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by omega, fin_low h3 (by omega)⟩

/-- Where a run begins: after everything canonically before it. -/
theorem run_at {next lo : Nat} {rs : List RunAt} (w : Wf lo rs) {s : Nat} {c : List Nat}
    (h : (s, c) ∈ rs) :
    let start := max s (reach next rs s)
    fin next rs (start + c.length - 1) = true ∧
      (∀ p, start ≤ p → p < start + c.length - 1 → fin next rs p = false) ∧
      ∀ k, k < c.length → cell next rs (start + k) = c[k]? := by
  induction rs generalizing next lo with
  | nil => simp at h
  | cons r rs ih =>
    obtain ⟨s', c'⟩ := r
    obtain ⟨h1, h2, h3⟩ := w
    have cl := List.length_pos_iff.mpr h2
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [reach, Nat.lt_irrefl, ite_false]
      refine ⟨by simp [fin]; omega, ?_, ?_⟩
      · intro p hp1 hp2
        simp only [fin, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by omega, fin_low h3 (by omega)⟩
      · intro k hk
        simp only [cell]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · have lt : s' < s := by
        have : ∀ {lo : Nat} {rs : List RunAt}, Wf lo rs → (s, c) ∈ rs → lo ≤ s := by
          intro lo rs
          induction rs generalizing lo with
          | nil => intro _ h; simp at h
          | cons r rs ih =>
            intro w h
            rcases List.mem_cons.mp h with rfl | h
            · exact w.1
            · have := ih w.2.2 h; have := w.1; omega
        have := this h3 h; omega
      have ih := ih (next := max s' next + c'.length) h3 h
      have ge := reach_ge (max s' next + c'.length) rs s
      simp only [reach, lt, ite_true]
      refine ⟨by simp only [fin, ih.1, Bool.or_true], ?_, ?_⟩
      · intro p hp1 hp2
        simp only [fin, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by omega, ih.2.1 p hp1 hp2⟩
      · intro k hk
        simp only [cell]
        rw [ite_eq_right (by omega)]
        exact ih.2.2 k hk

/-- `Table::find`. `base` is what a unit's offset denotes; `b` is the unit's first
canonical slot. Counting occupied slots from there and skipping that many run
ends gives the bounds of the run of `s`. -/
def findRun (occupied fin : Nat → Bool) (n b base s : Nat) : Option (Nat × Nat) :=
  let earlier := rank occupied s - rank occupied b
  let first := rank fin base
  let start := if earlier = 0 then some base
    else (select fin n (first + earlier - 1)).map (· + 1)
  match start, select fin n (first + earlier) with
  | some start, some stop => some (max start s, stop)
  | _, _ => none

theorem reach_mono (next : Nat) {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {a b : Nat}
    (h : a ≤ b) : reach next rs a ≤ reach next rs b := by
  induction rs generalizing next lo with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [reach]
    split
    · rw [ite_eq_left (by omega)]; exact ih _ w.2.2
    · split
      · exact Nat.le_trans (by omega) (reach_ge _ _ _)
      · exact Nat.le_refl _

/-- Without a run below `b` nothing is claimed. -/
theorem reach_none {next b : Nat} {rs : List RunAt} (h : rank (occ rs) b = 0) :
    reach next rs b = next := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [reach]
    split
    · rename_i hr
      exfalso
      have e : rank (occ (r :: rs)) (r.1 + 1) = rank (occ (r :: rs)) r.1 + 1 := by
        rw [rank_succ]; simp [occ]
      have := rank_mono (occ (r :: rs)) (show r.1 + 1 ≤ b from hr)
      omega
    · rfl

theorem fin_before_reach {next lo : Nat} {rs : List RunAt} (w : Wf lo rs) {b : Nat}
    (h : 0 < rank (occ rs) b) :
    0 < reach next rs b ∧ fin next rs (reach next rs b - 1) = true := by
  induction rs generalizing next lo with
  | nil => rw [rank_none (P := occ []) (fun _ _ => rfl)] at h; omega
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    obtain ⟨h1, h2, h3⟩ := w
    have cl := List.length_pos_iff.mpr h2
    simp only [reach]
    split
    · by_cases h0 : 0 < rank (occ rs) b
      · have := ih (next := max s next + c.length) h3 h0
        exact ⟨this.1, by simp only [fin, this.2, Bool.or_true]⟩
      · rw [reach_none (by omega)]
        exact ⟨by omega, by simp [fin]; omega⟩
    · rename_i hs
      have wf : Wf s ((s, c) :: rs) := ⟨Nat.le_refl _, h2, h3⟩
      rw [rank_none (fun i hi => occ_low wf (by omega))] at h
      omega

theorem fin_after_reach {next lo : Nat} {rs : List RunAt} (w : Wf lo rs) {b i : Nat}
    (hi1 : reach next rs b ≤ i) (hi2 : i < max b (reach next rs b)) :
    fin next rs i = false := by
  induction rs generalizing next lo with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    obtain ⟨h1, h2, h3⟩ := w
    have cl := List.length_pos_iff.mpr h2
    simp only [reach] at hi1 hi2
    split at hi1
    · rename_i hs
      simp only [hs, ite_true] at hi2
      have ge := reach_ge (max s next + c.length) rs b
      simp only [fin, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by omega, ih (next := max s next + c.length) h3 hi1 hi2⟩
    · rename_i hs
      simp only [hs, ite_false] at hi2
      simp only [fin, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by omega, fin_low h3 (by omega)⟩

/-- With a run below `b`, the slot before `reach` holds the last end below it. -/
theorem fin_reach {next lo : Nat} {rs : List RunAt} (w : Wf lo rs) {b : Nat}
    (h : 0 < rank (occ rs) b) :
    0 < reach next rs b ∧ fin next rs (reach next rs b - 1) = true ∧
      rank (fin next rs) (reach next rs b - 1) + 1 = rank (occ rs) b := by
  have pos := fin_before_reach (next := next) w h
  refine ⟨pos.1, pos.2, ?_⟩
  have r := rank_reach (next := next) w b
  rw [rank_const (Nat.le_max_right _ _) (fun i h1 h2 => fin_after_reach w h1 h2)] at r
  have s := rank_succ (fin next rs) (reach next rs b - 1)
  rw [pos.2, Nat.sub_add_cancel pos.1, r] at s
  simpa using s.symm

/-- Equally many runs below two bounds means the same runs. -/
theorem reach_same {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {a b : Nat} (h : a ≤ b)
    (e : rank (occ rs) b = rank (occ rs) a) : reach 0 rs b = reach 0 rs a := by
  by_cases z : 0 < rank (occ rs) a
  · have f1 := fin_reach (next := 0) w z
    have f2 := fin_reach (next := 0) w (show 0 < rank (occ rs) b by omega)
    have m := reach_mono 0 w h
    rcases Nat.lt_or_ge (reach 0 rs a) (reach 0 rs b) with lt | ge
    · have r1 := rank_succ (fin 0 rs) (reach 0 rs a - 1)
      rw [f1.2.1, Nat.sub_add_cancel f1.1] at r1
      have r2 := rank_mono (fin 0 rs) (show reach 0 rs a ≤ reach 0 rs b - 1 by omega)
      simp at r1
      omega
    · omega
  · rw [reach_none (by omega), reach_none (by omega)]

/-- The lookup returns first and last slot of the run. -/
theorem run_bounds {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {s : Nat} {c : List Nat}
    (h : (s, c) ∈ rs) {b n : Nat} (hb : b ≤ s)
    (hn : max s (reach 0 rs s) + c.length ≤ n) :
    findRun (occ rs) (fin 0 rs) n b (max b (reach 0 rs b)) s =
      some (max s (reach 0 rs s), max s (reach 0 rs s) + c.length - 1) := by
  have at' := run_at (next := 0) w h
  simp only at at'
  have cl : 0 < c.length := by
    have : ∀ {lo : Nat} {rs : List RunAt}, Wf lo rs → (s, c) ∈ rs → c ≠ [] := by
      intro lo rs
      induction rs generalizing lo with
      | nil => intro _ h; simp at h
      | cons r rs ih =>
        intro w h
        rcases List.mem_cons.mp h with rfl | h
        · exact w.2.1
        · exact ih w.2.2 h
    exact List.length_pos_iff.mpr (this w h)
  have rb := rank_reach (next := 0) w b
  have rs' := rank_reach (next := 0) w s
  have mono := rank_mono (occ rs) hb
  -- The end of the run is the end number `rank s`.
  have stop : select (fin 0 rs) n (rank (occ rs) s) =
      some (max s (reach 0 rs s) + c.length - 1) := by
    have := rank_select_inverse (fin 0 rs) (n := n) at'.1 (by omega)
    rw [rank_const (show max s (reach 0 rs s) ≤ max s (reach 0 rs s) + c.length - 1 by omega)
      (fun i h1 h2 => at'.2.1 i h1 h2), rs'] at this
    exact this
  unfold findRun
  simp only [rb]
  rw [show rank (occ rs) b + (rank (occ rs) s - rank (occ rs) b) = rank (occ rs) s by omega, stop]
  by_cases e : rank (occ rs) s - rank (occ rs) b = 0
  · -- No run between the unit's start and `s`.
    have same := reach_same w hb (by omega)
    simp only [e, ite_true, same]
    congr 2; omega
  · have f := fin_reach (next := 0) w (show 0 < rank (occ rs) s by omega)
    have sel := rank_select_inverse (fin 0 rs) (n := n) f.2.1 (by omega)
    rw [show rank (fin 0 rs) (reach 0 rs s - 1) = rank (occ rs) s - 1 by omega] at sel
    simp only [e, ite_false, sel, Option.map_some]
    congr 2; omega

/-- Reading the slots of a located run yields its contents. -/
theorem append_decode {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {s : Nat} {c : List Nat}
    (h : (s, c) ∈ rs) :
    (List.range c.length).map (fun k => cell 0 rs (max s (reach 0 rs s) + k)) = c.map some := by
  apply List.ext_getElem?
  intro k
  have at' := (run_at (next := 0) w h).2.2
  simp only [List.getElem?_map]
  by_cases hk : k < c.length
  · rw [List.getElem?_range hk]
    simp [at' k hk, List.getElem?_eq_getElem hk]
  · simp [hk]

/-! ### Offsets -/

/-- Slots of unit `u` claimed by runs of earlier units. -/
def offset (rs : List RunAt) (u : Nat) : Nat := reach 0 rs (64 * u) - 64 * u

/-- `Table::true_offset`: walks from a unit `v` with exact offset, skipping in
each unit as many run ends as it has occupied slots. -/
def recompute (occupied fin : Nat → Bool) (n : Nat) : Nat → Nat → Nat → Option Nat
  | next, _, 0 => some next
  | next, v, k + 1 =>
    let runs := rank occupied (64 * (v + 1)) - rank occupied (64 * v)
    if runs = 0 then recompute occupied fin n next (v + 1) k
    else (select fin n (rank fin next + runs - 1)).bind fun e =>
      recompute occupied fin n (e + 1) (v + 1) k

theorem recompute_refines {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {n : Nat} :
    ∀ (k v next : Nat), rank (fin 0 rs) next = rank (occ rs) (64 * v) →
      max (64 * v) next = max (64 * v) (reach 0 rs (64 * v)) →
      reach 0 rs (64 * (v + k)) ≤ n →
      ∃ e, recompute (occ rs) (fin 0 rs) n next v k = some e ∧
        e - 64 * (v + k) = offset rs (v + k) := by
  intro k
  induction k with
  | zero =>
    intro v next _ h2 _
    exact ⟨next, rfl, by unfold offset; simp only [Nat.add_zero]; omega⟩
  | succ k ih =>
    intro v next h1 h2 h3
    have mono := rank_mono (occ rs) (show 64 * v ≤ 64 * (v + 1) by omega)
    have rmono := reach_mono 0 w (show 64 * v ≤ 64 * (v + 1) by omega)
    simp only [recompute]
    split
    · rename_i h0
      have same := reach_same w (show 64 * v ≤ 64 * (v + 1) by omega) (by omega)
      have := ih (v + 1) next (by omega) (by rw [same]; omega)
        (by rw [show v + 1 + k = v + (k + 1) by omega]; exact h3)
      rw [show v + 1 + k = v + (k + 1) by omega] at this
      exact this
    · rename_i h0
      have f := fin_reach (next := 0) w (show 0 < rank (occ rs) (64 * (v + 1)) by omega)
      have up := reach_mono 0 w (show 64 * (v + 1) ≤ 64 * (v + (k + 1)) by omega)
      have sel := rank_select_inverse (fin 0 rs) (n := n) f.2.1 (by omega)
      rw [show rank (fin 0 rs) next + (rank (occ rs) (64 * (v + 1)) - rank (occ rs) (64 * v)) - 1
        = rank (fin 0 rs) (reach 0 rs (64 * (v + 1)) - 1) by omega, sel]
      simp only [Option.bind_some, Nat.sub_add_cancel f.1]
      have r1 := rank_succ (fin 0 rs) (reach 0 rs (64 * (v + 1)) - 1)
      rw [f.2.1, Nat.sub_add_cancel f.1] at r1
      simp only [ite_true] at r1
      have := ih (v + 1) (reach 0 rs (64 * (v + 1))) (by omega) rfl
        (by rw [show v + 1 + k = v + (k + 1) by omega]; exact h3)
      rw [show v + 1 + k = v + (k + 1) by omega] at this
      exact this

/-- Offsets below a limit `cap` are stored as they are; `cap` itself stands for
"recompute" and leads to the exact offset again, starting from any earlier unit
whose offset is exact. Holds for every limit, whatever width stores it. -/
theorem offset_saturation_refines {lo : Nat} {rs : List RunAt} (w : Wf lo rs) {n v k cap : Nat}
    (exact : offset rs v < cap) (hn : reach 0 rs (64 * (v + k)) ≤ n) :
    ∃ e, recompute (occ rs) (fin 0 rs) n (64 * v + min (offset rs v) cap) v k = some e ∧
      e - 64 * (v + k) = offset rs (v + k) := by
  have b : 64 * v + min (offset rs v) cap = max (64 * v) (reach 0 rs (64 * v)) := by
    unfold offset at *; omega
  rw [b]
  exact recompute_refines w k v _ (rank_reach w _) (by omega) hn

/-- Unit 0 is always exact, so an exact unit exists. -/
theorem offset_zero (rs : List RunAt) : offset rs 0 = 0 := by
  cases rs <;> simp [offset, reach]

/-! ### Inserting and removing slots -/

/-- First free slot from `next` on: runs whose canonical slot the frontier has
reached push it to their own end. -/
def firstFree : Nat → List RunAt → Nat
  | next, [] => next
  | next, (s, c) :: rs => if s ≤ next then firstFree (next + c.length) rs else next

theorem firstFree_ge (next : Nat) (rs : List RunAt) : next ≤ firstFree next rs := by
  induction rs generalizing next with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [firstFree]; split
    · exact Nat.le_trans (by omega) (ih _)
    · exact Nat.le_refl _

theorem firstFree_near {next s : Nat} {c : List Nat} {rs : List RunAt} (h : s ≤ next) :
    firstFree next ((s, c) :: rs) = firstFree (next + c.length) rs := by simp [firstFree, h]

theorem firstFree_far {next s : Nat} {c : List Nat} {rs : List RunAt} (h : ¬ s ≤ next) :
    firstFree next ((s, c) :: rs) = next := by simp [firstFree, h]

theorem cell_low (next : Nat) (rs : List RunAt) {p : Nat} (h : p < next) :
    cell next rs p = none := by
  induction rs generalizing next with
  | nil => rfl
  | cons r rs ih =>
    simp only [cell]
    rw [ite_eq_right (by omega)]
    exact ih _ (by omega)

theorem firstFree_free (next : Nat) {lo : Nat} {rs : List RunAt} (w : Wf lo rs) :
    cell next rs (firstFree next rs) = none := by
  induction rs generalizing next lo with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    simp only [firstFree]
    split
    · rename_i h
      have := firstFree_ge (next + c.length) rs
      simp only [cell]
      rw [show max s next = next by omega, ite_eq_right (by omega)]
      exact ih _ w.2.2
    · rename_i h
      simp only [cell]
      rw [ite_eq_right (by omega)]
      exact cell_low _ _ (by omega)

/-- Taking one more slot moves everything up to the first free slot by one and
touches nothing beyond it. -/
theorem shift_preserves_others (next : Nat) (rs : List RunAt) (p : Nat) :
    cell (next + 1) rs p =
      if p ≤ next then none
      else if p ≤ firstFree next rs then cell next rs (p - 1) else cell next rs p := by
  induction rs generalizing next with
  | nil => simp [cell]
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    by_cases hp : p ≤ next
    · rw [ite_eq_left hp]; exact cell_low _ _ (by omega)
    rw [ite_eq_right hp]
    simp only [cell]
    by_cases h : s ≤ next
    · have ge := firstFree_ge (next + c.length) rs
      rw [firstFree_near h, show max s (next + 1) = next + 1 by omega,
        show max s next = next by omega]
      rw [show next + 1 + c.length = next + c.length + 1 by omega, ih]
      by_cases a : p < next + c.length + 1
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases b : p ≤ firstFree (next + c.length) rs
        · rw [ite_eq_left b, ite_eq_left b, ite_eq_right (by omega)]
        · rw [ite_eq_right b, ite_eq_right b, ite_eq_right (by omega)]
    · rw [firstFree_far h, show max s (next + 1) = s by omega, show max s next = s by omega,
        ite_eq_right hp]

/-- The end bits move along. -/
theorem shift_ends (next : Nat) {lo : Nat} (rs : List RunAt) (w : Wf lo rs) (p : Nat) :
    fin (next + 1) rs p =
      if p ≤ next then false
      else if p ≤ firstFree next rs then fin next rs (p - 1) else fin next rs p := by
  induction rs generalizing next lo with
  | nil => simp [fin]
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    have cl := List.length_pos_iff.mpr w.2.1
    by_cases hp : p ≤ next
    · rw [ite_eq_left hp]; exact fin_low w (by omega)
    rw [ite_eq_right hp]
    simp only [fin]
    by_cases h : s ≤ next
    · have ge := firstFree_ge (next + c.length) rs
      rw [firstFree_near h, show max s (next + 1) = next + 1 by omega,
        show max s next = next by omega]
      rw [show next + 1 + c.length = next + c.length + 1 by omega, ih _ w.2.2]
      by_cases a : p ≤ next + c.length
      · rw [ite_eq_left a, ite_eq_left (by omega), fin_low w.2.2 (by omega)]
        congr 1
        rw [Bool.eq_iff_iff]; simp; omega
      · rw [ite_eq_right a]
        by_cases b : p ≤ firstFree (next + c.length) rs
        · rw [ite_eq_left b, ite_eq_left b]
          congr 1
          rw [Bool.eq_iff_iff]; simp; omega
        · rw [ite_eq_right b, ite_eq_right b]
          congr 1
          rw [Bool.eq_iff_iff]; simp; omega
    · rw [firstFree_far h, show max s (next + 1) = s by omega, show max s next = s by omega,
        ite_eq_right hp]

/-- Offsets of all unit boundaries up to the free slot grow by one, others stay. -/
theorem shift_offsets (next : Nat) (rs : List RunAt) (b : Nat) :
    reach (next + 1) rs b - b =
      reach next rs b - b + if b ≤ firstFree next rs then 1 else 0 := by
  induction rs generalizing next with
  | nil =>
    show next + 1 - b = next - b + if b ≤ next then 1 else 0
    by_cases h : b ≤ next
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    simp only [reach]
    by_cases h : s ≤ next
    · rw [firstFree_near h, show max s (next + 1) = next + 1 by omega,
        show max s next = next by omega,
        show next + 1 + c.length = next + c.length + 1 by omega]
      have ge := firstFree_ge (next + c.length) rs
      split
      · exact ih _
      · rw [ite_eq_left (by omega)]; omega
    · rw [firstFree_far h, show max s (next + 1) = s by omega,
        show max s next = s by omega]
      split
      · rw [ite_eq_right (by omega)]; rfl
      · by_cases h' : b ≤ next
        · rw [ite_eq_left h']; omega
        · rw [ite_eq_right h']; omega

/-- `Table::open`: writing `x` between the slots `a` and `b` of a run. Slots before
it keep their contents, slots up to the free one move by one. -/
theorem insert_slot (next s : Nat) (a b : List Nat) (x : Nat) (rs : List RunAt) (p : Nat) :
    let start := max s next
    let free := firstFree (start + (a ++ b).length) rs
    cell next ((s, a ++ x :: b) :: rs) p =
      if p < start + a.length then cell next ((s, a ++ b) :: rs) p
      else if p = start + a.length then some x
      else if p ≤ free then cell next ((s, a ++ b) :: rs) (p - 1)
      else cell next ((s, a ++ b) :: rs) p := by
  intro start free
  have ge : start + (a ++ b).length ≤ free := firstFree_ge _ _
  have l1 : (a ++ x :: b).length = (a ++ b).length + 1 := by simp; omega
  have l2 : (a ++ b).length = a.length + b.length := by simp
  simp only [cell]
  rw [show max s next = start from rfl]
  by_cases h1 : p < start + a.length
  · rw [ite_eq_left h1]
    by_cases h0 : start ≤ p
    · rw [ite_eq_left (by omega), ite_eq_left (by omega),
        List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), cell_low _ _ (by omega),
        cell_low _ _ (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : p = start + a.length
    · rw [ite_eq_left h2, ite_eq_left (by omega), h2, Nat.add_sub_cancel_left,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    · rw [ite_eq_right h2]
      by_cases h3 : p < start + (a ++ x :: b).length
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          show p - start - a.length = (p - 1 - start - a.length) + 1 by omega]
        simp
      · rw [ite_eq_right (by omega), l1,
          show start + ((a ++ b).length + 1) = start + (a ++ b).length + 1 by omega,
          shift_preserves_others, ite_eq_right (by omega)]
        by_cases h4 : p ≤ free
        · rw [ite_eq_left h4, ite_eq_left h4, ite_eq_right (by omega)]
        · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_right (by omega)]

/-- `Table::close` undoes it: slots after the removed one move back by one, and
the last slot of the cluster becomes free. -/
theorem erase_decode (next s : Nat) (a b : List Nat) (x : Nat) {lo : Nat} (rs : List RunAt)
    (w : Wf lo rs) (p : Nat) :
    let start := max s next
    let last := firstFree (start + (a ++ b).length) rs
    cell next ((s, a ++ b) :: rs) p =
      if p < start + a.length then cell next ((s, a ++ x :: b) :: rs) p
      else if p < last then cell next ((s, a ++ x :: b) :: rs) (p + 1)
      else if p = last then none
      else cell next ((s, a ++ x :: b) :: rs) p := by
  intro start last
  have ge : start + (a ++ b).length ≤ last := firstFree_ge _ _
  have l2 : (a ++ b).length = a.length + b.length := by simp
  by_cases h1 : p < start + a.length
  · rw [ite_eq_left h1, insert_slot]
    exact (ite_eq_left h1).symm
  · rw [ite_eq_right h1]
    by_cases h2 : p < last
    · rw [ite_eq_left h2, insert_slot]
      rw [ite_eq_right (show ¬ p + 1 < max s next + a.length by omega),
        ite_eq_right (show ¬ p + 1 = max s next + a.length by omega),
        ite_eq_left (show p + 1 ≤ firstFree (max s next + (a ++ b).length) rs from h2),
        Nat.add_sub_cancel]
    · rw [ite_eq_right h2]
      by_cases h3 : p = last
      · rw [ite_eq_left h3, h3]
        simp only [cell]
        rw [ite_eq_right (by omega)]
        exact firstFree_free _ w
      · rw [ite_eq_right h3, insert_slot]
        rw [ite_eq_right (show ¬ p < max s next + a.length by omega),
          ite_eq_right (show ¬ p = max s next + a.length by omega),
          ite_eq_right (show ¬ p ≤ last by omega)]
end Zeno
