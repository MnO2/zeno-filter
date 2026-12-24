import Zeno.Geometry
import Zeno.Rsqf
/-! P6: one growth step in memory, and the slots that represent a state.

`gather` and `spread` work on a flat memory of slots, exactly as `growth::gather`
and `Table::spread` do: first every run is rewritten and packed against the top of
the planned area, highest first; then the packed runs are dropped at their final
positions, lowest first. -/
namespace Zeno

abbrev Mem := Nat → Nat

def readAt (M : Mem) (a n : Nat) : List Nat := (List.range n).map fun k => M (a + k)
def writeAt (M : Mem) (a : Nat) (l : List Nat) : Mem := fun p =>
  if a ≤ p ∧ p < a + l.length then l.getD (p - a) 0 else M p

theorem readAt_congr {M M' : Mem} {a n : Nat} (h : ∀ p, a ≤ p → p < a + n → M' p = M p) :
    readAt M' a n = readAt M a n :=
  List.map_congr_left fun k hk => h _ (by omega) (by simp at hk; omega)

theorem readAt_write_same (M : Mem) (a : Nat) (l : List Nat) :
    readAt (writeAt M a l) a l.length = l := by
  apply List.ext_getElem (by simp [readAt])
  intro k h1 h2
  simp [readAt, writeAt, h2]

theorem writeAt_other {M : Mem} {a p : Nat} {l : List Nat} (h : p < a ∨ a + l.length ≤ p) :
    writeAt M a l p = M p := by
  unfold writeAt; rw [ite_eq_right (by omega)]

theorem readAt_append (M : Mem) (a m n : Nat) :
    readAt M a (m + n) = readAt M a m ++ readAt M (a + m) n := by
  simp [readAt, List.range_add, Nat.add_assoc, Function.comp_def]

/-- A run at its physical position: canonical slot, first slot, contents. -/
abbrev PlacedRun := Nat × Nat × List Nat

/-- Rewriting of one run, all children one after the other. -/
abbrev Rewrite := Nat → List Nat → List Nat

def newSize (f : Rewrite) (rs : List PlacedRun) : Nat :=
  (rs.map fun r => (f r.1 r.2.2).length).sum

/-- Runs lie one after the other. -/
def Ordered : Nat → List PlacedRun → Prop
  | _, [] => True
  | lo, (_, a, c) :: rs => lo ≤ a ∧ Ordered (a + c.length) rs

/-- What the plan guarantees: from each run on, the new contents fit between that
run's old start and the top. -/
def Fits (f : Rewrite) (top : Nat) : List PlacedRun → Prop
  | [] => True
  | r :: rs => r.2.1 + newSize f (r :: rs) ≤ top ∧ Fits f top rs

/-- Rewrites and packs runs, last one first. Returns the write cursor. -/
def gather (f : Rewrite) (top : Nat) (M : Mem) : List PlacedRun → Mem × Nat
  | [] => (M, top)
  | (s, a, c) :: rs =>
    let (M1, w) := gather f top M rs
    let new := f s (readAt M1 a c.length)
    (writeAt M1 (w - new.length) new, w - new.length)

/-- The packed area receives every rewritten run exactly once and in order, and
nothing outside it changes. -/
theorem gather_refines (f : Rewrite) (top lo : Nat) (M : Mem) (rs : List PlacedRun)
    (ord : Ordered lo rs) (fit : Fits f top rs)
    (old : ∀ r ∈ rs, readAt M r.2.1 r.2.2.length = r.2.2) :
    (gather f top M rs).2 + newSize f rs = top ∧
      (∀ p, p < (gather f top M rs).2 ∨ top ≤ p → (gather f top M rs).1 p = M p) ∧
      readAt (gather f top M rs).1 (gather f top M rs).2 (newSize f rs) =
        rs.flatMap fun r => f r.1 r.2.2 := by
  induction rs generalizing lo with
  | nil => simp [gather, newSize, readAt]
  | cons r rs ih =>
    obtain ⟨s, a, c⟩ := r
    obtain ⟨i1, i2, i3⟩ := ih (a + c.length) ord.2 fit.2 (fun r hr => old r (by simp [hr]))
    have sz : newSize f ((s, a, c) :: rs) = (f s c).length + newSize f rs := by
      simp [newSize]
    have fit1 := fit.1
    rw [sz] at fit1
    simp only at fit1
    -- The run about to be read lies below everything written so far.
    have src : readAt (gather f top M rs).1 a c.length = c := by
      rw [readAt_congr (M := M)]
      · exact old (s, a, c) (by simp)
      · intro p h1 h2
        apply i2
        cases rs with
        | nil => simp only [gather]; omega
        | cons r' rs =>
          have o := ord.2.1
          have ft := fit.2.1
          have : a + c.length ≤ r'.2.1 := o
          left; omega
    simp only [gather, src, sz]
    refine ⟨by omega, ?_, ?_⟩
    · intro p hp
      rw [writeAt_other (by omega)]
      exact i2 p (by omega)
    · rw [readAt_append, readAt_write_same,
        show (gather f top M rs).2 - (f s c).length + (f s c).length =
          (gather f top M rs).2 by omega]
      rw [readAt_congr (M := (gather f top M rs).1)
        (fun p h1 _ => writeAt_other (by omega)), i3]
      rfl

/-- Writing a run never touches it or any run below it before they are read. -/
theorem unread_prefix_protected (f : Rewrite) (top lo : Nat) (M : Mem) (r : PlacedRun)
    (rs : List PlacedRun) (ord : Ordered lo (r :: rs)) (fit : Fits f top (r :: rs))
    (old : ∀ x ∈ r :: rs, readAt M x.2.1 x.2.2.length = x.2.2) :
    r.2.1 ≤ (gather f top M (r :: rs)).2 ∧
      ∀ p, p < r.2.1 → (gather f top M (r :: rs)).1 p = M p := by
  have g := gather_refines f top lo M (r :: rs) ord fit old
  have := fit.1
  exact ⟨by omega, fun p hp => g.2.1 p (by omega)⟩

/-- The write cursor only moves down. -/
theorem backward_cursor_decreases (f : Rewrite) (top : Nat) (M : Mem) (r : PlacedRun)
    (rs : List PlacedRun) : (gather f top M (r :: rs)).2 ≤ (gather f top M rs).2 := by
  simp only [gather]; omega

/-! ### Spreading -/

/-- First slot after the final layout. -/
def layoutEnd (next : Nat) : List RunAt → Nat
  | [] => next
  | (s, c) :: rs => layoutEnd (max s next + c.length) rs

def total (rs : List RunAt) : Nat := (rs.map fun r => r.2.length).sum

theorem layoutEnd_ge (next : Nat) (rs : List RunAt) : next + total rs ≤ layoutEnd next rs := by
  induction rs generalizing next with
  | nil => simp [layoutEnd, total]
  | cons r rs ih =>
    have := ih (max r.1 next + r.2.length)
    simp only [layoutEnd, total, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- Drops packed runs at their final positions, lowest first. -/
def spread (next from_ : Nat) (M : Mem) : List RunAt → Mem
  | [] => M
  | (s, c) :: rs =>
    let start := max s next
    spread (start + c.length) (from_ + c.length)
      (writeAt M start (readAt M from_ c.length)) rs

/-- If the final layout ends no later than the packed area, every slot of the
final layout ends up with its contents. -/
theorem spread_refines (next from_ : Nat) (M : Mem) (rs : List RunAt)
    (packed : readAt M from_ (total rs) = rs.flatMap fun r => r.2)
    (room : layoutEnd next rs ≤ from_ + total rs) :
    (∀ p, p < next → spread next from_ M rs p = M p) ∧
      ∀ p x, cell next rs p = some x → spread next from_ M rs p = x := by
  induction rs generalizing next from_ M with
  | nil => simp [spread, cell]
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    have tot : total ((s, c) :: rs) = c.length + total rs := by simp [total]
    have ge := layoutEnd_ge (max s next + c.length) rs
    simp only [layoutEnd] at room
    rw [tot] at packed room
    rw [readAt_append, List.flatMap_cons] at packed
    have ⟨p1, p2⟩ := List.append_inj packed (by simp [readAt])
    simp only at p1
    simp only [spread, p1]
    have ih := ih (max s next + c.length) (from_ + c.length) (writeAt M (max s next) c)
      (by
        rw [← p2]
        exact readAt_congr fun p h1 _ => writeAt_other (by omega))
      (by omega)
    refine ⟨fun p hp => ?_, fun p x hx => ?_⟩
    · rw [ih.1 p (by omega)]; exact writeAt_other (by omega)
    · simp only [cell] at hx
      split at hx
      · rename_i h
        rw [ih.1 p (by omega)]
        simp [writeAt, h, List.getD, hx]
      · exact ih.2 p x hx

/-! ### Plan -/

/-- Largest distance by which an old run is ahead of the new slots before it. -/
def lead (f : Rewrite) : Nat → List PlacedRun → Nat
  | _, [] => 0
  | used, r :: rs => max (r.2.1 - used) (lead f (used + (f r.1 r.2.2).length) rs)

theorem plan_fits (f : Rewrite) (top used : Nat) (rs : List PlacedRun)
    (h : used + newSize f rs + lead f used rs ≤ top) : Fits f top rs := by
  induction rs generalizing used with
  | nil => trivial
  | cons r rs ih =>
    have sz : newSize f (r :: rs) = (f r.1 r.2.2).length + newSize f rs := by simp [newSize]
    simp only [lead] at h
    rw [sz] at h
    exact ⟨by rw [sz]; omega, ih (used + (f r.1 r.2.2).length) (by omega)⟩

/-! ### A whole step -/

/-- Runs of a table with their first slots. -/
def starts (next : Nat) : List RunAt → List PlacedRun
  | [] => []
  | (s, c) :: rs => (s, max s next, c) :: starts (max s next + c.length) rs

/-- `M` holds the table `rs`. Free slots may contain anything. -/
def Holds (M : Mem) (rs : List RunAt) : Prop := ∀ p x, cell 0 rs p = some x → M p = x

theorem starts_facts (M : Mem) (next : Nat) (rs : List RunAt)
    (h : ∀ p x, cell next rs p = some x → M p = x) :
    Ordered next (starts next rs) ∧
      ∀ r ∈ starts next rs, readAt M r.2.1 r.2.2.length = r.2.2 := by
  induction rs generalizing next with
  | nil => simp [starts, Ordered]
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    have ih := ih (max s next + c.length) (fun p x hx => by
      apply h p x
      simp only [cell]
      rw [ite_eq_right]
      · exact hx
      · intro hp; rw [cell_low _ _ hp.2] at hx; simp at hx)
    refine ⟨⟨by omega, ih.1⟩, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · apply List.ext_getElem (by simp [readAt])
      intro k h1 h2
      simp only [readAt, List.getElem_map, List.getElem_range]
      apply h
      simp only [cell]
      rw [ite_eq_left (by simp only at h2; omega), Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem h2
    · exact ih.2 r hr

/-- Every run is replaced by its children, and each of them arrives exactly where
the new table expects it, whatever the memory held elsewhere. `top` is any value
at or above the planned one. -/
theorem migrate_once {M : Mem} {rs : List RunAt} (h : Holds M rs)
    (kids : RunAt → List RunAt) {top : Nat} :
    let f : Rewrite := fun s c => (kids (s, c)).flatMap fun r => r.2
    let old := starts 0 rs
    let new := rs.flatMap kids
    newSize f old + lead f 0 old ≤ top → layoutEnd 0 new ≤ top →
    Holds (spread 0 (gather f top M old).2 (gather f top M old).1 new) new := by
  intro f old new h1 h2
  have ⟨ord, src⟩ := starts_facts M 0 rs h
  have g := gather_refines f top 0 M old ord (plan_fits f top 0 old (by omega)) src
  have flat : ∀ (n : Nat) (rs : List RunAt),
      ((starts n rs).flatMap fun r => f r.1 r.2.2) =
        (rs.flatMap kids).flatMap fun r => r.2 := by
    intro n rs
    induction rs generalizing n with
    | nil => rfl
    | cons r rs ih => simp [starts, ih, f]
  have size : newSize f old = total new := by
    have := congrArg List.length (flat 0 rs)
    rw [List.length_flatMap, List.length_flatMap] at this
    exact this
  have sp := spread_refines 0 (gather f top M old).2 (gather f top M old).1 new
    (by rw [← size, g.2.2]; exact flat 0 rs) (by omega)
  exact sp.2

/-! ### Closing gaps

`void::clean_up` shortens runs where they are. It shares `spread` with a growth step,
but its source is not packed. -/

/-- Rewrites every run and moves it down to its final position, lowest first. A run
that is left empty disappears. -/
def compact (f : Rewrite) (next : Nat) (M : Mem) : List PlacedRun → Mem
  | [] => M
  | (s, a, c) :: rs =>
    let new := f s (readAt M a c.length)
    if new = [] then compact f next M rs
    else compact f (max s next + new.length) (writeAt M (max s next) new) rs

/-- The runs after `compact`. -/
def rewritten (f : Rewrite) (rs : List RunAt) : List RunAt :=
  rs.filterMap fun r => if f r.1 r.2 = [] then none else some (r.1, f r.1 r.2)

theorem starts_ge (next : Nat) (rs : List RunAt) : ∀ r ∈ starts next rs, next ≤ r.2.1 := by
  induction rs generalizing next with
  | nil => simp [starts]
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only; omega
    · have := ih _ x hx; omega

/-- `next` is where the new layout has got to, `old` is where the old one had. -/
theorem compact_from (f : Rewrite) (next old : Nat) (M : Mem) (rs : List RunAt)
    (behind : next ≤ old) (src : ∀ r ∈ starts old rs, readAt M r.2.1 r.2.2.length = r.2.2)
    (small : ∀ r ∈ rs, (f r.1 r.2).length ≤ r.2.length) :
    (∀ p, p < next → compact f next M (starts old rs) p = M p) ∧
      ∀ p x, cell next (rewritten f rs) p = some x → compact f next M (starts old rs) p = x := by
  induction rs generalizing next old M with
  | nil => simp [starts, compact, rewritten, cell]
  | cons r rs ih =>
    obtain ⟨s, c⟩ := r
    have here := src (s, max s old, c) (by simp [starts])
    have fits := small (s, c) (by simp)
    simp only at here fits
    have small' : ∀ r ∈ rs, (f r.1 r.2).length ≤ r.2.length := fun r hr => small r (by simp [hr])
    have src' : ∀ r ∈ starts (max s old + c.length) rs, readAt M r.2.1 r.2.2.length = r.2.2 :=
      fun r hr => src r (by simp [starts, hr])
    simp only [starts, compact, here]
    by_cases hn : f s c = []
    · rw [ite_eq_left hn]
      have e : rewritten f ((s, c) :: rs) = rewritten f rs := by simp [rewritten, hn]
      rw [e]
      exact ih next _ M (by omega) src' small'
    · rw [ite_eq_right hn]
      have e : rewritten f ((s, c) :: rs) = (s, f s c) :: rewritten f rs := by
        simp [rewritten, hn]
      -- The new run ends no later than the old one, so all later runs are still there.
      have ih := ih (max s next + (f s c).length) (max s old + c.length)
        (writeAt M (max s next) (f s c)) (by omega)
        (fun r hr => by
          have := starts_ge _ _ r hr
          rw [readAt_congr fun p h1 _ => writeAt_other (by omega)]
          exact src' r hr) small'
      refine ⟨fun p hp => ?_, fun p x hx => ?_⟩
      · rw [ih.1 p (by omega)]; exact writeAt_other (by omega)
      · rw [e] at hx
        simp only [cell] at hx
        split at hx
        · rename_i h
          rw [ih.1 p (by omega)]
          simp [writeAt, h, List.getD, hx]
        · exact ih.2 p x hx

/-- Rewriting runs that do not get longer and closing the gaps in one pass overwrites
no run before it is read, and yields the table of the rewritten runs. -/
theorem compact_refines {M : Mem} {rs : List RunAt} (h : Holds M rs) (f : Rewrite)
    (small : ∀ r ∈ rs, (f r.1 r.2).length ≤ r.2.length) :
    Holds (compact f 0 M (starts 0 rs)) (rewritten f rs) :=
  (compact_from f 0 0 M rs (Nat.le_refl 0) (starts_facts M 0 rs h).2 small).2

/-! ### Failure before the commit

Preparing a step appends empty blocks and re-lays out existing blocks one by one.
Every block knows its own slot width, so stopping anywhere changes no slot. -/

structure Block where
  width : Nat
  slots : Nat
  data : Nat

def Block.get (b : Block) (k : Nat) : Nat := getSlot b.width b.data k
def Block.widen (b : Block) (w : Nat) : Block :=
  { b with width := w, data := Zeno.widen b.width w b.data b.slots }

/-- Widening stopped after `done` blocks. -/
def prepareUpTo (w : Nat) : Nat → List Block → List Block
  | 0, bs => bs
  | _, [] => []
  | done + 1, b :: bs => b.widen w :: prepareUpTo w done bs

theorem error_preserves_live {w : Nat} (bs : List Block) (hw : ∀ b ∈ bs, b.width ≤ w)
    (done j k : Nat) (hj : j < bs.length) (hk : k < bs[j].slots) :
    ((prepareUpTo w done bs)[j]?.map fun b => b.get k) = some (bs[j].get k) := by
  induction bs generalizing done j with
  | nil => simp at hj
  | cons b bs ih =>
    match done, j with
    | 0, j => simp [prepareUpTo, List.getElem?_eq_getElem hj]
    | done + 1, 0 =>
      simp only [prepareUpTo, List.getElem?_cons_zero, Option.map_some, List.getElem_cons_zero]
      simp only [List.getElem_cons_zero] at hk
      exact congrArg some (widen_refines (hw b (by simp)) hk)
    | done + 1, j + 1 =>
      simp only [prepareUpTo, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih (fun b hb => hw b (by simp [hb])) done j (by simpa using hj) (by simpa using hk)

/-! ### The slots that represent a state -/

theorem val_leaves (k : Nat) (v : Bits) :
    (leaves k v).map val = (List.range (2 ^ k)).map fun j => val v * 2 ^ k + j := by
  induction k generalizing v with
  | zero => simp [leaves]
  | succ k ih =>
    simp only [leaves, List.map_append, ih, val_snoc, Nat.pow_succ]
    rw [show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j _
      simp only [Bool.toNat_false, Nat.add_zero]
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.two_mul]
    · apply List.map_congr_left
      intro j _
      simp only [Bool.toNat_true, Function.comp_apply]
      rw [Nat.add_mul, Nat.mul_comm 2, Nat.mul_assoc, Nat.two_mul]
      simp only [Nat.mul_add]; omega

/-- Nonempty runs at their canonical slots, encoded for slot width `w`. -/
def image (n w : Nat) (hw : 2 ≤ w) (S : State) : List RunAt :=
  (leaves S.q []).filterMap fun i =>
    if S.run i = {} then none
    else some (slot (2 ^ S.q) n (val i), encodeRun w hw (S.run i))

/-- Entries fit the slot width. -/
def Fit (w : Nat) (S : State) : Prop :=
  ∀ i, i.length = S.q → ∀ p ∈ (S.run i).entries, p ≠ [] ∧ p.length < w

theorem image_wf {n w : Nat} (hw : 4 ≤ w) (S : State) (hn : 2 ^ S.q ≤ n) :
    Wf 0 (image n w (by omega) S) := by
  have asc : (leaves S.q []).Pairwise fun a b => val a < val b := by
    have : ((leaves S.q []).map val).Pairwise (· < ·) := by
      rw [val_leaves]
      simp only [val, List.foldl_nil, Nat.zero_mul, Nat.zero_add, List.map_id']
      exact List.pairwise_lt_range
    exact List.pairwise_map.mp this
  unfold image
  suffices ∀ (l : List Bits) (lo : Nat), l.Pairwise (fun a b => val a < val b) →
      (∀ i ∈ l, lo ≤ slot (2 ^ S.q) n (val i)) →
      Wf lo (l.filterMap fun i => if S.run i = {} then none
        else some (slot (2 ^ S.q) n (val i), encodeRun w (by omega) (S.run i))) from
    this _ 0 asc (fun _ _ => Nat.zero_le _)
  intro l
  induction l with
  | nil => intros; trivial
  | cons i l ih =>
    intro lo h hlo
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [List.filterMap_cons]
    by_cases e : S.run i = {}
    · simp only [e, ite_true]
      exact ih lo h2 (fun j hj => hlo j (by simp [hj]))
    · simp only [e, ite_false]
      refine ⟨hlo i (by simp), fun x => e ((encodeRun_eq_nil hw).mp x), ?_⟩
      exact ih _ h2 fun j hj => strict_slot (Nat.two_pow_pos _) hn (h1 j hj)

/-- Looks a quotient up in the physical table: occupied bit, rank and select from
the start of its unit, then decoding the slots in between. -/
def physicalRun (rs : List RunAt) (w end_ s : Nat) : Option Run :=
  if occ rs s then
    match findRun (occ rs) (fin 0 rs) end_ (64 * (s / 64))
        (64 * (s / 64) + offset rs (s / 64)) s with
    | some (first, last) =>
      (((List.range (last + 1 - first)).map fun k => cell 0 rs (first + k)).mapM id).bind
        (decodeRun w)
    | none => none
  else some {}

theorem mapM_id_some (l : List Nat) : (l.map some).mapM id = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

/-- The physical table answers every quotient with exactly the run of the state. -/
theorem physical_run {n w : Nat} (hw : 4 ≤ w) {S : State} (hn : 2 ^ S.q ≤ n) (hf : Fit w S)
    {end_ : Nat} (he : ∀ r ∈ image n w (by omega) S,
      max r.1 (reach 0 (image n w (by omega) S) r.1) + r.2.length ≤ end_)
    {i : Bits} (hi : i.length = S.q) :
    physicalRun (image n w (by omega) S) w end_ (slot (2 ^ S.q) n (val i)) = some (S.run i) := by
  have wf := image_wf hw S hn
  have mem : i ∈ leaves S.q [] := mem_leaves.mpr ⟨i, hi, by simp⟩
  unfold physicalRun
  by_cases e : S.run i = {}
  · have : occ (image n w (by omega) S) (slot (2 ^ S.q) n (val i)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [occ, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨r, hr, hs⟩ := h
      simp only [image, List.mem_filterMap] at hr
      obtain ⟨j, hj, hr⟩ := hr
      split at hr
      · simp at hr
      · rename_i hne
        simp only [Option.some.injEq] at hr
        subst hr
        simp only at hs
        have ht : j.length = S.q := by
          obtain ⟨t, ht, rfl⟩ := mem_leaves.mp hj; simpa using ht
        have v : val j = val i := by
          have := congrArg (unslot (2 ^ S.q) n) hs
          simpa [inverse_on_image (Nat.two_pow_pos _) hn] using this
        have := val_inj (by omega) v
        subst this
        exact hne e
    simp [this, e]
  · have hr : (slot (2 ^ S.q) n (val i), encodeRun w (by omega) (S.run i)) ∈
        image n w (by omega) S := by
      simp only [image, List.mem_filterMap]
      exact ⟨i, mem, by simp [e]⟩
    have oc : occ (image n w (by omega) S) (slot (2 ^ S.q) n (val i)) = true := by
      simp only [occ, List.any_eq_true, beq_iff_eq]; exact ⟨_, hr, rfl⟩
    have ne : encodeRun w (by omega) (S.run i) ≠ [] := fun x => e ((encodeRun_eq_nil hw).mp x)
    have len := List.length_pos_iff.mpr ne
    generalize hs : slot (2 ^ S.q) n (val i) = s at *
    have b := run_bounds wf hr (b := 64 * (s / 64)) (by omega) (he _ hr)
    rw [ite_eq_left oc]
    rw [show 64 * (s / 64) + offset (image n w (by omega) S) (s / 64) =
      max (64 * (s / 64)) (reach 0 (image n w (by omega) S) (64 * (s / 64))) by
        unfold offset; omega, b]
    have d := append_decode wf hr
    simp only
    rw [show max s (reach 0 (image n w (by omega) S) s) +
      (encodeRun w (by omega) (S.run i)).length - 1 + 1 -
        max s (reach 0 (image n w (by omega) S) s) =
        (encodeRun w (by omega) (S.run i)).length by omega, d, mapM_id_some]
    exact run_roundtrip hw _ (hf i hi)

/-- Positions of an intermediate step: each run moves, contents and quotient stay. -/
def stretchRun (q n n' : Nat) (r : RunAt) : List RunAt :=
  [(slot (2 ^ q) n' (unslot (2 ^ q) n r.1), r.2)]

theorem stretch_preserves {n n' w : Nat} (hw : 2 ≤ w) (S : State) (hn : 2 ^ S.q ≤ n) :
    (image n w hw S).flatMap (stretchRun S.q n n') = image n' w hw S := by
  unfold image
  generalize leaves S.q [] = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filterMap_cons]
    by_cases e : S.run i = {}
    · simpa only [e, ite_true] using ih
    · simp only [e, ite_false, List.flatMap_cons, stretchRun,
        inverse_on_image (Nat.two_pow_pos _) hn, List.singleton_append]
      exact congrArg _ ih

/-! ### Doubling as a rewrite of runs -/

/-- Child `d` of a run whose quotient has parity `o`. -/
def childRun (o : Bool) (r : Run) (d : Bool) : Run :=
  { entries := r.entries.filterMap (childEntry d)
    marks := r.marks.split o (r.entries.count [d]) d }

theorem double_eq (S : State) (f : Nat) (i : Bits) (d : Bool) :
    (S.double f).run (i ++ [d]) = childRun (odd i) (S.clean.run i) d := by
  simp [State.double, State.clean, childRun, odd_snoc]

/-- Nonempty children at their new canonical slots, computed from the encoded run. -/
def splitRun (q n n' w w' : Nat) (hw' : 2 ≤ w') (r : RunAt) : List RunAt :=
  let i := toBits q (unslot (2 ^ q) n r.1)
  match decodeRun w r.2 with
  | none => []
  | some run => [false, true].filterMap fun d =>
    let kid := childRun (odd i) run d
    if kid = {} then none
    else some (slot (2 ^ (q + 1)) n' (val (i ++ [d])), encodeRun w' hw' kid)

theorem leaves_succ (k : Nat) (v : Bits) :
    leaves (k + 1) v = (leaves k v).flatMap fun i => [i ++ [false], i ++ [true]] := by
  induction k generalizing v with
  | zero => simp [leaves]
  | succ k ih =>
    rw [leaves, ih, ih]
    conv => rhs; rw [leaves]
    rw [List.flatMap_append]

/-- Rewriting the runs of the settled table one by one gives the table of the
doubled state, with any wider slots. -/
theorem sacrifice_refines {n n' w w' : Nat} (hw : 4 ≤ w) (hw' : 2 ≤ w') (S : State) (f : Nat)
    (hn : 2 ^ S.q ≤ n) (hf : Fit w S) :
    (image n w (by omega) S.clean).flatMap (splitRun S.q n n' w w' hw') =
      image n' w' hw' (S.double f) := by
  have key : ∀ (l : List Bits), (∀ i ∈ l, i.length = S.q) →
      (l.filterMap fun i => if S.clean.run i = {} then none
        else some (slot (2 ^ S.q) n (val i), encodeRun w (by omega) (S.clean.run i))).flatMap
          (splitRun S.q n n' w w' hw') =
      (l.flatMap fun i => [i ++ [false], i ++ [true]]).filterMap fun j =>
        if (S.double f).run j = {} then none
        else some (slot (2 ^ (S.q + 1)) n' (val j), encodeRun w' hw' ((S.double f).run j)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro h
      have hi := h i (by simp)
      have ih := ih (fun j hj => h j (by simp [hj]))
      simp only [List.filterMap_cons, List.flatMap_cons, List.filterMap_append]
      rw [← ih]
      by_cases e : S.clean.run i = {}
      · simp only [e, ite_true]
        have z : ∀ d, childRun (odd i) {} d = {} := by
          intro d; simp [childRun, Marks.split]
        simp [double_eq, e, z]
      · simp only [e, ite_false, List.flatMap_cons]
        congr 1
        have rt := run_roundtrip hw (S.clean.run i) (hf i hi)
        simp only [splitRun, inverse_on_image (Nat.two_pow_pos _) hn, rt]
        have tb : toBits S.q (val i) = i := by rw [← hi]; exact toBits_val i
        rw [tb]
        simp [List.filterMap_cons, double_eq]
  have := key (leaves S.q []) (fun i hi => by
    obtain ⟨t, ht, rfl⟩ := mem_leaves.mp hi; simpa using ht)
  rw [← leaves_succ] at this
  exact this
end Zeno
