import Zeno.Void
/-! P7: the filter as a map from quotients to runs, and why it never forgets.

This state machine performs the same steps as `filter.rs` on decoded runs: ordered
entries plus marks per quotient, first match wins, deferred void deletes, clean-up
and local splitting on a doubling. How runs are encoded into slots and moved
around in memory is the subject of `Codec`, `Rsqf` and `Growth`. -/
namespace Zeno

/-- A decoded run: remembered bits of each entry, longest first, and the marks. -/
structure Run where
  entries : List Bits := []
  marks : Marks := {}
deriving Repr, Inhabited, DecidableEq

structure State where
  /-- Quotient bits. -/
  q : Nat
  /-- Remembered bits of a fresh entry, `w - 1`. -/
  f : Nat
  run : Bits → Run
  len : Nat

/-- Most significant bit first value. -/
def val : Bits → Nat := List.foldl (fun n b => 2 * n + b.toNat) 0

/-- Order of the slot codes: more remembered bits first, then by value. -/
def before (a b : Bits) : Bool :=
  b.length < a.length || (a.length == b.length && val a ≤ val b)

def insertEntry (p : Bits) : List Bits → List Bits
  | [] => [p]
  | e :: es => if before p e then p :: e :: es else e :: insertEntry p es

def lookup (l : List (Bits × Marks)) (i : Bits) : Marks :=
  ((l.find? fun x => x.1 == i).map Prod.snd).getD {}

/-- What an entry becomes in child `d`. -/
def childEntry (d : Bool) : Bits → Option Bits
  | b :: c :: t => if b = d then some (c :: t) else none
  | _ => none

namespace State
def empty (q f : Nat) : State := ⟨q, f, fun _ => {}, 0⟩

def set (S : State) (i : Bits) (r : Run) : Bits → Run := fun j => if j = i then r else S.run j

def query (S : State) (h : Bits) : Bool :=
  let r := S.run (h.take S.q)
  r.entries.any (fun p => p.isPrefixOf (h.drop S.q)) || r.marks.isLive

def insert (S : State) (h : Bits) : State :=
  let i := h.take S.q
  let r := S.run i
  { S with
    run := S.set i { r with entries := insertEntry ((h.drop S.q).take S.f) r.entries }
    len := S.len + 1 }

/-- Replaces the run of `h` and counts one digest less. -/
def put (S : State) (h : Bits) (r : Run) : State :=
  { S with run := S.set (h.take S.q) r, len := S.len - 1 }

/-- `none` stands for `Error::NoMatch`, which leaves the filter unchanged. -/
def remove (S : State) (h : Bits) : Option State :=
  let i := h.take S.q
  let r := S.run i
  let done (r : Run) : State :=
    if S.len = 1 then empty S.q S.f else S.put h r
  if S.len = 0 then none
  else match r.entries.find? (fun p => p.isPrefixOf (h.drop S.q)) with
    | some e => some (done { r with entries := r.entries.erase e })
    | none => r.marks.consume.map fun m => done { r with marks := m.1 }

/-- Settles every deferred delete, quotients unchanged. -/
def clean (S : State) : State :=
  let ms := (cleanUp ((leaves S.q []).map fun i => (i, (S.run i).marks))).1
  { S with run := fun i => { S.run i with marks := lookup ms i } }

/-- Completes a period: clean-up, then every run splits into two. -/
def double (S : State) (f : Nat) : State :=
  let clean := (cleanUp ((leaves S.q []).map fun i => (i, (S.run i).marks))).1
  { q := S.q + 1
    f := f
    len := S.len
    run := fun j =>
      let i := j.dropLast
      let d := odd j
      let es := (S.run i).entries
      { entries := es.filterMap (childEntry d)
        marks := (lookup clean i).split (odd i) (es.count [d]) d } }
end State

/-! ### Simulation -/

/-- `S` stores the tokens counted by `V`, of which `D` have been given up, and the
rest still accounts for every digest in `L`. -/
structure Sim (n : Nat) (S : State) (L : List Bits) (V D : Count) : Prop where
  len : S.len = L.length
  digests : ∀ h ∈ L, h.length = n
  room : S.q + S.f ≤ n
  fresh : 1 ≤ S.f
  entry : ∀ i, i.length = S.q → ∀ p, p ≠ [] → (S.run i).entries.count p = V (i ++ p)
  nonempty : ∀ i, i.length = S.q → [] ∉ (S.run i).entries
  sorted : ∀ i, i.length = S.q →
    (S.run i).entries.Pairwise fun a b => b.length ≤ a.length
  marks : ∀ i, i.length = S.q → (S.run i).marks = (markAt V i).defer (D i)
  covered : need V (fun i => need V (demand V L) (n - S.q) i + D i) S.q [] = 0

theorem down_congr {V V' : Count} (s v : Bits) (c : Ctx)
    (h : ∀ u, v.length ≤ u.length → u.length < v.length + s.length → u <+: v ++ s → V' u = V u) :
    Ctx.down V' c v s = Ctx.down V c v s := by
  induction s generalizing v c with
  | nil => rfl
  | cons b s ih =>
    simp only [Ctx.down]
    rw [h v (Nat.le_refl _) (by simp) (List.prefix_append _ _)]
    apply ih
    intro u h1 h2 h3
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
    exact h u (by omega) (by simp only [List.length_cons]; omega) (by simpa using h3)

/-- Marks of a quotient only depend on tokens that are prefixes of it. -/
theorem markAt_congr {V V' : Count} {i : Bits} (hi : V' i = V i)
    (h : ∀ u, u.length < i.length → V' u = V u) : markAt V' i = markAt V i := by
  simp only [markAt, marksOf, hi]
  rw [down_congr i [] {} (fun u _ h2 _ => h u (by simpa using h2))]

theorem defer_zero (V : Count) (i : Bits) : (markAt V i).defer 0 = markAt V i := by
  simp [Marks.defer]; rfl

theorem sim_empty {n q f : Nat} (hr : q + f ≤ n) (hf : 1 ≤ f) :
    Sim n (.empty q f) [] (fun _ => 0) (fun _ => 0) where
  len := rfl
  digests := by simp
  room := hr
  fresh := hf
  entry := by simp [State.empty]
  nonempty := by simp [State.empty]
  sorted := by simp [State.empty]
  marks := by
    intro i _
    rw [defer_zero]
    have := dyadic_laminar (fun _ => 0) i
    have z : ∀ (s v : Bits), pathSum (fun _ => 0) v s = 0 := by
      intro s; induction s with
      | nil => intro v; rfl
      | cons b s ih => intro v; simp [pathSum, ih]
    rw [z] at this
    have a : (markAt (fun _ => 0) i).ends = 0 := by omega
    have b : (markAt (fun _ => 0) i).inside = 0 := by omega
    show ({} : Marks) = markAt (fun _ => 0) i
    have : markAt (fun _ => 0) i =
      ⟨0, (markAt (fun _ => 0) i).ends, (markAt (fun _ => 0) i).inside, 0⟩ := rfl
    rw [this, a, b]
  covered := by
    have z : ∀ (g : Count) (_ : ∀ v, g v = 0) (k : Nat) (v : Bits),
        need (fun _ => 0) g k v = 0 := by
      intro g hg k
      induction k with
      | zero => exact hg
      | succ k ih => intro v; simp [need, ih]
    exact z _ (fun v => by
      simp only [Nat.add_zero]; exact z _ (fun v => by simp [demand]) _ v) _ _

theorem take_len {h : Bits} {n q : Nat} (hh : h.length = n) (hq : q ≤ n) :
    (h.take q).length = q := by simp; omega

theorem take_add_prefix {h : Bits} {q m : Nat} (hm : q ≤ m) :
    h.take m = h.take q ++ (h.drop q).take (m - q) := by
  rw [← List.take_append_drop q (h.take m)]
  congr 1
  · rw [List.take_take]; congr 1; omega
  · rw [List.drop_take]

/-- Raising or lowering the demand at quotient level carries over to the root. -/
theorem covered_of_le {n q : Nat} {V V' D D' : Count} {L L' : List Bits}
    (hV : ∀ u, u.length < q → V' u = V u)
    (h : ∀ i, i.length = q → need V' (demand V' L') (n - q) i + D' i ≤
      need V (demand V L) (n - q) i + D i)
    (c : need V (fun i => need V (demand V L) (n - q) i + D i) q [] = 0) :
    need V' (fun i => need V' (demand V' L') (n - q) i + D' i) q [] = 0 := by
  have := need_levels q [] (fun u _ h2 => hV u (by simpa using h2))
    (fun u hu => h u (by simpa using hu))
  omega

/-- Quotients other than that of `h` are not affected by changes along `h`. -/
theorem need_other {V V' g g' : Count} {h i : Bits} {q : Nat}
    (hV : ∀ u, ¬ u <+: h → V' u = V u) (hg : ∀ u, ¬ u <+: h → g' u = g u)
    (hi : i.length = q) (ne : i ≠ h.take q) (k : Nat) : need V' g' k i = need V g k i := by
  have off : ∀ s, ¬ (i ++ s) <+: h := by
    intro s hp
    have := List.prefix_iff_eq_take.mp ((List.prefix_append i s).trans hp)
    rw [hi] at this
    exact ne this
  exact need_local k i (fun s => hV _ (off s)) (fun s => hg _ (off s))

/-! ### Insert -/

theorem count_insertEntry (p x : Bits) (es : List Bits) :
    (insertEntry p es).count x = es.count x + if x = p then 1 else 0 := by
  induction es with
  | nil =>
    by_cases e : x = p
    · subst e; simp [insertEntry]
    · have : p ≠ x := fun h => e h.symm
      simp [insertEntry, e, this]
  | cons e es ih =>
    simp only [insertEntry]
    split
    · simp only [List.count_cons, beq_iff_eq, eq_comm (a := p)]
    · simp only [List.count_cons, ih]; omega

theorem mem_insertEntry {p x : Bits} {es : List Bits} :
    x ∈ insertEntry p es ↔ x = p ∨ x ∈ es := by
  induction es with
  | nil => simp [insertEntry]
  | cons e es ih =>
    simp only [insertEntry]
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem sorted_insertEntry (p : Bits) (es : List Bits)
    (h : es.Pairwise fun a b => b.length ≤ a.length) :
    (insertEntry p es).Pairwise fun a b => b.length ≤ a.length := by
  induction es with
  | nil => simp [insertEntry]
  | cons e es ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [insertEntry]
    split
    · rename_i hb
      have : e.length ≤ p.length := by
        simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hb
        omega
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact this
      · exact Nat.le_trans (h1 x hx) this
    · rename_i hb
      have : p.length ≤ e.length := by
        simp only [before, Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
        omega
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h2⟩
      rcases mem_insertEntry.mp hx with rfl | hx
      · exact this
      · exact h1 x hx

theorem insert_refines {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {h : Bits} (hh : h.length = n) :
    ∃ V', Sim n (S.insert h) (h :: L) V' D := by
  have hr := s.room; have hf := s.fresh
  let t := h.take (S.q + S.f)
  let p := (h.drop S.q).take S.f
  have ht : t = h.take S.q ++ p := by
    show h.take (S.q + S.f) = _
    rw [take_add_prefix (q := S.q) (by omega)]; simp [p]
  have tl : t.length = S.q + S.f := by simp [t]; omega
  have hp : p ≠ [] := by
    intro e; have := congrArg List.length ht; rw [e, tl] at this; simp at this; omega
  let V' : Count := fun u => V u + if u = t then 1 else 0
  have at_t : V' t = V t + 1 := by simp [V']
  have other : ∀ u, u ≠ t → V' u = V u := fun u hu => by simp [V', hu]
  have low : ∀ u, u.length ≤ S.q → V' u = V u := fun u hu =>
    other u (fun e => by rw [e, tl] at hu; omega)
  have hiq := take_len hh (show S.q ≤ n by omega)
  refine ⟨V', ⟨by simp [State.insert, s.len], ?_, hr, hf, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hh
    · exact s.digests x hx
  · intro i hi x hx
    simp only [State.insert, State.set]
    split
    · rename_i e
      subst e
      simp only [count_insertEntry, s.entry _ hi x hx, V', ht]
      congr 1
      simp [p]
    · rename_i e
      rw [s.entry i hi x hx, other]
      rw [ht]
      intro e'
      exact e (List.append_inj_left e' (hi.trans hiq.symm))
  · intro i hi
    simp only [State.insert, State.set]
    split
    · rename_i e
      subst e
      intro hm
      rcases mem_insertEntry.mp hm with hm | hm
      · exact hp hm.symm
      · exact s.nonempty _ hi hm
    · exact s.nonempty i hi
  · intro i hi
    simp only [State.insert, State.set]
    split
    · rename_i e; subst e; exact sorted_insertEntry _ _ (s.sorted _ hi)
    · exact s.sorted i hi
  · intro i hi
    have hi : i.length = S.q := hi
    have m := markAt_congr (V := V) (V' := V') (low i (by omega)) (fun u hu => low u (by omega))
    rw [m, ← s.marks i hi]
    simp only [State.insert, State.set]
    split
    · rename_i e; subst e; rfl
    · rfl
  · refine covered_of_le (q := S.q) (fun u hu => low u (by omega)) ?_ s.covered
    intro i hi
    have hi : i.length = S.q := hi
    refine Nat.add_le_add_right ?_ _
    by_cases e : i = h.take S.q
    · subst e
      have := need_insert (L := L) (show S.q + S.f ≤ h.length by omega) at_t other
        (n - S.q) S.q (by omega)
      rwa [ite_eq_right (by omega), Nat.add_zero] at this
    · refine Nat.le_of_eq (need_other (h := h) ?_ ?_ hi e _)
      · exact fun u hu => other u (take_prefix_ne hu _)
      · intro u hu
        have : h ≠ u := fun e => hu (e ▸ List.prefix_refl _)
        simp [demand, other u (take_prefix_ne hu _), this]

/-! ### Remove -/

theorem prefix_iff {p s : Bits} : p.isPrefixOf s = true ↔ p <+: s := List.isPrefixOf_iff_prefix

/-- What the entries of a run say about tokens covering `h`. -/
theorem entry_none {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {h : Bits} (hh : h.length = n) {l : Nat}
    (no : ∀ p ∈ (S.run (h.take S.q)).entries, p <+: h.drop S.q → p.length ≤ l) :
    ∀ m, S.q + l < m → S.q < m → m ≤ h.length → V (h.take m) = 0 := by
  intro m h1 h2 h3
  have hr := s.room
  have hiq := take_len hh (show S.q ≤ n by omega)
  have tl : ((h.drop S.q).take (m - S.q)).length = m - S.q := by simp; omega
  rw [take_add_prefix (q := S.q) (by omega), ← s.entry _ hiq _ (by
    intro e; rw [e] at tl; simp at tl; omega)]
  apply List.count_eq_zero_of_not_mem
  intro hm
  have := no _ hm (List.take_prefix _ _)
  omega

theorem first_is_longest {es : List Bits} {s e : Bits}
    (h : es.Pairwise fun a b => b.length ≤ a.length)
    (hf : es.find? (fun p => p.isPrefixOf s) = some e) :
    e ∈ es ∧ e <+: s ∧ ∀ p ∈ es, p <+: s → p.length ≤ e.length := by
  refine ⟨List.mem_of_find?_eq_some hf, prefix_iff.mp (by simpa using List.find?_some hf), ?_⟩
  induction es with
  | nil => simp at hf
  | cons a es ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rw [List.find?_cons] at hf
    intro p hp hps
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_refl _
      · exact h1 p hp
    · rename_i ha
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [prefix_iff.mpr hps] at ha; exact absurd ha (by simp)
      · exact ih h2 hf p hp hps

/-- Deletes given up at a quotient plus live digests that only voids cover never
exceed the voids there. -/
theorem void_supply {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {i : Bits} (hi : i.length = S.q) :
    need V (demand V L) (n - S.q) i + D i ≤ (markAt V i).ends + (markAt V i).inside := by
  have := demand_le_path V (fun i => need V (demand V L) (n - S.q) i + D i) [] i
  rw [hi, s.covered] at this
  rw [dyadic_laminar]; simpa using this

theorem need_pos_of_uncovered {n q : Nat} {V : Count} {L : List Bits} {h : Bits}
    (hh : h.length = n) (hq : q ≤ n) (mem : h ∈ L)
    (none : ∀ m, q ≤ m → m ≤ h.length → V (h.take m) = 0) :
    0 < need V (demand V L) (n - q) (h.take q) := by
  have := need_erase_below mem q none (n - q) q (by omega) (Nat.le_refl _)
  omega

theorem remove_refines {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {h : Bits} (mem : h ∈ L) :
    ∃ S' V' D', S.remove h = some S' ∧ Sim n S' (L.erase h) V' D' := by
  have hh := s.digests h mem
  have hr := s.room
  have hiq := take_len hh (show S.q ≤ n by omega)
  have lp : 0 < L.length := List.length_pos_of_mem mem
  have dig : ∀ x ∈ L.erase h, x.length = n := fun x hx => s.digests x (List.mem_of_mem_erase hx)
  -- The state after replacing the run, whether or not the filter became empty.
  have fin : ∀ (r : Run) (V' D' : Count),
      Sim n (S.put h r) (L.erase h) V' D' →
      ∃ V' D', Sim n (if S.len = 1 then State.empty S.q S.f else S.put h r)
        (L.erase h) V' D' := by
    intro r V' D' sim
    split
    · rename_i e
      have : L.erase h = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_erase_of_mem mem, ← s.len, e]
      rw [this]
      exact ⟨_, _, sim_empty hr s.fresh⟩
    · exact ⟨V', D', sim⟩
  have ln : S.len - 1 = (L.erase h).length := by rw [List.length_erase_of_mem mem, s.len]
  have offD : ∀ {V' : Count} {t : Bits}, t <+: h → (∀ u, u ≠ t → V' u = V u) →
      ∀ u, ¬ u <+: h → demand V' (L.erase h) u = demand V L u := by
    intro V' t ht other u hu
    have : u ≠ h := fun e => hu (e ▸ List.prefix_refl _)
    simp [demand, other u (fun e => hu (e ▸ ht)), List.count_erase_of_ne this]
  simp only [State.remove]
  rw [ite_eq_right (by rw [s.len]; omega)]
  cases hf : (S.run (h.take S.q)).entries.find? (fun p => p.isPrefixOf (h.drop S.q)) with
  | some e =>
    -- The first matching entry is the longest token covering `h`.
    have ⟨he, hpre, hmax⟩ := first_is_longest (s.sorted _ hiq) hf
    have ene : e ≠ [] := fun x => s.nonempty _ hiq (x ▸ he)
    have elen : 0 < e.length := List.length_pos_iff.mpr ene
    have el : e.length ≤ (h.drop S.q).length := hpre.length_le
    have ht : h.take (S.q + e.length) = h.take S.q ++ e := by
      rw [take_add_prefix (q := S.q) (by omega)]
      rw [List.prefix_iff_eq_take.mp hpre]; simp
    let t := h.take S.q ++ e
    let V' : Count := fun u => if u = t then V u - 1 else V u
    have other : ∀ u, u ≠ t → V' u = V u := fun u hu => by simp [V', hu]
    have tl : t.length = S.q + e.length := by simp only [t, List.length_append, hiq]
    have low : ∀ u, u.length ≤ S.q → V' u = V u := fun u hu =>
      other u (fun x => by rw [x, tl] at hu; omega)
    have pos : 0 < V t := by
      rw [← s.entry _ hiq e ene]; exact List.count_pos_iff.mpr he
    have tp : t <+: h := by show h.take S.q ++ e <+: h; rw [← ht]; exact List.take_prefix _ _
    suffices sim : Sim n (S.put h { S.run (h.take S.q) with
        entries := (S.run (h.take S.q)).entries.erase e }) (L.erase h) V' D by
      obtain ⟨V', D', sim⟩ := fin _ _ _ sim
      exact ⟨_, V', D', rfl, sim⟩
    refine ⟨ln, dig, hr, s.fresh, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi x hx
      simp only [State.put, State.set]
      split
      · rename_i ei
        subst ei
        by_cases ex : x = e
        · subst ex
          simp only [List.count_erase_self, s.entry _ hi _ hx, V', t, ite_true]
        · rw [List.count_erase_of_ne ex, s.entry _ hi x hx, other]
          exact fun y => ex (List.append_cancel_left y)
      · rename_i ei
        rw [s.entry i hi x hx, other]
        exact fun y => ei (List.append_inj_left y (hi.trans hiq.symm))
    · intro i hi
      simp only [State.put, State.set]
      split
      · rename_i ei; subst ei
        exact fun x => s.nonempty _ hi (List.mem_of_mem_erase x)
      · exact s.nonempty i hi
    · intro i hi
      simp only [State.put, State.set]
      split
      · rename_i ei; subst ei
        exact (s.sorted _ hi).sublist List.erase_sublist
      · exact s.sorted i hi
    · intro i hi
      have hi : i.length = S.q := hi
      rw [markAt_congr (V := V) (V' := V') (low i (by omega)) (fun u hu => low u (by omega)),
        ← s.marks i hi]
      simp only [State.put, State.set]
      split
      · rename_i ei; subst ei; rfl
      · rfl
    · refine covered_of_le (q := S.q) (fun u hu => low u (by omega)) ?_ s.covered
      intro i hi
      have hi : i.length = S.q := hi
      refine Nat.add_le_add_right (Nat.le_of_eq ?_) _
      by_cases ei : i = h.take S.q
      · subst ei
        have ht' : t = h.take (S.q + e.length) := ht.symm
        refine need_erase_longest mem (n := S.q + e.length) (by simp at el; omega)
          (by rw [← ht']; exact pos) ?_ (by rw [← ht']; simp [V']) (by rw [← ht']; exact other)
          (n - S.q) S.q (by omega) (by omega)
        intro m h1 h2
        exact entry_none s hh hmax m h1 (by omega) h2
      · exact need_other (fun u hu => other u (fun x => hu (x ▸ tp))) (offD tp other) hi ei _
  | none =>
    -- Only voids can cover `h`.
    have none : ∀ m, S.q < m → m ≤ h.length → V (h.take m) = 0 := by
      intro m h1 h2
      refine entry_none s hh (l := 0) ?_ m (by omega) h1 h2
      intro p hp hps
      have := List.find?_eq_none.mp hf p hp
      exact absurd (prefix_iff.mpr hps) this
    have hm := s.marks _ hiq
    have sup := void_supply s hiq
    have tp : h.take S.q <+: h := List.take_prefix _ _
    by_cases hs : 0 < V (h.take S.q)
    · -- A single is exact: remove its token.
      let V' : Count := fun u => if u = h.take S.q then V u - 1 else V u
      have other : ∀ u, u ≠ h.take S.q → V' u = V u := fun u hu => by simp [V', hu]
      have at_t : V' (h.take S.q) = V (h.take S.q) - 1 := by simp [V']
      have low : ∀ u, u.length < S.q → V' u = V u := fun u hu =>
        other u (fun x => by rw [x, hiq] at hu; omega)
      have up : ∀ i, i.length = S.q → ∀ p, p ≠ [] → V' (i ++ p) = V (i ++ p) := by
        intro i hi p hp
        refine other _ (fun x => hp ?_)
        have := congrArg List.length x
        rw [List.length_append, hi, hiq] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      have mk : markAt V' (h.take S.q) =
          { markAt V (h.take S.q) with singles := (markAt V (h.take S.q)).singles - 1 } := by
        have := down_congr (V := V) (V' := V') (h.take S.q) [] {}
          (fun u _ h2 _ => low u (by simpa [hiq] using h2))
        simp only [markAt, marksOf, this, at_t]
      have cons := singles_consume (m := markAt V (h.take S.q)) hs (D (h.take S.q))
      rw [← hm] at cons
      rw [cons]
      simp only [Option.map_some, Option.some.injEq]
      suffices sim : Sim n (S.put h { S.run (h.take S.q) with
          marks := (markAt V' (h.take S.q)).defer (D (h.take S.q)) }) (L.erase h) V' D by
        rw [mk] at sim
        obtain ⟨V', D', sim⟩ := fin _ _ _ sim
        exact ⟨_, V', D', rfl, sim⟩
      refine ⟨ln, dig, hr, s.fresh, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi x hx
        rw [up i hi x hx, ← s.entry i hi x hx]
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; rfl
        · rfl
      · intro i hi
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; exact s.nonempty _ hi
        · exact s.nonempty i hi
      · intro i hi
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; exact s.sorted _ hi
        · exact s.sorted i hi
      · intro i hi
        have hi : i.length = S.q := hi
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; rfl
        · rename_i ei
          rw [markAt_congr (V := V) (V' := V') (other i ei) (fun u hu => low u (by omega))]
          exact s.marks i hi
      · refine covered_of_le (q := S.q) low ?_ s.covered
        intro i hi
        have hi : i.length = S.q := hi
        refine Nat.add_le_add_right (Nat.le_of_eq ?_) _
        by_cases ei : i = h.take S.q
        · subst ei
          exact need_erase_longest mem (by omega) hs none at_t other
            (n - S.q) S.q (by omega) (Nat.le_refl _)
        · exact need_other (fun u hu => other u (fun x => hu (x ▸ tp))) (offD tp other) hi ei _
    · -- Give up one of the voids covering the quotient; decide later which.
      have h0 : V (h.take S.q) = 0 := by omega
      have none' : ∀ m, S.q ≤ m → m ≤ h.length → V (h.take m) = 0 := by
        intro m h1 h2
        by_cases e : m = S.q
        · rw [e, h0]
        · exact none m (by omega) h2
      have pos := need_pos_of_uncovered hh (by omega) mem none'
      have drop := need_erase_below mem S.q none' (n - S.q) S.q (by omega) (Nat.le_refl _)
      let D' : Count := fun u => if u = h.take S.q then D u + 1 else D u
      have cons := defer_consume (m := markAt V (h.take S.q)) h0
        (d := D (h.take S.q)) (by omega)
      rw [← hm] at cons
      rw [cons]
      simp only [Option.map_some, Option.some.injEq]
      suffices sim : Sim n (S.put h { S.run (h.take S.q) with
          marks := (markAt V (h.take S.q)).defer (D (h.take S.q) + 1) }) (L.erase h) V D' by
        obtain ⟨V', D', sim⟩ := fin _ _ _ sim
        exact ⟨_, V', D', rfl, sim⟩
      refine ⟨ln, dig, hr, s.fresh, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi x hx
        rw [← s.entry i hi x hx]
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; rfl
        · rfl
      · intro i hi
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; exact s.nonempty _ hi
        · exact s.nonempty i hi
      · intro i hi
        simp only [State.put, State.set]
        split
        · rename_i ei; subst ei; exact s.sorted _ hi
        · exact s.sorted i hi
      · intro i hi
        have hi : i.length = S.q := hi
        simp only [State.put, State.set, D']
        split
        · rename_i ei; subst ei; rfl
        · exact s.marks i hi
      · refine covered_of_le (q := S.q) (fun _ _ => rfl) ?_ s.covered
        intro i hi
        have hi : i.length = S.q := hi
        by_cases ei : i = h.take S.q
        · subst ei; simp only [D', ite_true]; omega
        · simp only [D', ei, ite_false]
          exact Nat.add_le_add_right (Nat.le_of_eq
            (need_other (fun _ _ => rfl) (offD tp (fun _ _ => rfl)) hi ei _)) _

/-! ### Query -/

theorem query_iff {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {h : Bits} (hh : h.length = n) :
    S.query h = true ↔ (∃ m, S.q ≤ m ∧ m ≤ n ∧ 0 < V (h.take m)) ∨
      D (h.take S.q) < pathSum V [] (h.take S.q) := by
  have hr := s.room
  have hiq := take_len hh (show S.q ≤ n by omega)
  simp only [State.query, Bool.or_eq_true, List.any_eq_true, prefix_iff, s.marks _ hiq,
    defer_live, dyadic_laminar]
  constructor
  · rintro (⟨p, hp, hpre⟩ | h0 | h1)
    · left
      have pne : p ≠ [] := fun x => s.nonempty _ hiq (x ▸ hp)
      have pl : p.length ≤ (h.drop S.q).length := hpre.length_le
      simp only [List.length_drop] at pl
      refine ⟨S.q + p.length, by omega, by omega, ?_⟩
      rw [take_add_prefix (q := S.q) (by omega), Nat.add_sub_cancel_left,
        ← List.prefix_iff_eq_take.mp hpre, ← s.entry _ hiq p pne]
      exact List.count_pos_iff.mpr hp
    · exact .inl ⟨S.q, Nat.le_refl _, by omega, h0⟩
    · exact .inr h1
  · rintro (⟨m, h1, h2, h3⟩ | h1)
    · by_cases e : m = S.q
      · subst e; exact .inr (.inl h3)
      · left
        have tl : ((h.drop S.q).take (m - S.q)).length = m - S.q := by simp; omega
        rw [take_add_prefix (q := S.q) h1, ← s.entry _ hiq _ (by
          intro x; rw [x] at tl; simp at tl; omega)] at h3
        exact ⟨_, List.count_pos_iff.mp h3, List.take_prefix _ _⟩
    · exact .inr (.inr h1)

theorem live_query {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {h : Bits} (mem : h ∈ L) : S.query h = true := by
  have hh := s.digests h mem
  have hr := s.room
  have hiq := take_len hh (show S.q ≤ n by omega)
  rw [query_iff s hh]
  by_cases e : ∃ m, S.q ≤ m ∧ m ≤ n ∧ 0 < V (h.take m)
  · exact .inl e
  · right
    have none : ∀ m, S.q ≤ m → m ≤ h.length → V (h.take m) = 0 := by
      intro m h1 h2
      have : ¬ 0 < V (h.take m) := fun x => e ⟨m, h1, by omega, x⟩
      omega
    have := need_pos_of_uncovered hh (by omega) mem none
    have := void_supply s hiq
    rw [dyadic_laminar] at this
    omega

/-! ### Doubling -/

theorem lookup_map (l : List Bits) (f : Bits → Marks) {i : Bits} (hi : i ∈ l) :
    lookup (l.map fun i => (i, f i)) i = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    simp only [lookup, List.map_cons, List.find?_cons]
    by_cases e : a = i
    · simp [e]
    · have : (a == i) = false := by simpa using e
      rw [this]
      rcases List.mem_cons.mp hi with rfl | hi
      · exact absurd rfl e
      · exact ih hi

/-- Removing the settled deletes from supply and demand alike. -/
theorem settled_need (V D a : Count) (q k : Nat) (v : Bits) (h : v.length + k = q) :
    need (settled V D q) a k v + need V D k v = need V (fun i => a i + D i) k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h0 := ih (v ++ [false]) (by simp; omega)
    have h1 := ih (v ++ [true]) (by simp; omega)
    have sv : settled V D q v =
        V v - (need V D k (v ++ [false]) + need V D k (v ++ [true])) := by
      simp only [settled]
      rw [ite_eq_left (by omega), show q - v.length - 1 = k by omega]
    simp only [need, sv]; omega

theorem count_child (d : Bool) {p : Bits} (hp : p ≠ []) (es : List Bits) :
    (es.filterMap (childEntry d)).count p = es.count (d :: p) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filterMap_cons, List.count_cons]
    match e with
    | [] => simp [childEntry, ih]
    | [b] =>
      have : ([b] == d :: p) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, List.cons.injEq, not_and]
        exact fun _ x => hp x.symm
      simp [childEntry, ih, this]
    | b :: c :: t =>
      simp only [childEntry]
      by_cases e : b = d
      · subst e; simp [List.count_cons, ih]
      · have : (b :: c :: t == d :: p) = false := by simp [e]
        simp [e, ih, this]

/-- Every deferred delete finds a void to consume. -/
theorem no_pending {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) : pending V D S.q [] = 0 := by
  have := need_levels (V := V) (V' := V) (g' := D)
    (g := fun i => need V (demand V L) (n - S.q) i + D i) S.q []
    (fun _ _ _ => rfl) (fun u _ => Nat.le_add_left _ _)
  have c := s.covered
  show need V D S.q [] = 0
  omega

/-- Tokens left after a doubling and what the new state knows about them. -/
theorem double_refines {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {f : Nat} (hf : 1 ≤ f) (room : S.q + 1 + f ≤ n) :
    Sim n (S.double f) L (settled V D S.q) (fun _ => 0) := by
  have pend := no_pending s
  have hiV : ∀ u, S.q ≤ u.length → settled V D S.q u = V u := by
    intro u hu; simp only [settled]; rw [ite_eq_right (by omega)]
  have clean : cleanUp ((leaves S.q []).map fun i => (i, (S.run i).marks)) =
      ((leaves S.q []).map fun i => (i, markAt (settled V D S.q) i), 0) := by
    rw [← cleanup_exact V D S.q pend]
    congr 1
    apply List.map_congr_left
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_leaves.mp hi
    rw [s.marks _ (by simpa using ht)]
  -- Every new quotient is an old one plus a bit.
  have splitQ : ∀ j : Bits, j.length = S.q + 1 →
      ∃ i d, j = i ++ [d] ∧ i.length = S.q := by
    intro j hj
    have ne : j ≠ [] := by intro e; rw [e] at hj; simp at hj
    exact ⟨j.dropLast, j.getLast ne, (List.dropLast_concat_getLast ne).symm, by simp [hj]⟩
  refine ⟨s.len, s.digests, room, hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj p hp
    obtain ⟨i, d, rfl, hi⟩ := splitQ j hj
    simp only [State.double, List.dropLast_concat, odd_snoc, count_child d hp]
    rw [s.entry i hi _ (by simp), hiV _ (by simp; omega)]
    simp
  · intro j hj hm
    simp only [State.double, List.mem_filterMap] at hm
    obtain ⟨e, _, he⟩ := hm
    match e with
    | [] | [_] => simp [childEntry] at he
    | b :: c :: t => simp only [childEntry] at he; split at he <;> simp at he
  · intro j hj
    obtain ⟨i, d, rfl, hi⟩ := splitQ j hj
    simp only [State.double, List.dropLast_concat, odd_snoc]
    refine (s.sorted i hi).filterMap _ ?_
    intro a a' haa b hb b' hb'
    have len : ∀ {x y : Bits}, childEntry d x = some y → x.length = y.length + 1 := by
      intro x y h
      match x with
      | [] | [_] => simp [childEntry] at h
      | b :: c :: t =>
        simp only [childEntry] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; simp
        · simp at h
    have := len hb; have := len hb'
    omega
  · intro j hj
    obtain ⟨i, d, rfl, hi⟩ := splitQ j hj
    simp only [State.double, List.dropLast_concat, odd_snoc, clean]
    rw [lookup_map _ _ (mem_leaves.mpr ⟨i, hi, by simp⟩), defer_zero, void_double_cover,
      s.entry i hi _ (by simp), hiV _ (by simp; omega)]
  · have c := s.covered
    rw [← settled_need V D _ S.q S.q [] (by simp)] at c
    have e : need (settled V D S.q) (need V (demand V L) (n - S.q)) S.q [] = 0 := by omega
    have lvl : need (settled V D S.q) (need (settled V D S.q) (demand (settled V D S.q) L)
        (n - S.q)) S.q [] = 0 := by
      have := need_levels (V := settled V D S.q) (V' := settled V D S.q)
        (g' := need (settled V D S.q) (demand (settled V D S.q) L) (n - S.q))
        (g := need V (demand V L) (n - S.q)) S.q [] (fun _ _ _ => rfl) (by
          intro u hu
          simp only [List.length_nil, Nat.zero_add] at hu
          refine need_levels _ u (fun x h1 _ => hiV x (by omega)) (fun x hx => ?_)
          simp only [demand]; rw [hiV x (by omega)]; exact Nat.le_refl _)
      omega
    have hr := s.room
    rw [need_compose, show n - S.q + S.q = n - (S.q + 1) + (S.q + 1) by omega,
      ← need_compose] at lvl
    exact lvl

/-- Settling without growing, as before an insert is refused: the same tokens are
left as after a doubling, and nothing is deferred any more. -/
theorem clean_refines {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) : Sim n S.clean L (settled V D S.q) (fun _ => 0) := by
  have hiV : ∀ u, S.q ≤ u.length → settled V D S.q u = V u := by
    intro u hu; simp only [settled]; rw [ite_eq_right (by omega)]
  have clean : cleanUp ((leaves S.q []).map fun i => (i, (S.run i).marks)) =
      ((leaves S.q []).map fun i => (i, markAt (settled V D S.q) i), 0) := by
    rw [← cleanup_exact V D S.q (no_pending s)]
    congr 1
    apply List.map_congr_left
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_leaves.mp hi
    rw [s.marks _ (by simpa using ht)]
  refine ⟨s.len, s.digests, s.room, s.fresh, ?_, s.nonempty, s.sorted, ?_, ?_⟩
  · intro i hi p hp
    have hi : i.length = S.q := hi
    rw [hiV _ (by simp; omega)]
    exact s.entry i hi p hp
  · intro i hi
    have hi : i.length = S.q := hi
    simp only [State.clean, clean]
    rw [lookup_map _ _ (mem_leaves.mpr ⟨i, hi, by simp⟩), defer_zero]
  · have c := s.covered
    rw [← settled_need V D _ S.q S.q [] (by simp)] at c
    have e : need (settled V D S.q) (need V (demand V L) (n - S.q)) S.q [] = 0 := by omega
    have := need_levels (V := settled V D S.q) (V' := settled V D S.q)
      (g' := fun i => need (settled V D S.q) (demand (settled V D S.q) L) (n - S.q) i + 0)
      (g := need V (demand V L) (n - S.q)) S.q [] (fun _ _ _ => rfl) (by
        intro u hu
        simp only [List.length_nil, Nat.zero_add] at hu
        refine need_levels _ u (fun x h1 _ => hiV x (by omega)) (fun x hx => ?_)
        simp only [demand]; rw [hiV x (by omega)]; exact Nat.le_refl _)
    show need (settled V D S.q) (fun i =>
      need (settled V D S.q) (demand (settled V D S.q) L) (n - S.q) i + 0) S.q [] = 0
    omega

/-- Settling right after a delete, when nothing else was deferred, is a delete that
does all its work at once. It leaves nothing to settle. -/
theorem remove_clean_refines {n : Nat} {S : State} {L : List Bits} {V : Count}
    (s : Sim n S L V (fun _ => 0)) {h : Bits} (mem : h ∈ L) :
    ∃ S' V', (S.remove h).map State.clean = some S' ∧
      Sim n S' (L.erase h) V' (fun _ => 0) := by
  obtain ⟨S1, V1, D1, e, s1⟩ := remove_refines s mem
  exact ⟨S1.clean, _, by simp [e], clean_refines s1⟩

theorem settled_none (V : Count) (q : Nat) : settled V (fun _ => 0) q = V := by
  have z : ∀ (k : Nat) (v : Bits), need V (fun _ => 0) k v = 0 := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; simp [need, ih]
  funext v
  simp [settled, pending, z]

theorem query_exact_iff {n : Nat} {S : State} {L : List Bits} {V : Count}
    (s : Sim n S L V (fun _ => 0)) {h : Bits} (hh : h.length = n) :
    S.query h = true ↔ ∃ m, m ≤ n ∧ 0 < V (h.take m) := by
  have hr := s.room
  rw [query_iff s hh]
  have ps : ∀ (s v : Bits), 0 < pathSum V v s ↔ ∃ m, m < s.length ∧ 0 < V (v ++ s.take m) := by
    intro s
    induction s with
    | nil => intro v; simp [pathSum]
    | cons b s ih =>
      intro v
      simp only [pathSum, List.length_cons]
      constructor
      · intro hp
        by_cases h0 : 0 < V v
        · exact ⟨0, by omega, by simpa using h0⟩
        · obtain ⟨m, h1, h2⟩ := (ih (v ++ [b])).mp (by omega)
          exact ⟨m + 1, by omega, by simpa using h2⟩
      · rintro ⟨m, h1, h2⟩
        match m with
        | 0 => simp at h2; omega
        | m + 1 =>
          have := (ih (v ++ [b])).mpr ⟨m, by omega, by simpa using h2⟩
          omega
  constructor
  · rintro (⟨m, _, h2, h3⟩ | h1)
    · exact ⟨m, h2, h3⟩
    · obtain ⟨m, h1, h2⟩ := (ps _ _).mp h1
      simp only [List.length_take, List.nil_append, List.take_take] at h1 h2
      exact ⟨min m S.q, by omega, h2⟩
  · rintro ⟨m, h1, h2⟩
    by_cases e : S.q ≤ m
    · exact .inl ⟨m, e, h1, h2⟩
    · right
      refine (ps _ _).mpr ⟨m, by simp; omega, ?_⟩
      simp only [List.nil_append, List.take_take]
      rwa [Nat.min_eq_left (by omega)]

/-- Without deferred deletes, a doubling changes no answer at all, not even a
false positive. -/
theorem no_delete_grow_query_iff {n : Nat} {S : State} {L : List Bits} {V : Count}
    (s : Sim n S L V (fun _ => 0)) {f : Nat} (hf : 1 ≤ f) (room : S.q + 1 + f ≤ n)
    {h : Bits} (hh : h.length = n) : (S.double f).query h = S.query h := by
  have s' := double_refines s hf room
  rw [settled_none] at s'
  rw [Bool.eq_iff_iff, query_exact_iff s' hh, query_exact_iff s hh]

/-- Any state that holds what settling leaves answers positive only where the state
before did. -/
theorem settled_query_le {n : Nat} {S S' : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) (s' : Sim n S' L (settled V D S.q) (fun _ => 0))
    {h : Bits} (hh : h.length = n) (pos : S'.query h = true) : S.query h = true := by
  have hr := s.room
  have hiq := take_len hh (show S.q ≤ n by omega)
  obtain ⟨m, h1, h2⟩ := (query_exact_iff s' hh).mp pos
  rw [query_iff s hh]
  by_cases e : S.q ≤ m
  · left
    refine ⟨m, e, h1, ?_⟩
    have := settled_le V D S.q (h.take m)
    omega
  · right
    have pend := no_pending s
    have p := settled_path V D S.q [] (h.take S.q) (by simpa using hiq)
    rw [hiq, pend] at p
    have : 0 < pathSum (settled V D S.q) [] (h.take S.q) := by
      have g : ∀ (s v : Bits) (m : Nat), m < s.length →
          settled V D S.q (v ++ s.take m) ≤ pathSum (settled V D S.q) v s := by
        intro s
        induction s with
        | nil => intro v m hm; simp at hm
        | cons b s ih =>
          intro v m hm
          match m with
          | 0 => simp [pathSum]
          | m + 1 =>
            have := ih (v ++ [b]) m (by simpa using hm)
            simp only [pathSum, List.take_succ_cons]
            simp only [List.append_assoc, List.singleton_append] at this
            omega
      have := g (h.take S.q) [] m (by omega)
      simp only [List.nil_append, List.take_take] at this
      rw [Nat.min_eq_left (by omega)] at this
      omega
    simp only [List.nil_append] at p
    omega

/-- With deferred deletes, answers can only turn negative on a doubling. -/
theorem double_query_le {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {f : Nat} (hf : 1 ≤ f) (room : S.q + 1 + f ≤ n)
    {h : Bits} (hh : h.length = n) (pos : (S.double f).query h = true) :
    S.query h = true :=
  settled_query_le s (double_refines s hf room) hh pos

/-- The same for settling alone. -/
theorem clean_query_le {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) {h : Bits} (hh : h.length = n) (pos : S.clean.query h = true) :
    S.query h = true :=
  settled_query_le s (clean_refines s) hh pos

/-! ### Traces -/

inductive Step
  | ins (h : Bits)
  | del (h : Bits)
  /-- Intermediate growth: only slot positions change. -/
  | stretch
  /-- Settling deferred deletes, when growing is not possible. -/
  | clean
  /-- End of a period; fresh entries remember `f` bits from now on. -/
  | double (f : Nat)

def State.step (S : State) : Step → Option State
  | .ins h => some (S.insert h)
  | .del h => S.remove h
  | .stretch => some S
  | .clean => some S.clean
  | .double f => some (S.double f)

def live (L : List Bits) : Step → List Bits
  | .ins h => h :: L
  | .del h => L.erase h
  | _ => L

/-- Digests have `n` bits, deletes name live digests, and a doubling leaves room
for fresh entries (`Error::HashBitsExhausted` otherwise). -/
def Legal (n : Nat) (S : State) (L : List Bits) : Step → Prop
  | .ins h => h.length = n
  | .del h => h ∈ L
  | .stretch | .clean => True
  | .double f => 1 ≤ f ∧ S.q + 1 + f ≤ n

/-- A legal history from `(S, L)` to `(S', L')`. -/
inductive Trace (n : Nat) : State → List Bits → State → List Bits → Prop
  | nil (S L) : Trace n S L S L
  | cons {S L op S' S'' L''} : Legal n S L op → S.step op = some S' →
      Trace n S' (live L op) S'' L'' → Trace n S L S'' L''

theorem step_refines {n : Nat} {S : State} {L : List Bits} {V D : Count}
    (s : Sim n S L V D) (op : Step) (legal : Legal n S L op) :
    ∃ S' V' D', S.step op = some S' ∧ Sim n S' (live L op) V' D' := by
  cases op with
  | ins h => obtain ⟨V', s'⟩ := insert_refines s legal; exact ⟨_, V', D, rfl, s'⟩
  | del h => exact remove_refines s legal
  | stretch => exact ⟨S, V, D, rfl, s⟩
  | clean => exact ⟨_, _, _, rfl, clean_refines s⟩
  | double f => exact ⟨_, _, _, rfl, double_refines s legal.1 legal.2⟩

theorem run_trace_refines {n : Nat} {S S' : State} {L L' : List Bits} {V D : Count}
    (s : Sim n S L V D) (t : Trace n S L S' L') : ∃ V' D', Sim n S' L' V' D' := by
  induction t generalizing V D with
  | nil => exact ⟨V, D, s⟩
  | cons legal e _ ih =>
    obtain ⟨S1, V1, D1, e1, s1⟩ := step_refines s _ legal
    rw [e] at e1
    cases e1
    exact ih s1

/-- After any legal history, every live digest still tests positive. -/
theorem query_no_false_negatives {n q f : Nat} (room : q + f ≤ n) (hf : 1 ≤ f)
    {S : State} {L : List Bits} (t : Trace n (.empty q f) [] S L) {h : Bits} (mem : h ∈ L) :
    S.query h = true := by
  obtain ⟨V, D, s⟩ := run_trace_refines (sim_empty room hf) t
  exact live_query s mem

theorem len_matches_live {n q f : Nat} (room : q + f ≤ n) (hf : 1 ≤ f)
    {S : State} {L : List Bits} (t : Trace n (.empty q f) [] S L) : S.len = L.length := by
  obtain ⟨V, D, s⟩ := run_trace_refines (sim_empty room hf) t
  exact s.len

/-- Legal steps never get stuck: a delete of a live digest finds a match. -/
theorem legal_step_succeeds {n q f : Nat} (room : q + f ≤ n) (hf : 1 ≤ f)
    {S : State} {L : List Bits} (t : Trace n (.empty q f) [] S L) (op : Step)
    (legal : Legal n S L op) : (S.step op).isSome = true := by
  obtain ⟨V, D, s⟩ := run_trace_refines (sim_empty room hf) t
  obtain ⟨S', _, _, e, _⟩ := step_refines s op legal
  simp [e]

/-- The hypotheses are satisfiable by a history that exercises voids. -/
theorem trace_example :
    ∃ S L, Trace 4 (.empty 1 1) [] S L ∧ L = [[true, false, true, true]] ∧
      S.query [true, false, false, false] = true ∧ S.query [false, false, true, true] = false := by
  let a := [true, false, true, true]
  let b := [false, false, true, true]
  refine ⟨_, _, .cons (op := .ins a) rfl rfl (.cons (op := .ins b) rfl rfl
    (.cons (op := .double 1) ⟨by decide, by decide⟩ rfl
      (.cons (op := .double 1) ⟨by decide, by decide⟩ rfl
        (.cons (op := .del b) (show b ∈ [b, a] by decide) rfl (.nil _ _))))), ?_, ?_, ?_⟩ <;> decide
end Zeno
