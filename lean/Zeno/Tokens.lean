import Std
/-! P2: prefix tokens, longest-match deletion, and the matching invariant.

Digests and tokens are most-significant-bit-first lists. A token covers every
digest it is a prefix of. The invariant is a *matching*: each live occurrence is
assigned its own covering token. It does not claim that a token still belongs to
the occurrence that created it. -/
namespace Zeno
abbrev Bits := List Bool

def MayContain (T : List Bits) (h : Bits) : Prop := ∃ t ∈ T, t <+: h

instance (T : List Bits) (h : Bits) : Decidable (MayContain T h) :=
  inferInstanceAs (Decidable (∃ t ∈ T, t <+: h))

/-- `T` and `L` can be paired off so that every token covers its digest. -/
def Matched (T L : List Bits) : Prop :=
  ∃ M : List (Bits × Bits),
    (M.map Prod.fst).Perm T ∧ (M.map Prod.snd).Perm L ∧ ∀ p ∈ M, p.1 <+: p.2

theorem matches_prefix (h : Bits) (k : Nat) : h.take k <+: h := List.take_prefix k h

theorem prefix_chain {a b h : Bits} (ha : a <+: h) (hb : b <+: h)
    (hl : a.length ≤ b.length) : a <+: b :=
  List.prefix_of_prefix_length_le ha hb hl

theorem matched_nil : Matched [] [] := ⟨[], .nil, .nil, by simp⟩

theorem Matched.length_eq {T L : List Bits} (m : Matched T L) : T.length = L.length := by
  obtain ⟨M, h1, h2, _⟩ := m
  rw [← h1.length_eq, ← h2.length_eq]; simp

theorem Matched.perm {T T' L L' : List Bits} (m : Matched T L) (ht : T.Perm T')
    (hl : L.Perm L') : Matched T' L' := by
  obtain ⟨M, h1, h2, h3⟩ := m
  exact ⟨M, h1.trans ht, h2.trans hl, h3⟩

theorem insert_extends_matching {T L : List Bits} (m : Matched T L) {t h : Bits}
    (c : t <+: h) : Matched (t :: T) (h :: L) := by
  obtain ⟨M, h1, h2, h3⟩ := m
  refine ⟨(t, h) :: M, h1.cons t, h2.cons h, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact c
  · exact h3 p hp

theorem Matched.no_false_negative {T L : List Bits} (m : Matched T L) {h : Bits}
    (hh : h ∈ L) : MayContain T h := by
  obtain ⟨M, h1, h2, h3⟩ := m
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h2.mem_iff.mpr hh)
  exact ⟨p.1, h1.mem_iff.mp (List.mem_map_of_mem hp), h3 p hp⟩

/-- `b` is a longest token of `T` covering `h`. -/
structure Longest (T : List Bits) (h b : Bits) : Prop where
  mem : b ∈ T
  covers : b <+: h
  max : ∀ t ∈ T, t <+: h → t.length ≤ b.length

/-- Exchange argument: whoever owned the longest token can take over the token
that was assigned to the deleted digest, because that one is a shorter prefix. -/
theorem delete_longest_preserves_matching {T L : List Bits} (m : Matched T L)
    {h b : Bits} (hh : h ∈ L) (lg : Longest T h b) :
    Matched (T.erase b) (L.erase h) := by
  obtain ⟨M, h1, h2, h3⟩ := m
  obtain ⟨⟨a, h'⟩, hp, e⟩ := List.mem_map.mp (h2.mem_iff.mpr hh)
  simp only at e
  subst e
  have pM := List.perm_cons_erase hp
  have ha : a <+: h' := h3 _ hp
  have t1 : (a :: (M.erase (a, h')).map Prod.fst).Perm T :=
    ((pM.map Prod.fst).symm).trans h1
  have l1 : (h' :: (M.erase (a, h')).map Prod.snd).Perm L :=
    ((pM.map Prod.snd).symm).trans h2
  have l2 : ((M.erase (a, h')).map Prod.snd).Perm (L.erase h') := by
    have := l1.erase h'
    simpa using this
  by_cases hab : a = b
  · subst hab
    refine ⟨M.erase (a, h'), ?_, l2, fun p hp' => h3 p (List.mem_of_mem_erase hp')⟩
    have := t1.erase a
    simpa using this
  · have hb : b ∈ (M.erase (a, h')).map Prod.fst := by
      rcases List.mem_cons.mp (t1.mem_iff.mpr lg.mem) with e | hb
      · exact absurd e.symm hab
      · exact hb
    obtain ⟨⟨b', y⟩, hq, e⟩ := List.mem_map.mp hb
    simp only at e
    subst e
    have pM2 := List.perm_cons_erase hq
    have hby : b' <+: y := h3 _ (List.mem_of_mem_erase hq)
    have hay : a <+: y :=
      (prefix_chain ha lg.covers (lg.max a (t1.mem_iff.mp List.mem_cons_self) ha)).trans hby
    refine ⟨(a, y) :: (M.erase (a, h')).erase (b', y), ?_, ?_, ?_⟩
    · have t2 : (a :: b' :: ((M.erase (a, h')).erase (b', y)).map Prod.fst).Perm T :=
        ((pM2.map Prod.fst).symm.cons a).trans t1
      have := t2.erase b'
      rw [List.erase_cons_tail (by simpa using hab)] at this
      simpa using this
    · exact ((pM2.map Prod.snd).symm).trans l2
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hay
      · exact h3 p (List.mem_of_mem_erase (List.mem_of_mem_erase hp'))

/-- Executable choice of a longest covering token. -/
def longest (T : List Bits) (h : Bits) : Option Bits :=
  T.foldl (fun best t =>
    if t <+: h then
      match best with
      | none => some t
      | some b => if b.length < t.length then some t else some b
    else best) none

theorem longest_spec (T : List Bits) (h : Bits) :
    match longest T h with
    | none => ¬ MayContain T h
    | some b => Longest T h b := by
  have key : ∀ (T S : List Bits) (best : Option Bits),
      (match best with
        | none => ¬ MayContain S h
        | some b => Longest S h b) →
      (match T.foldl (fun best t =>
          if t <+: h then
            match best with
            | none => some t
            | some b => if b.length < t.length then some t else some b
          else best) best with
        | none => ¬ MayContain (S ++ T) h
        | some b => Longest (S ++ T) h b) := by
    intro T
    induction T with
    | nil => intro S best hb; simpa using hb
    | cons t T ih =>
      intro S best hb
      rw [List.foldl_cons, show S ++ t :: T = (S ++ [t]) ++ T by simp]
      apply ih
      by_cases ht : t <+: h
      · simp only [ht, ite_true]
        cases best with
        | none =>
          simp only at hb ⊢
          refine ⟨by simp, ht, ?_⟩
          intro s hs hsh
          rcases List.mem_append.mp hs with hs | hs
          · exact absurd ⟨s, hs, hsh⟩ hb
          · simp at hs; simp [hs]
        | some b =>
          simp only at hb ⊢
          by_cases hl : b.length < t.length
          · simp only [hl, ite_true]
            refine ⟨by simp, ht, ?_⟩
            intro s hs hsh
            rcases List.mem_append.mp hs with hs | hs
            · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hb.max s hs hsh) hl)
            · simp at hs; simp [hs]
          · simp only [hl, ite_false]
            refine ⟨by simp [hb.mem], hb.covers, ?_⟩
            intro s hs hsh
            rcases List.mem_append.mp hs with hs | hs
            · exact hb.max s hs hsh
            · simp at hs; subst hs; omega
      · simp only [ht, ite_false]
        cases best with
        | none =>
          simp only at hb ⊢
          rintro ⟨s, hs, hsh⟩
          rcases List.mem_append.mp hs with hs | hs
          · exact hb ⟨s, hs, hsh⟩
          · simp at hs; subst hs; exact ht hsh
        | some b =>
          simp only at hb ⊢
          refine ⟨by simp [hb.mem], hb.covers, ?_⟩
          intro s hs hsh
          rcases List.mem_append.mp hs with hs | hs
          · exact hb.max s hs hsh
          · simp at hs; subst hs; exact absurd hsh ht
  have := key T [] none (by simp [MayContain])
  simpa [longest] using this

inductive Op
  | ins (h : Bits) (bits : Nat)
  | del (h : Bits)
  | grow

def tokenStep (T : List Bits) : Op → List Bits
  | .ins h k => h.take k :: T
  | .del h => match longest T h with
    | some b => T.erase b
    | none => T
  | .grow => T

def liveStep (L : List Bits) : Op → List Bits
  | .ins h _ => h :: L
  | .del h => L.erase h
  | .grow => L

/-- Every delete names a digest that is live at that moment. -/
def ValidTrace : List Bits → List Op → Prop
  | _, [] => True
  | L, op :: ops => (match op with | .del h => h ∈ L | _ => True) ∧ ValidTrace (liveStep L op) ops

theorem step_preserves {T L : List Bits} (m : Matched T L) (op : Op)
    (legal : match op with | .del h => h ∈ L | _ => True) :
    Matched (tokenStep T op) (liveStep L op) := by
  cases op with
  | ins h k => exact insert_extends_matching m (matches_prefix h k)
  | grow => exact m
  | del h =>
    simp only [tokenStep, liveStep] at legal ⊢
    have spec := longest_spec T h
    cases e : longest T h with
    | none => rw [e] at spec; exact absurd (m.no_false_negative legal) spec
    | some b => rw [e] at spec; exact delete_longest_preserves_matching m legal spec

theorem trace_matched {T L : List Bits} (m : Matched T L) (ops : List Op)
    (v : ValidTrace L ops) : Matched (ops.foldl tokenStep T) (ops.foldl liveStep L) := by
  induction ops generalizing T L with
  | nil => exact m
  | cons op ops ih => exact ih (step_preserves m op v.1) v.2

theorem well_formed_trace_no_fn (ops : List Op) (v : ValidTrace [] ops) {h : Bits}
    (hh : h ∈ ops.foldl liveStep []) : MayContain (ops.foldl tokenStep []) h :=
  (trace_matched matched_nil ops v).no_false_negative hh

/-! ### The hypotheses are needed -/

/-- Consuming the *shortest* match loses a live digest. -/
theorem delete_shortest_counterexample :
    let old := [false, true]; let new := [false, false]
    let T := [old.take 1, new.take 2]
    Matched T [old, new] ∧ ¬ MayContain (T.erase (old.take 1)) old := by
  refine ⟨insert_extends_matching (insert_extends_matching matched_nil ?_) ?_, ?_⟩ <;> decide

/-- Deleting a digest that was never inserted can lose a live one. -/
theorem illegal_delete_counterexample :
    let live := [false, true]; let absent := [false, false]
    let T := tokenStep [] (.ins live 1)
    MayContain T absent ∧ ¬ MayContain (tokenStep T (.del absent)) live := by decide

/-- Two copies of one digest survive exactly one delete each. -/
theorem duplicate_example :
    let h := [true, false]
    let T := tokenStep (tokenStep [] (.ins h 2)) (.ins h 2)
    MayContain (tokenStep T (.del h)) h ∧
      ¬ MayContain (tokenStep (tokenStep T (.del h)) (.del h)) h := by decide

end Zeno
