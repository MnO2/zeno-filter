import Zeno.Tokens
/-! Counting form of the matching invariant.

Tokens are given by multiplicity per prefix. `need V g k v` is the number of
digests below `v` that tokens at or below `v` cannot account for, so that shorter
tokens have to cover them. Nothing is lost exactly if the root needs nothing. -/
namespace Zeno

abbrev Count := Bits → Nat

/-- `g` gives the demand of the prefixes `k` levels below `v`. -/
def need (V g : Count) : Nat → Bits → Nat
  | 0, v => g v
  | k + 1, v => need V g k (v ++ [false]) + need V g k (v ++ [true]) - V v

/-- Demand of a full digest: its live copies minus full-length tokens. -/
def demand (V : Count) (L : List Bits) : Count := fun v => L.count v - V v

/-- Every live digest of length `n` is accounted for by its own token. -/
def Covered (n : Nat) (V : Count) (L : List Bits) : Prop :=
  need V (demand V L) n [] = 0

def pathSum (V : Count) : Bits → Bits → Nat
  | _, [] => 0
  | v, b :: s => V v + pathSum V (v ++ [b]) s

theorem need_compose (V g : Count) (k m : Nat) (v : Bits) :
    need V (need V g k) m v = need V g (k + m) v := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp only [need, ih, Nat.add_eq]

/-- A demand is met on the way up or arrives at the top. -/
theorem demand_le_path (V g : Count) (v s : Bits) :
    g (v ++ s) ≤ need V g s.length v + pathSum V v s := by
  induction s generalizing v with
  | nil => simp [need, pathSum]
  | cons b s ih =>
    have := ih (v ++ [b])
    rw [List.append_assoc, List.singleton_append] at this
    simp only [List.length_cons, need, pathSum]
    cases b <;> omega

/-- `need` over `k` levels only looks at tokens on those levels. -/
theorem need_levels {V V' g g' : Count} (k : Nat) (v : Bits)
    (hV : ∀ u, v.length ≤ u.length → u.length < v.length + k → V' u = V u)
    (hg : ∀ u, u.length = v.length + k → g' u ≤ g u) :
    need V' g' k v ≤ need V g k v := by
  induction k generalizing v with
  | zero => exact hg v rfl
  | succ k ih =>
    have go : ∀ b, need V' g' k (v ++ [b]) ≤ need V g k (v ++ [b]) := fun b =>
      ih (v ++ [b]) (fun u h1 h2 => hV u (by simp at h1; omega) (by simp at h2; omega))
        (fun u h => hg u (by simp at h; omega))
    have := go false; have := go true
    have := hV v (Nat.le_refl _) (by omega)
    simp only [need]; omega

/-- `need` only looks below `v`. -/
theorem need_local {V V' g g' : Count} (k : Nat) (v : Bits)
    (hV : ∀ s, V (v ++ s) = V' (v ++ s)) (hg : ∀ s, g (v ++ s) = g' (v ++ s)) :
    need V g k v = need V' g' k v := by
  induction k generalizing v with
  | zero => simpa [need] using hg []
  | succ k ih =>
    have h0 := ih (v ++ [false]) (fun s => by simpa using hV (false :: s))
      (fun s => by simpa using hg (false :: s))
    have h1 := ih (v ++ [true]) (fun s => by simpa using hV (true :: s))
      (fun s => by simpa using hg (true :: s))
    have := hV []
    simp only [List.append_nil] at this
    simp only [need, h0, h1, this]

/-! ### Changes along one digest -/

theorem take_succ' {h : Bits} {m : Nat} (hm : m < h.length) :
    h.take (m + 1) = h.take m ++ [h[m]] := by
  rw [List.take_succ_eq_append_getElem hm]

theorem need_step (V g : Count) {h : Bits} {m : Nat} (hm : m < h.length) (k : Nat) :
    need V g (k + 1) (h.take m) =
      need V g k (h.take (m + 1)) + need V g k (h.take m ++ [!h[m]]) - V (h.take m) := by
  rw [take_succ' hm]
  simp only [need]
  cases h[m] <;> simp [Nat.add_comm]

/-- Off the path of `h`, nothing changes. -/
theorem need_off {V V' g g' : Count} {h : Bits}
    (hV : ∀ u, ¬ u <+: h → V u = V' u) (hg : ∀ u, ¬ u <+: h → g u = g' u)
    {m : Nat} (hm : m < h.length) (k : Nat) :
    need V g k (h.take m ++ [!h[m]]) = need V' g' k (h.take m ++ [!h[m]]) := by
  have off : ∀ s, ¬ (h.take m ++ [!h[m]] ++ s) <+: h := by
    intro s hp
    have hp : h.take m ++ [!h[m]] <+: h := (List.prefix_append _ s).trans hp
    have h2 := List.prefix_iff_eq_take.mp hp
    have hl : (h.take m ++ [!h[m]]).length = m + 1 := by simp; omega
    rw [hl, take_succ' hm] at h2
    have := List.append_cancel_left h2
    simp at this
  exact need_local k _ (fun s => hV _ (off s)) (fun s => hg _ (off s))

theorem take_prefix_ne {h u : Bits} (hu : ¬ u <+: h) (n : Nat) : u ≠ h.take n :=
  fun e => hu (e ▸ List.take_prefix n h)

/-- Adding a digest together with a token covering it raises no demand at or above
that token. -/
theorem need_insert {V V' : Count} {L : List Bits} {h : Bits} {n : Nat}
    (hn : n ≤ h.length)
    (at_t : V' (h.take n) = V (h.take n) + 1) (other : ∀ u, u ≠ h.take n → V' u = V u) :
    ∀ k m, m + k = h.length →
      need V' (demand V' (h :: L)) k (h.take m) ≤
        need V (demand V L) k (h.take m) + if n < m then 1 else 0 := by
  have hV : ∀ u, ¬ u <+: h → V' u = V u := fun u hu => other u (take_prefix_ne hu n)
  have hg : ∀ u, ¬ u <+: h → demand V' (h :: L) u = demand V L u := by
    intro u hu
    have : h ≠ u := fun e => hu (e ▸ List.prefix_refl _)
    simp [demand, hV u hu, this]
  intro k
  induction k with
  | zero =>
    intro m hm
    have e : h.take m = h := List.take_of_length_le (by omega)
    simp only [need, demand, e, List.count_cons_self]
    by_cases hnm : n < m
    · have : V' h = V h := other h (fun e' => by
        have := congrArg List.length e'; simp at this; omega)
      simp only [hnm, ite_true]; omega
    · have : h.take n = h := List.take_of_length_le (by omega)
      rw [this] at at_t
      simp only [hnm, ite_false]; omega
  | succ k ih =>
    intro m hm
    have hml : m < h.length := by omega
    have i1 := ih (m + 1) (by omega)
    rw [need_step _ _ hml, need_step _ _ hml, need_off hV hg hml]
    by_cases e : m = n
    · subst e
      rw [at_t]
      rw [ite_eq_left (by omega)] at i1
      simp only [Nat.lt_irrefl, ite_false]; omega
    · have : V' (h.take m) = V (h.take m) := other _ (fun e' => by
        have := congrArg List.length e'; simp at this; omega)
      rw [this]
      by_cases hnm : n < m
      · rw [ite_eq_left (by omega)] at i1
        simp only [hnm, ite_true]; omega
      · rw [ite_eq_right (by omega)] at i1
        simp only [hnm, ite_false]; omega

/-- Below the longest token covering a live digest, removing the digest lowers
the demand by exactly one. -/
theorem need_erase_below {V : Count} {L : List Bits} {h : Bits} (hh : h ∈ L)
    (n : Nat) (none : ∀ m, n ≤ m → m ≤ h.length → V (h.take m) = 0) :
    ∀ k m, m + k = h.length → n ≤ m →
      need V (demand V (L.erase h)) k (h.take m) + 1 = need V (demand V L) k (h.take m) := by
  have hg : ∀ u, ¬ u <+: h → demand V (L.erase h) u = demand V L u := by
    intro u hu
    have : u ≠ h := fun e => hu (e ▸ List.prefix_refl _)
    simp [demand, List.count_erase_of_ne this]
  intro k
  induction k with
  | zero =>
    intro m hm hnm
    have e : h.take m = h := List.take_of_length_le (by omega)
    have h0 := none m hnm (by omega)
    have := List.count_pos_iff.mpr hh
    rw [e] at h0
    simp only [need, demand, e, List.count_erase_self, h0]; omega
  | succ k ih =>
    intro m hm hnm
    have hml : m < h.length := by omega
    have i1 := ih (m + 1) (by omega) (by omega)
    rw [need_step _ _ hml, need_step _ _ hml, need_off (fun _ _ => rfl) hg hml,
      none m hnm (by omega)]
    omega

/-- Removing a live digest together with the longest token covering it leaves the
demand of every shorter prefix unchanged. -/
theorem need_erase_longest {V V' : Count} {L : List Bits} {h : Bits} {n : Nat}
    (hh : h ∈ L) (hn : n ≤ h.length) (pos : 0 < V (h.take n))
    (none : ∀ m, n < m → m ≤ h.length → V (h.take m) = 0)
    (at_t : V' (h.take n) = V (h.take n) - 1) (other : ∀ u, u ≠ h.take n → V' u = V u) :
    ∀ k m, m + k = h.length → m ≤ n →
      need V' (demand V' (L.erase h)) k (h.take m) = need V (demand V L) k (h.take m) := by
  have hV : ∀ u, ¬ u <+: h → V' u = V u := fun u hu => other u (take_prefix_ne hu n)
  have hg : ∀ u, ¬ u <+: h → demand V' (L.erase h) u = demand V L u := by
    intro u hu
    have : u ≠ h := fun e => hu (e ▸ List.prefix_refl _)
    simp [demand, hV u hu, List.count_erase_of_ne this]
  have cnt := List.count_pos_iff.mpr hh
  intro k
  induction k with
  | zero =>
    intro m hm hmn
    have e : h.take m = h := List.take_of_length_le (by omega)
    have e' : h.take n = h := List.take_of_length_le (by omega)
    rw [e'] at at_t pos
    simp only [need, demand, e, List.count_erase_self, at_t]; omega
  | succ k ih =>
    intro m hm hmn
    have hml : m < h.length := by omega
    rw [need_step _ _ hml, need_step _ _ hml, need_off hV hg hml]
    by_cases e : m = n
    · subst e
      have b := need_erase_below hh (m + 1) none k (m + 1) (by omega) (by omega)
      have same : need V' (demand V' (L.erase h)) k (h.take (m + 1)) =
          need V (demand V (L.erase h)) k (h.take (m + 1)) := by
        have ne : ∀ s, h.take (m + 1) ++ s ≠ h.take m := fun s e => by
          have := congrArg List.length e; simp at this; omega
        exact need_local k _ (fun s => other _ (ne s))
          (fun s => by simp only [demand, other _ (ne s)])
      rw [at_t, same]; omega
    · have : V' (h.take m) = V (h.take m) := other _ (fun e' => by
        have := congrArg List.length e'; simp at this; omega)
      rw [this, ih (m + 1) (by omega) (by omega)]

/-- Taking a live digest and the longest token covering it out together keeps all
other digests accounted for. For a void this is the eager delete. -/
theorem eager_delete_refines {V V' : Count} {L : List Bits} {h : Bits} {n : Nat}
    (hh : h ∈ L) (hn : n ≤ h.length) (pos : 0 < V (h.take n))
    (none : ∀ m, n < m → m ≤ h.length → V (h.take m) = 0)
    (at_t : V' (h.take n) = V (h.take n) - 1) (other : ∀ u, u ≠ h.take n → V' u = V u)
    (c : Covered h.length V L) : Covered h.length V' (L.erase h) := by
  have := need_erase_longest hh hn pos none at_t other h.length 0 (by omega) (by omega)
  unfold Covered at c ⊢
  simpa [c] using this

end Zeno
