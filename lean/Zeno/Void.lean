import Zeno.Cover
/-! P5: void marks, deferred deletes and the clean-up before a doubling.

`V` gives the voids per covered prefix. All of this is about prefixes of length
below `q`, the current quotient length; a quotient is its bit path. -/
namespace Zeno

/-- Void bookkeeping of one quotient, as `codec::Marks`. -/
structure Marks where
  singles : Nat := 0
  ends : Nat := 0
  inside : Nat := 0
  drops : Nat := 0
deriving DecidableEq, Repr, Inhabited

namespace Marks
def isLive (m : Marks) : Bool := 0 < m.singles || m.drops < m.ends || 0 < m.inside

/-- `Marks::consume`: the new marks and whether the delete was deferred. -/
def consume (m : Marks) : Option (Marks × Bool) :=
  if 0 < m.singles then some ({ m with singles := m.singles - 1 }, false)
  else if m.drops < m.ends then some ({ m with drops := m.drops + 1 }, true)
  else if 0 < m.inside then some ({ m with inside := m.inside - 1 }, true)
  else none

/-- `Marks::split`: marks of child `d` of a quotient with parity `odd`. -/
def split (m : Marks) (odd : Bool) (newSingles : Nat) (d : Bool) : Marks :=
  if d = odd then ⟨newSingles, m.singles + m.ends, m.inside, 0⟩
  else ⟨newSingles, m.singles, m.inside + m.ends, 0⟩
end Marks

/-- Voids that start, end or pass at the current subtree. -/
structure Ctx where
  left : Nat := 0
  right : Nat := 0
  through : Nat := 0

namespace Ctx
def total (c : Ctx) := c.left + c.right + c.through
/-- Enters a child of a prefix covered by `n` more voids. -/
def child (c : Ctx) (n : Nat) (b : Bool) : Ctx :=
  if b then ⟨0, c.right + n, c.through + c.left⟩ else ⟨c.left + n, 0, c.through + c.right⟩
def down (V : Count) : Ctx → Bits → Bits → Ctx
  | c, _, [] => c
  | c, v, b :: s => down V (c.child (V v) b) (v ++ [b]) s
end Ctx

/-- Exact marks of quotient `i`: singles from tokens of full length, everything
else from the voids on the path to `i`. -/
def marksOf (V : Count) (i : Bits) (c : Ctx) : Marks :=
  ⟨V i, c.left + c.right, c.through, 0⟩
def markAt (V : Count) (i : Bits) : Marks := marksOf V i (Ctx.down V {} [] i)

/-- Marks after `d` deferred deletes at this quotient, ends first. -/
def Marks.defer (m : Marks) (d : Nat) : Marks :=
  { m with inside := m.inside - (d - m.ends), drops := min d m.ends }

def odd (i : Bits) : Bool := i.getLast? == some true

theorem odd_snoc (i : Bits) (b : Bool) : odd (i ++ [b]) = b := by
  cases b <;> simp [odd]

/-- Only one side of a subtree can be shared with an enclosing void. -/
def Ctx.Ok (c : Ctx) (i : Bits) : Prop := if odd i then c.left = 0 else c.right = 0

theorem Ctx.ok_child (c : Ctx) (n : Nat) (v : Bits) (b : Bool) :
    (c.child n b).Ok (v ++ [b]) := by
  cases b <;> simp [Ctx.Ok, odd_snoc, Ctx.child]

theorem Ctx.total_child (c : Ctx) (n : Nat) (b : Bool) :
    (c.child n b).total = c.total + n := by
  cases b <;> simp [Ctx.child, Ctx.total] <;> omega

theorem Ctx.down_append (V : Count) (c : Ctx) (v s t : Bits) :
    Ctx.down V c v (s ++ t) = Ctx.down V (Ctx.down V c v s) (v ++ s) t := by
  induction s generalizing c v with
  | nil => simp [Ctx.down]
  | cons b s ih => simp [Ctx.down, ih]

theorem Ctx.ok_down (V : Count) (c : Ctx) (v s : Bits) (h : c.Ok v) :
    (Ctx.down V c v s).Ok (v ++ s) := by
  induction s generalizing c v with
  | nil => simpa [Ctx.down] using h
  | cons b s ih => simpa [Ctx.down] using ih _ _ (c.ok_child (V v) v b)

theorem Ctx.total_down (V : Count) (c : Ctx) (v s : Bits) :
    (Ctx.down V c v s).total = c.total + pathSum V v s := by
  induction s generalizing c v with
  | nil => simp [Ctx.down, pathSum]
  | cons b s ih => simp only [Ctx.down, ih, Ctx.total_child, pathSum]; omega

/-- Dyadic intervals are laminar: every void covering a quotient is counted there
exactly once. -/
theorem dyadic_laminar (V : Count) (i : Bits) :
    (markAt V i).ends + (markAt V i).inside = pathSum V [] i := by
  have := Ctx.total_down V {} [] i
  simp only [Ctx.total] at this
  simp only [markAt, marksOf]; omega

/-- A void covering one quotient is a single, disjoint from all longer ones. -/
theorem singleton_escape (V : Count) (i : Bits) : (markAt V i).singles = V i := rfl

/-- Doubling turns every quotient into two; its singles become ends of voids of
length two and all other voids double. -/
theorem void_double_cover (V : Count) (i : Bits) (d : Bool) :
    markAt V (i ++ [d]) = (markAt V i).split (odd i) (V (i ++ [d])) d := by
  have ok : (Ctx.down V {} [] i).Ok i := by
    simpa using Ctx.ok_down V {} [] i (by simp [Ctx.Ok, odd])
  simp only [markAt, marksOf, Ctx.down_append, List.nil_append]
  generalize Ctx.down V {} [] i = c at *
  unfold Ctx.Ok at ok
  cases ho : odd i <;> simp only [ho] at ok <;> cases d <;>
    simp [Ctx.down, Ctx.child, Marks.split] at ok ⊢ <;> omega

/-- A void ending at `i` is shorter, so remembers more bits, than any void passing
through `i`. Consuming ends first therefore deletes the longest prefix. -/
theorem innermost_is_longest {u u' i : Bits} {b : Bool} (hu' : u' <+: i)
    (edge : i = u ++ List.replicate (i.length - u.length) b)
    (inside : ∀ b, i ≠ u' ++ List.replicate (i.length - u'.length) b) :
    u'.length < u.length := by
  refine Nat.lt_of_not_le fun h => ?_
  have hu : u <+: i := edge ▸ List.prefix_append _ _
  obtain ⟨x, rfl⟩ := prefix_chain hu hu' h
  obtain ⟨y, hy⟩ := hu'
  rw [← hy, List.append_assoc] at edge
  have e := (List.append_eq_replicate_iff.mp (List.append_cancel_left edge)).2.2
  apply inside b
  rw [← hy]
  conv => lhs; rw [e]
  simp; omega

/-! ### Deferred deletes -/

theorem defer_live {m : Marks} {d : Nat} :
    (m.defer d).isLive = true ↔ 0 < m.singles ∨ d < m.ends + m.inside := by
  rw [Marks.isLive, Bool.or_eq_true, Bool.or_eq_true]
  repeat rw [decide_eq_true_iff]
  simp only [Marks.defer]; omega

/-- Consuming one more void is one more deferred delete. -/
theorem defer_consume {m : Marks} (h0 : m.singles = 0) {d : Nat}
    (hd : d < m.ends + m.inside) : (m.defer d).consume = some (m.defer (d + 1), true) := by
  simp only [Marks.consume, Marks.defer, h0, Nat.lt_irrefl, ite_false]
  split
  · simp only [Option.some.injEq, Prod.mk.injEq, and_true, Marks.mk.injEq, true_and]; omega
  · rw [ite_eq_left (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true, Marks.mk.injEq, true_and]; omega

theorem singles_consume {m : Marks} (h : 0 < m.singles) (d : Nat) :
    (m.defer d).consume = some ({ m with singles := m.singles - 1 }.defer d, false) := by
  simp [Marks.consume, Marks.defer, h]

/-! ### Clean-up, pass 1 -/

/-- All quotients `k` levels below `v`, ascending. -/
def leaves : Nat → Bits → List Bits
  | 0, v => [v]
  | k + 1, v => leaves k (v ++ [false]) ++ leaves k (v ++ [true])

theorem mem_leaves {k : Nat} {v i : Bits} :
    i ∈ leaves k v ↔ ∃ s, s.length = k ∧ i = v ++ s := by
  induction k generalizing v with
  | zero =>
    simp only [leaves, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp⟩
    · rintro ⟨s, hs, rfl⟩; simp [List.length_eq_zero_iff.mp hs]
  | succ k ih =>
    simp only [leaves, List.mem_append, ih]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨false :: s, by simp [hs], by simp⟩
      · exact ⟨true :: s, by simp [hs], by simp⟩
    · rintro ⟨s, hs, rfl⟩
      match s, hs with
      | false :: s, hs => exact .inl ⟨s, by simpa using hs, by simp⟩
      | true :: s, hs => exact .inr ⟨s, by simpa using hs, by simp⟩

/-- State of the right-to-left pass. An open void remembers its right end and the
deletes inside it that nothing has consumed yet. -/
structure Scan where
  stack : List (Bits × Nat) := []
  unmatched : Nat := 0
  /-- Consumed voids as (left end, right end). -/
  consumed : List (Bits × Bits) := []

namespace Scan
def add (d : Nat) (s : Scan) : Scan :=
  match s.stack with
  | [] => { s with unmatched := s.unmatched + d }
  | (r, p) :: t => { s with stack := (r, p + d) :: t }

def push (i : Bits) (s : Scan) : Scan := { s with stack := (i, 0) :: s.stack }

/-- Closes the innermost open void at left end `i`. -/
def close (i : Bits) (s : Scan) : Scan :=
  match s.stack with
  | [] => s
  | (r, p) :: t =>
    if 0 < p then add (p - 1) { s with stack := t, consumed := (i, r) :: s.consumed }
    else { s with stack := t }

def times (f : Scan → Scan) : Nat → Scan → Scan
  | 0, s => s
  | n + 1, s => times f n (f s)

def step (im : Bits × Marks) (s : Scan) : Scan :=
  let (i, m) := im
  let opened := s.stack.length
  let closing := if odd i then 0 else min m.ends opened
  let deletes := m.drops + (opened - closing - m.inside)
  times (close i) closing
    (add deletes (if odd i then times (push i) m.ends s else s))

theorem times_add (f : Scan → Scan) (a b : Nat) (s : Scan) :
    times f (a + b) s = times f b (times f a s) := by
  induction a generalizing s with
  | zero => simp [times]
  | succ a ih => rw [Nat.succ_add]; exact ih (f s)

theorem times_succ' (f : Scan → Scan) (n : Nat) (s : Scan) :
    times f (n + 1) s = f (times f n s) := times_add f n 1 s

theorem add_zero (s : Scan) : add 0 s = s := by
  unfold add; split <;> simp_all <;> (cases s; simp_all)

theorem add_add (a b : Nat) (s : Scan) : add a (add b s) = add (b + a) s := by
  rcases s with ⟨_ | ⟨⟨r, p⟩, t⟩, u, c⟩ <;> simp [add, Nat.add_assoc]

theorem length_add (d : Nat) (s : Scan) : (add d s).stack.length = s.stack.length := by
  rcases s with ⟨_ | ⟨⟨r, p⟩, t⟩, u, c⟩ <;> simp [add]

theorem length_push (i : Bits) (n : Nat) (s : Scan) :
    (times (push i) n s).stack.length = s.stack.length + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [times, ih]; simp [push]; omega

def log (e : List (Bits × Bits)) (s : Scan) : Scan := { s with consumed := e ++ s.consumed }

theorem add_log (d : Nat) (e : List (Bits × Bits)) (s : Scan) :
    add d (log e s) = log e (add d s) := by
  rcases s with ⟨_ | ⟨⟨r, p⟩, t⟩, u, c⟩ <;> simp [add, log]

theorem push_log (i : Bits) (e : List (Bits × Bits)) (n : Nat) (s : Scan) :
    times (push i) n (log e s) = log e (times (push i) n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (push i s)

theorem log_log (a b : List (Bits × Bits)) (s : Scan) : log a (log b s) = log (a ++ b) s := by
  simp [log]

/-- Opening `n` voids, seeing `p` deletes inside and closing them again consumes
as many as possible and passes the rest outwards. -/
theorem close_push (l r : Bits) (n p : Nat) (s : Scan) :
    times (close l) n (add p (times (push r) n s)) =
      log (List.replicate (min n p) (l, r)) (add (p - n) s) := by
  induction n generalizing p with
  | zero => simp [times, log]
  | succ n ih =>
    rw [times_succ' (push r)]
    generalize ht : times (push r) n s = t at ih
    have e : close l (add p (push r t)) =
        log (List.replicate (min 1 p) (l, r)) (add (p - 1) t) := by
      cases p with
      | zero =>
        rw [Nat.zero_sub, add_zero, add_zero]
        simp [push, close, log]
      | succ p =>
        simp only [push, add, close, Nat.zero_add, Nat.zero_lt_succ, ite_true,
          Nat.add_sub_cancel, show min 1 (p + 1) = 1 by omega, List.replicate_one]
        exact add_log p [(l, r)] t
    rw [times, e]
    have cl : ∀ (n : Nat) (a : List (Bits × Bits)) (s : Scan),
        (∀ x ∈ a, x = (l, r)) → n ≤ s.stack.length → (∀ x ∈ s.stack.take n, x.1 = r) →
        times (close l) n (log a s) = log a (times (close l) n s) := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ihn =>
        intro a s ha hl hr
        rcases s with ⟨_ | ⟨⟨r', q⟩, t⟩, u, c⟩
        · simp at hl
        have hr' : r' = r := hr (r', q) (by simp)
        subst hr'
        simp only [times]
        by_cases hq : 0 < q
        · have e1 : close l (log a ⟨(r', q) :: t, u, c⟩) =
              log a (close l ⟨(r', q) :: t, u, c⟩) := by
            have comm : (l, r') :: (a ++ c) = a ++ (l, r') :: c := by
              clear hl hr
              induction a with
              | nil => rfl
              | cons x a iha =>
                rw [ha x (by simp)]
                simp only [List.cons_append, List.cons.injEq, true_and]
                exact iha (fun y hy => ha y (by simp [hy]))
            simp only [close, log, hq, ite_true, comm]
            exact add_log (q - 1) a ⟨t, u, (l, r') :: c⟩
          rw [e1]
          apply ihn a _ ha
          · simp only [close, hq, ite_true, length_add]
            simpa using hl
          · intro x hx
            simp only [close, hq, ite_true] at hx
            rcases t with _ | ⟨⟨r2, q2⟩, t⟩
            · simp [add] at hx
            · cases n with
              | zero => simp at hx
              | succ n =>
                simp only [add, List.take_succ_cons, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hr (r2, q2) (by simp)
                · exact hr x (by simp [hx])
        · have e1 : close l (log a ⟨(r', q) :: t, u, c⟩) =
              log a (close l ⟨(r', q) :: t, u, c⟩) := by simp [close, log, hq]
          rw [e1]
          apply ihn a _ ha
          · simp only [close, hq, ite_false]; simpa using hl
          · intro x hx
            simp only [close, hq, ite_false] at hx
            exact hr x (by simp [hx])
    have tops : ∀ (n d : Nat) (s : Scan), ∀ x ∈ (add d (times (push r) n s)).stack.take n,
        x.1 = r := by
      intro n d s
      cases n with
      | zero => simp
      | succ n =>
        rw [times_succ']
        have all : ∀ (n : Nat) (s : Scan), ∀ x ∈ (times (push r) n s).stack.take n, x.1 = r := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            intro s x hx
            rw [times_succ'] at hx
            simp only [push, List.take_succ_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rfl
            · exact ih s x hx
        intro x hx
        simp only [push, add, List.take_succ_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rfl
        · exact all n s x hx
    subst ht
    rw [cl n _ _ (fun x hx => (List.mem_replicate.mp hx).2)
      (by rw [length_add, length_push]; omega) (tops n _ s), ih, log_log,
      List.replicate_append_replicate]
    congr 2
    · congr 1; omega
    · omega
end Scan

open Scan

/-- Deletes that survive below `v`: `need` with the deletes as demand. -/
abbrev pending (V D : Count) (k : Nat) (v : Bits) := need V D k v

/-- Voids consumed inside the subtree of `v`, as (left end, right end). -/
def consumedIn (V D : Count) : Nat → Bits → List (Bits × Bits)
  | 0, _ => []
  | k + 1, v =>
    let p := pending V D k (v ++ [false]) + pending V D k (v ++ [true])
    List.replicate (min (V v) p) (v ++ false :: List.replicate k false,
        v ++ true :: List.replicate k true) ++
      (consumedIn V D k (v ++ [false]) ++ consumedIn V D k (v ++ [true]))

/-- The quotients below `v` with their stored, partly consumed marks. -/
def stored (V D : Count) : Nat → Bits → Ctx → List (Bits × Marks)
  | 0, v, c => [(v, (marksOf V v c).defer (D v))]
  | k + 1, v, c => stored V D k (v ++ [false]) (c.child (V v) false) ++
      stored V D k (v ++ [true]) (c.child (V v) true)

/-- Deletes never exceed the voids they can consume. -/
def Bounded (V D : Count) (k : Nat) (v : Bits) (c : Ctx) : Prop :=
  ∀ s, s.length = k → D (v ++ s) ≤ c.total + pathSum V v s

theorem Bounded.child {V D : Count} {k : Nat} {v : Bits} {c : Ctx}
    (h : Bounded V D (k + 1) v c) (b : Bool) :
    Bounded V D k (v ++ [b]) (c.child (V v) b) := by
  intro s hs
  have := h (b :: s) (by simp [hs])
  rw [Ctx.total_child, List.append_assoc]
  simp only [pathSum, List.singleton_append] at this ⊢
  omega

/-- Matching parentheses on a stack computes exactly the tree recursion. -/
theorem scan_refines (V D : Count) (k : Nat) (v : Bits) (c : Ctx) (s : Scan)
    (hc : c.Ok v) (hs : s.stack.length = c.left + c.through) (hb : Bounded V D k v c) :
    (stored V D k v c).foldr Scan.step s =
      times (close (v ++ List.replicate k false)) c.left
        (add (pending V D k v)
          (log (consumedIn V D k v)
            (times (push (v ++ List.replicate k true)) c.right s))) := by
  induction k generalizing v c s with
  | zero =>
    have hb := hb [] rfl
    simp only [List.append_nil, pathSum, Nat.add_zero, Ctx.total] at hb
    simp only [stored, List.foldr_cons, List.foldr_nil, step, marksOf, Marks.defer,
      List.replicate_zero, List.append_nil, consumedIn, pending, need]
    have l0 : ∀ s, log [] s = s := fun s => by simp [log]
    unfold Ctx.Ok at hc
    cases ho : odd v
    · simp only [ho, Bool.false_eq_true, ite_false] at hc ⊢
      rw [hc, hs, l0, show min (c.left + 0) (c.left + c.through) = c.left by omega]
      simp only [times]
      congr 2; omega
    · simp only [ho, ite_true] at hc ⊢
      rw [hc, hs, l0, hc]
      simp only [times, Nat.zero_add]
      congr 1; omega
  | succ k ih =>
    simp only [stored, List.foldr_append]
    rw [ih (v ++ [true]) (c.child (V v) true) s (c.ok_child _ v true)
      (by simp [Ctx.child, hs]; omega) (hb.child true)]
    have e1 : (c.child (V v) true).left = 0 := by simp [Ctx.child]
    have e2 : (c.child (V v) true).right = c.right + V v := by simp [Ctx.child]
    have e3 : (c.child (V v) false).left = c.left + V v := by simp [Ctx.child]
    have e4 : (c.child (V v) false).right = 0 := by simp [Ctx.child]
    have e5 : (c.child (V v) false).through = c.through + c.right := by simp [Ctx.child]
    rw [e1, e2]
    simp only [times]
    rw [ih (v ++ [false]) (c.child (V v) false) _ (c.ok_child _ v false)
      (by rw [length_add, e3, e5]; simp only [log, length_push]; rw [hs]; omega)
      (hb.child false)]
    rw [e3, e4]
    simp only [times, List.append_assoc, List.singleton_append, List.replicate_succ]
    rw [Nat.add_comm c.left, times_add, times_add]
    simp only [add_log, add_add]
    rw [log_log, ← add_log, ← push_log, ← push_log]
    rw [close_push]
    simp only [consumedIn, pending, need, ← add_log]
    rw [Nat.add_comm (need V D k (v ++ [true])), push_log, log_log]

/-- Occurrences of a quotient as an end of a consumed void. -/
def endCount (i : Bits) (e : List (Bits × Bits)) : Nat :=
  e.countP (fun x => x.1 == i) + e.countP (fun x => x.2 == i)

/-- Voids left after the clean-up. -/
def settled (V D : Count) (q : Nat) : Count := fun v =>
  if v.length < q then
    V v - (pending V D (q - v.length - 1) (v ++ [false]) +
      pending V D (q - v.length - 1) (v ++ [true]))
  else V v

theorem endCount_append (i : Bits) (a b : List (Bits × Bits)) :
    endCount i (a ++ b) = endCount i a + endCount i b := by
  simp [endCount, List.countP_append]; omega

theorem endCount_replicate (i l r : Bits) (n : Nat) :
    endCount i (List.replicate n (l, r)) =
      (if l = i then n else 0) + (if r = i then n else 0) := by
  simp [endCount, List.countP_replicate]

theorem consumedIn_below (V D : Count) (k : Nat) (v : Bits) :
    ∀ x ∈ consumedIn V D k v, v <+: x.1 ∧ v <+: x.2 := by
  induction k generalizing v with
  | zero => simp [consumedIn]
  | succ k ih =>
    intro x hx
    simp only [consumedIn, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · rw [(List.mem_replicate.mp hx).2]; exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩
    · exact ⟨(List.prefix_append _ _).trans (ih _ x hx).1, (List.prefix_append _ _).trans (ih _ x hx).2⟩
    · exact ⟨(List.prefix_append _ _).trans (ih _ x hx).1, (List.prefix_append _ _).trans (ih _ x hx).2⟩

theorem endCount_other (V D : Count) (k : Nat) (v s : Bits) (b : Bool) :
    endCount (v ++ b :: s) (consumedIn V D k (v ++ [!b])) = 0 := by
  have no : ∀ y, v ++ [!b] <+: y → y ≠ v ++ b :: s := by
    rintro y ⟨t, rfl⟩ e
    rw [List.append_assoc] at e
    have := List.append_cancel_left e
    simp at this
  simp only [endCount, Nat.add_eq_zero_iff, List.countP_eq_zero, beq_iff_eq]
  exact ⟨fun x hx => no _ (consumedIn_below V D k _ x hx).1,
    fun x hx => no _ (consumedIn_below V D k _ x hx).2⟩

theorem down_ends_shift (V : Count) (s v : Bits) (l r t l' r' t' : Nat) :
    let a := Ctx.down V ⟨l + l', r + r', t⟩ v s
    let b := Ctx.down V ⟨l, r, t'⟩ v s
    a.left + a.right = b.left + b.right + (if s = List.replicate s.length false then l' else 0)
      + (if s = List.replicate s.length true then r' else 0) := by
  induction s generalizing v l r t l' r' t' with
  | nil => simp [Ctx.down]; omega
  | cons b s ih =>
    cases b
    · have := ih (v ++ [false]) (l + V v) 0 (t + (r + r')) l' 0 (t' + r)
      simp only [Ctx.down, Ctx.child, Bool.false_eq_true, ite_false, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and, false_and, Nat.add_zero] at this ⊢
      rw [show l + l' + V v = l + V v + l' by omega, this]; simp
    · have := ih (v ++ [true]) 0 (r + V v) (t + (l + l')) 0 r' (t' + l)
      simp only [Ctx.down, Ctx.child, ite_true, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and, false_and, Nat.add_zero,
        Bool.true_eq_false] at this ⊢
      rw [show r + r' + V v = r + V v + r' by omega, this]; simp

/-- Lowering both ends of every consumed void leaves the ends of the others. -/
theorem ends_after (V D : Count) (q k : Nat) (v s : Bits) (l r t t' : Nat)
    (hv : v.length + k = q) (hs : s.length = k) :
    let a := Ctx.down V ⟨l, r, t⟩ v s
    let b := Ctx.down (settled V D q) ⟨l, r, t'⟩ v s
    a.left + a.right = b.left + b.right + endCount (v ++ s) (consumedIn V D k v) := by
  induction k generalizing v s l r t t' with
  | zero =>
    have := List.length_eq_zero_iff.mp hs
    subst this
    simp [Ctx.down, consumedIn, endCount]
  | succ k ih =>
    match s, hs with
    | b :: s, hb =>
    have hk : s.length = k := by simpa using hb
    have sv : settled V D q v = V v -
        (pending V D k (v ++ [false]) + pending V D k (v ++ [true])) := by
      simp only [settled]
      rw [ite_eq_left (by omega), show q - v.length - 1 = k by omega]
    simp only [consumedIn, endCount_append, endCount_replicate]
    generalize hp : pending V D k (v ++ [false]) + pending V D k (v ++ [true]) = p at *
    have inj : ∀ (x y : Bits), (v ++ x = v ++ y) = (x = y) := fun x y => by simp
    cases b
    · have o := endCount_other V D k v s false
      have i := ih (v ++ [false]) s (l + V v) 0 (t + r) (t' + r) (by simp; omega) hk
      have sh := down_ends_shift (settled V D q) s (v ++ [false]) (l + (V v - p)) 0 (t' + r)
        (min (V v) p) 0 (t' + r)
      rw [show l + (V v - p) + min (V v) p = l + V v by omega] at sh
      simp only [Bool.not_false] at o
      simp only [Ctx.down, Ctx.child, Bool.false_eq_true, ite_false, sv, inj, o,
        List.append_assoc, List.singleton_append, List.cons.injEq, true_and,
        Nat.add_zero, Bool.true_eq_false, false_and, ite_self] at i sh ⊢
      rw [i, sh, hk]
      simp only [eq_comm (a := s)]
      omega
    · have o := endCount_other V D k v s true
      have i := ih (v ++ [true]) s 0 (r + V v) (t + l) (t' + l) (by simp; omega) hk
      have sh := down_ends_shift (settled V D q) s (v ++ [true]) 0 (r + (V v - p)) (t' + l)
        0 (min (V v) p) (t' + l)
      rw [show r + (V v - p) + min (V v) p = r + V v by omega] at sh
      simp only [Bool.not_true] at o
      simp only [Ctx.down, Ctx.child, ite_true, sv, inj, o,
        List.append_assoc, List.singleton_append, List.cons.injEq, true_and,
        Nat.add_zero, Nat.zero_add, Bool.false_eq_true, false_and, ite_false, ite_self] at i sh ⊢
      rw [i, sh, hk]
      simp only [eq_comm (a := s)]
      omega

/-! ### Clean-up, pass 2 -/

/-- Left to right: recomputes the inside counts from the ends and forgets the drops. -/
def recount : Nat → List (Bits × Marks) → List (Bits × Marks) × Nat
  | o, [] => ([], o)
  | o, (i, m) :: rest =>
    let o1 := if odd i then o - m.ends else o
    let o2 := if odd i then o1 else o1 + m.ends
    let (rest, o3) := recount o2 rest
    ((i, { m with inside := min m.inside o1, drops := 0 }) :: rest, o3)

theorem recount_append (o : Nat) (a b : List (Bits × Marks)) :
    recount o (a ++ b) = ((recount o a).1 ++ (recount (recount o a).2 b).1,
      (recount (recount o a).2 b).2) := by
  induction a generalizing o with
  | nil => rfl
  | cons x a ih => simp [recount, ih]

/-- Exact marks below `v`. -/
def exact (V : Count) (k : Nat) (v : Bits) (c : Ctx) : List (Bits × Marks) :=
  stored V (fun _ => 0) k v c

theorem recount_refines (V : Count) (k : Nat) (v : Bits) (c : Ctx) (hc : c.Ok v)
    (up dr : Bits → Nat) (hu : ∀ s, s.length = k → (Ctx.down V c v s).through ≤ up (v ++ s)) :
    recount (c.through + c.right)
      ((exact V k v c).map fun x => (x.1, { x.2 with inside := up x.1, drops := dr x.1 })) =
      (exact V k v c, c.through + c.left) := by
  induction k generalizing v c with
  | zero =>
    have hu := hu [] rfl
    simp only [Ctx.down, List.append_nil] at hu
    unfold Ctx.Ok at hc
    simp only [exact, stored, marksOf, Marks.defer, List.map_cons, List.map_nil, recount]
    cases ho : odd v
    · simp only [ho, Bool.false_eq_true, ite_false] at hc ⊢
      simp only [hc, Nat.add_zero, Prod.mk.injEq, List.cons.injEq, and_true, true_and,
        Marks.mk.injEq]
      omega
    · simp only [ho, ite_true] at hc ⊢
      simp only [hc, Nat.zero_add, Prod.mk.injEq, List.cons.injEq, and_true, true_and,
        Marks.mk.injEq]
      omega
  | succ k ih =>
    have h0 := ih (v ++ [false]) (c.child (V v) false) (c.ok_child _ v false)
      (fun s hs => by simpa [Ctx.down] using hu (false :: s) (by simp [hs]))
    have h1 := ih (v ++ [true]) (c.child (V v) true) (c.ok_child _ v true)
      (fun s hs => by simpa [Ctx.down] using hu (true :: s) (by simp [hs]))
    simp only [exact, stored, List.map_append] at h0 h1 ⊢
    rw [recount_append]
    have a : c.through + c.right = (c.child (V v) false).through + (c.child (V v) false).right := by
      simp [Ctx.child]
    have b : (c.child (V v) false).through + (c.child (V v) false).left =
        (c.child (V v) true).through + (c.child (V v) true).right := by
      simp [Ctx.child]; omega
    rw [a, h0]
    simp only []
    rw [b, h1]
    simp [Ctx.child]

/-! ### The whole clean-up -/

/-- `void::clean_up` on the marks of all quotients in ascending order. Lowering the
ends in place may raise the inside count of a quotient, here by `raise`; see
`lower_ends_refines`. The outcome does not depend on it. -/
def cleanUp (ms : List (Bits × Marks)) (raise : Bits → Nat := fun _ => 0) :
    List (Bits × Marks) × Nat :=
  let s := ms.foldr Scan.step {}
  let lowered := ms.map fun (i, m) =>
    (i, { m with ends := m.ends - endCount i s.consumed, inside := m.inside + raise i })
  ((recount 0 lowered).1, s.unmatched)

theorem settled_le (V D : Count) (q : Nat) (v : Bits) : settled V D q v ≤ V v := by
  unfold settled; split <;> omega

/-- Each delete is consumed by a void covering it or stays pending. -/
theorem settled_path (V D : Count) (q : Nat) (v s : Bits) (h : v.length + s.length = q) :
    D (v ++ s) + pathSum (settled V D q) v s ≤ pending V D s.length v + pathSum V v s := by
  induction s generalizing v with
  | nil => simp [pathSum, need]
  | cons b s ih =>
    have i := ih (v ++ [b]) (by simp at h ⊢; omega)
    rw [List.append_assoc, List.singleton_append] at i
    have sv : settled V D q v = V v - (pending V D s.length (v ++ [false]) +
        pending V D s.length (v ++ [true])) := by
      simp only [settled]
      rw [ite_eq_left (by simp at h; omega),
        show q - v.length - 1 = s.length by simp at h; omega]
    simp only [pathSum, sv, List.length_cons, pending, need] at i ⊢
    cases b <;> omega

theorem stored_eq_map (V D : Count) (k : Nat) (v : Bits) (c : Ctx) :
    stored V D k v c = (List.map (fun s => (v ++ s,
      (marksOf V (v ++ s) (Ctx.down V c v s)).defer (D (v ++ s)))) (leaves k [])) := by
  have gen : ∀ (k : Nat) (v : Bits), leaves k v = (leaves k []).map (v ++ ·) := by
    intro k
    induction k with
    | zero => simp [leaves]
    | succ k ih =>
      intro v
      simp only [leaves, List.nil_append]
      rw [ih (v ++ [false]), ih (v ++ [true]), ih [false], ih [true]]
      simp [Function.comp_def]
  induction k generalizing v c with
  | zero => simp [stored, leaves, Ctx.down]
  | succ k ih =>
    simp only [stored, ih, leaves, List.nil_append, List.map_append]
    rw [gen k [false], gen k [true]]
    simp [List.map_map, Function.comp_def, Ctx.down]

theorem stored_root (V D : Count) (q : Nat) :
    stored V D q [] {} = (leaves q []).map fun i => (i, (markAt V i).defer (D i)) := by
  rw [stored_eq_map]; simp [markAt]

/-- If every delete found its void, cleaning up yields the exact marks of the
voids that remain, and nothing is unmatched. -/
theorem cleanup_exact (V D : Count) (q : Nat) (h : pending V D q [] = 0)
    (raise : Bits → Nat := fun _ => 0) :
    cleanUp ((leaves q []).map fun i => (i, (markAt V i).defer (D i))) raise =
      ((leaves q []).map fun i => (i, markAt (settled V D q) i), 0) := by
  have hb : Bounded V D q [] {} := by
    intro s hs
    have := demand_le_path V D [] s
    rw [hs] at this
    simp only [pending] at h
    simp [Ctx.total]; simpa [h] using this
  have scan := scan_refines V D q [] {} {} (by simp [Ctx.Ok, odd]) rfl hb
  rw [← stored_root]
  simp only [cleanUp, scan, times, h, add, log, List.append_nil, Nat.add_zero]
  congr 1
  have rc := recount_refines (settled V D q) q [] {} (by simp [Ctx.Ok, odd])
    (fun i => ((markAt V i).defer (D i)).inside + raise i)
    (fun i => ((markAt V i).defer (D i)).drops) (by
      intro s hs
      have p := settled_path V D q [] s (by simp [hs])
      have t := Ctx.total_down V {} [] s
      have t' := Ctx.total_down (settled V D q) {} [] s
      rw [hs, h] at p
      simp only [Ctx.total, List.nil_append] at p t t' ⊢
      simp only [markAt, marksOf, Marks.defer]
      have hT : (Ctx.down (settled V D q) {} [] s).through ≤ (Ctx.down V {} [] s).through := by
        have : ∀ (s v : Bits) (a b : Ctx), a.left ≤ b.left → a.right ≤ b.right →
            a.through ≤ b.through →
            (Ctx.down (settled V D q) a v s).through ≤ (Ctx.down V b v s).through := by
          intro s
          induction s with
          | nil => intro v a b _ _ h; exact h
          | cons x s ih =>
            intro v a b h1 h2 h3
            have := settled_le V D q v
            apply ih <;> cases x <;> simp [Ctx.child] <;> omega
        exact this s [] {} {} (by simp) (by simp) (by simp)
      omega)
  have e : (stored V D q [] {}).map (fun (i, m) =>
      (i, { m with ends := m.ends - endCount i (consumedIn V D q []),
                   inside := m.inside + raise i })) =
      (exact (settled V D q) q [] {}).map fun x =>
        (x.1, { x.2 with inside := ((markAt V x.1).defer (D x.1)).inside + raise x.1,
                         drops := ((markAt V x.1).defer (D x.1)).drops }) := by
    unfold exact
    rw [stored_root, stored_root, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hs : i.length = q := by
      obtain ⟨s, hs, rfl⟩ := mem_leaves.mp hi
      simpa using hs
    have ea := ends_after V D q q [] i 0 0 0 0 (by simp) hs
    simp only [List.nil_append] at ea ⊢
    have vi : settled V D q i = V i := by simp [settled, hs]
    simp only [Function.comp_apply, markAt, marksOf, Marks.defer, vi, Prod.mk.injEq, true_and,
      Marks.mk.injEq]
    exact ⟨by omega, trivial⟩
  rw [e]
  refine (congrArg Prod.fst rc).trans ?_
  simp only [exact, stored_root]
  exact List.map_congr_left fun i _ => by simp [Marks.defer]; rfl
end Zeno
