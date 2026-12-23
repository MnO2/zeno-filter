import Zeno.EndToEnd
/-! P3: slot codes, counted entries, marker sections and packed slots.

Codes are natural numbers below `2^w`; `codec.rs` computes the same values with
shifts and masks. -/
namespace Zeno

/-! ### Bit strings as numbers -/

theorem val_snoc (p : Bits) (b : Bool) : val (p ++ [b]) = 2 * val p + b.toNat := by
  simp [val, List.foldl_append]

theorem val_cons (b : Bool) (p : Bits) : val (b :: p) = b.toNat * 2 ^ p.length + val p := by
  have g : ∀ (p : Bits) (n : Nat),
      p.foldl (fun n b => 2 * n + b.toNat) n = n * 2 ^ p.length + val p := by
    intro p
    induction p with
    | nil => intro n; simp [val]
    | cons b p ih =>
      intro n
      simp only [val, List.foldl_cons, List.length_cons]
      rw [ih, ih (2 * 0 + b.toNat), Nat.pow_succ]
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm 2 n, Nat.mul_assoc, Nat.mul_comm 2]
      simp only [Nat.mul_zero, Nat.zero_mul]; omega
  simp only [val, List.foldl_cons]
  rw [g]; simp [val]

theorem val_lt (p : Bits) : val p < 2 ^ p.length := by
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    rw [val_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem val_append (a b : Bits) : val (a ++ b) = val a * 2 ^ b.length + val b := by
  induction a with
  | nil => simp [val]
  | cons x a ih =>
    rw [List.cons_append, val_cons, val_cons, ih, List.length_append, Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc]; omega

theorem val_inj {a b : Bits} (hl : a.length = b.length) (h : val a = val b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons x a ih =>
    match b, hl with
    | y :: b, hc =>
      have hl : a.length = b.length := by simpa using hc
      rw [val_cons, val_cons, hl] at h
      have h1 := val_lt a; have h2 := val_lt b
      rw [hl] at h1
      have : x = y := by cases x <;> cases y <;> simp at h ⊢ <;> omega
      subst this
      rw [ih hl (by omega)]

/-- The low `k` bits of `v`. -/
def toBits : Nat → Nat → Bits
  | 0, _ => []
  | k + 1, v => toBits k (v / 2) ++ [v % 2 == 1]

theorem length_toBits (k v : Nat) : (toBits k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [toBits, ih]

theorem val_toBits (k v : Nat) (h : v < 2 ^ k) : val (toBits k v) = v := by
  induction k generalizing v with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rw [toBits, val_snoc, ih _ (by rw [Nat.pow_succ] at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one v with e | e <;> simp [e] <;> omega

theorem toBits_val (p : Bits) : toBits p.length (val p) = p :=
  val_inj (length_toBits _ _) (val_toBits _ _ (val_lt p))

/-- Prefixes are leading digits. -/
theorem prefix_iff_val {p s : Bits} (h : p.length ≤ s.length) :
    p <+: s ↔ val s / 2 ^ (s.length - p.length) = val p := by
  have e : val s = val (s.take p.length) * 2 ^ (s.length - p.length) + val (s.drop p.length) := by
    conv => lhs; rw [← List.take_append_drop p.length s, val_append]
    simp
  have hd : val (s.drop p.length) < 2 ^ (s.length - p.length) := by
    simpa using val_lt (s.drop p.length)
  have q : val s / 2 ^ (s.length - p.length) = val (s.take p.length) := by
    rw [e, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hd]; omega
  rw [q]
  constructor
  · intro hp; rw [← List.prefix_iff_eq_take.mp hp]
  · intro hv
    have := val_inj (by simp; omega) hv
    rw [← this]; exact List.take_prefix _ _

/-! ### Slot codes -/

def midCode (w : Nat) := 2 ^ w - 2
def endCode (w : Nat) := 2 ^ w - 1

/-- `w - m - 1` ones, a zero and the `m` remembered bits. -/
def code (w : Nat) (p : Bits) : Nat := 2 ^ w - 2 ^ (p.length + 1) + val p

/-- Remembered bits of a code: the position of its first zero. -/
def codeBits (w c : Nat) : Nat := (2 ^ w - 1 - c).log2
def decode (w c : Nat) : Bits := toBits (codeBits w c) (c + 2 ^ (codeBits w c + 1) - 2 ^ w)

theorem pow_facts {m w : Nat} (h : m < w) : 2 ^ (m + 1) ≤ 2 ^ w ∧ 2 ^ (m + 1) = 2 * 2 ^ m := by
  exact ⟨Nat.pow_le_pow_right (by decide) h, by rw [Nat.pow_succ]; omega⟩

theorem codeBits_code {w : Nat} {p : Bits} (h : p.length < w) :
    codeBits w (code w p) = p.length := by
  have := pow_facts h; have := val_lt p
  unfold codeBits code
  rw [Nat.log2_eq_iff (by omega)]
  omega

theorem decode_encode {w : Nat} {p : Bits} (h : p.length < w) : decode w (code w p) = p := by
  have := pow_facts h; have := val_lt p
  unfold decode
  rw [codeBits_code h]
  have : code w p + 2 ^ (p.length + 1) - 2 ^ w = val p := by unfold code; omega
  rw [this, toBits_val]

/-- Ordinary codes stay clear of both markers. -/
theorem marker_disjoint {w : Nat} {p : Bits} (h0 : p ≠ []) (h : p.length < w) :
    code w p < midCode w := by
  have := pow_facts h; have := val_lt p
  have : 2 ^ 1 ≤ 2 ^ p.length := Nat.pow_le_pow_right (by decide) (List.length_pos_iff.mpr h0)
  unfold code midCode; omega

/-- Every value below the markers is the code of exactly one entry. -/
theorem encode_decode {w c : Nat} (h : c < midCode w) :
    decode w c ≠ [] ∧ (decode w c).length < w ∧ code w (decode w c) = c := by
  unfold midCode at h
  have nz : 2 ^ w - 1 - c ≠ 0 := by omega
  have lo := Nat.log2_self_le nz
  have hi := Nat.lt_log2_self (n := 2 ^ w - 1 - c)
  have m1 : 1 ≤ codeBits w c := by
    unfold codeBits
    rw [Nat.le_log2 nz]; omega
  have mw : codeBits w c < w := by
    unfold codeBits
    exact (Nat.log2_lt nz).mpr (by omega)
  have pf := pow_facts mw
  have len : (decode w c).length = codeBits w c := length_toBits _ _
  refine ⟨fun e => by rw [e] at len; simp at len; omega, by omega, ?_⟩
  unfold codeBits at *
  have v : val (decode w c) = c + 2 ^ ((2 ^ w - 1 - c).log2 + 1) - 2 ^ w :=
    val_toBits _ _ (by unfold codeBits; omega)
  unfold code
  rw [len, v]; omega

/-- Ascending codes list longer prefixes first, so the first match is the longest. -/
theorem code_order {w : Nat} {a b : Bits} (ha : a.length < w) (hb : b.length < w) :
    before a b = true ↔ code w a ≤ code w b := by
  have pa := pow_facts ha; have pb := pow_facts hb
  have va := val_lt a; have vb := val_lt b
  simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  unfold code
  rcases Nat.lt_trichotomy a.length b.length with h | h | h
  · have : 2 ^ (a.length + 1) ≤ 2 ^ b.length := Nat.pow_le_pow_right (by decide) h
    constructor <;> intro x <;> omega
  · rw [h] at pa ⊢
    constructor <;> intro x <;> omega
  · have : 2 ^ (b.length + 1) ≤ 2 ^ a.length := Nat.pow_le_pow_right (by decide) h
    constructor <;> intro x <;> omega

/-- `covers`: comparing with the leading bits of a fresh code tests for a prefix. -/
theorem covers_iff {w : Nat} {p s : Bits} (h : p.length < w) (hs : w ≤ s.length + 1) :
    p <+: s ↔ code w (s.take (w - 1)) / 2 ^ (w - 1 - codeBits w (code w p)) =
      code w p + 2 ^ (p.length + 1) - 2 ^ w := by
  have := pow_facts h
  have tl : (s.take (w - 1)).length = w - 1 := by simp; omega
  have e1 : code w p + 2 ^ (p.length + 1) - 2 ^ w = val p := by unfold code; omega
  have e2 : code w (s.take (w - 1)) = val (s.take (w - 1)) := by
    unfold code; rw [tl, show w - 1 + 1 = w by omega]; omega
  rw [e1, e2, codeBits_code h]
  have := prefix_iff_val (p := p) (s := s.take (w - 1)) (by omega)
  rw [tl] at this
  rw [← this]
  constructor
  · intro hp
    rw [List.prefix_iff_eq_take] at hp ⊢
    rw [List.take_take, Nat.min_eq_left (by omega)]; exact hp
  · exact fun hp => hp.trans (List.take_prefix _ _)

/-- `sacrifice`: the first remembered bit selects the child, the rest is encoded
again, possibly for wider slots. No remembered bit is made up. -/
def sacrificeCode (w to c : Nat) : Nat × Option Nat :=
  let m := codeBits w c
  (c / 2 ^ (m - 1) % 2,
    if m = 1 then none else some (2 ^ to - 2 ^ m + c % 2 ^ (m - 1)))

theorem sacrifice_code {w to : Nat} {b : Bool} {t : Bits} (h : t.length + 1 < w) :
    sacrificeCode w to (code w (b :: t)) =
      (b.toNat, if t = [] then none else some (code to t)) := by
  have hl : (b :: t).length < w := by simpa using h
  have vt := val_lt t
  obtain ⟨k, hk⟩ : ∃ k, w = t.length + 2 + k := ⟨w - (t.length + 2), by omega⟩
  have e : code w (b :: t) =
      2 ^ t.length * (2 * (2 * 2 ^ k - 2) + b.toNat) + val t := by
    unfold code
    rw [val_cons, List.length_cons, hk, Nat.pow_add, Nat.pow_add _ t.length 2]
    have : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ k = x + 1 := ⟨2 ^ k - 1, by omega⟩
    rw [hx, show 2 * (x + 1) - 2 = 2 * x by omega, Nat.pow_succ, Nat.pow_succ]
    generalize 2 ^ t.length = y
    rw [show y * 2 ^ 2 * (x + 1) = y * 2 * 2 + y * (4 * x) by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]; omega]
    rw [Nat.mul_add, show 2 * (2 * x) = 4 * x by omega, Nat.mul_comm b.toNat]
    omega
  unfold sacrificeCode
  rw [codeBits_code hl]
  simp only [List.length_cons, Nat.add_sub_cancel]
  have q : code w (b :: t) / 2 ^ t.length = 2 * (2 * 2 ^ k - 2) + b.toNat := by
    rw [e, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt vt, Nat.add_zero]
  have r : code w (b :: t) % 2 ^ t.length = val t := by
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt vt]
  rw [q, r]
  refine Prod.ext ?_ ?_
  · cases b <;> simp <;> omega
  · by_cases ht : t = []
    · simp [ht]
    · have : t.length ≠ 0 := fun x => ht (List.eq_nil_of_length_eq_zero x)
      simp [ht, this, code]

/-! ### Counted entries -/

/-- Base `2^w` digits, most significant first; zero has none. -/
def digits (w : Nat) (hw : 0 < w) (v : Nat) : List Nat :=
  if _h : v = 0 then [] else digits w hw (v / 2 ^ w) ++ [v % 2 ^ w]
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))

def undigits (w : Nat) (l : List Nat) : Nat := l.foldl (fun x d => x * 2 ^ w + d) 0

theorem undigits_digits (w : Nat) (hw : 0 < w) (v : Nat) : undigits w (digits w hw v) = v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    unfold digits
    split
    · rename_i h; subst h; rfl
    · rename_i h
      have := ih (v / 2 ^ w) (Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega)))
      unfold undigits at this ⊢
      rw [List.foldl_append, this]
      simp only [List.foldl_cons, List.foldl_nil]
      exact Nat.div_add_mod' v (2 ^ w)

theorem digits_length (w : Nat) (hw : 0 < w) (k v : Nat) (h : v < 2 ^ (w * k)) :
    (digits w hw v).length ≤ k := by
  induction k generalizing v with
  | zero => simp at h; subst h; unfold digits; simp
  | succ k ih =>
    unfold digits
    split
    · simp
    · have : v / 2 ^ w < 2 ^ (w * k) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]; rwa [Nat.mul_succ, Nat.add_comm] at h
      have := ih _ this
      simp; omega

theorem digits_lt (w : Nat) (hw : 0 < w) (v : Nat) : ∀ d ∈ digits w hw v, d < 2 ^ w := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    unfold digits
    split
    · simp
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact ih _ (Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))) d hd
      · simp at hd; subst hd; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `encode_entry`: one or two copies as they are, more as three copies, a digit
count and `n - 3`. -/
def encodeEntry (w : Nat) (hw : 0 < w) (c n : Nat) : List Nat :=
  if n < 3 then List.replicate n c
  else c :: c :: c :: (digits w hw (n - 3)).length :: digits w hw (n - 3)

/-- `decode_entry`: the entry's code, count and the remaining slots. -/
def decodeEntry (w : Nat) : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | [c] => some (c, 1, [])
  | c :: d :: rest =>
    if d ≠ c then some (c, 1, d :: rest)
    else match rest with
      | [] => some (c, 2, [])
      | e :: rest =>
        if e ≠ c then some (c, 2, e :: rest)
        else match rest with
          | [] => none
          | k :: rest =>
            if rest.length < k then none
            else some (c, undigits w (rest.take k) + 3, rest.drop k)

theorem counter_roundtrip {w : Nat} (hw : 0 < w) (c n : Nat) (hn : 0 < n) (rest : List Nat)
    (next : ∀ d ∈ rest.head?, d ≠ c) :
    decodeEntry w (encodeEntry w hw c n ++ rest) = some (c, n, rest) := by
  unfold encodeEntry
  split
  · rename_i h
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · match rest with
      | [] => rfl
      | d :: rest => simp at next; simp [decodeEntry, next]
    · match rest with
      | [] => simp [decodeEntry, List.replicate]
      | d :: rest => simp at next; simp [decodeEntry, List.replicate, next]
  · simp [decodeEntry, undigits_digits]; omega

/-- Counts up to `2^60` need at most 15 digits, which itself fits any slot. -/
theorem digit_count_fits {w n : Nat} (hw : 4 ≤ w) (hn : n ≤ 2 ^ 60) :
    (digits w (by omega) (n - 3)).length < 2 ^ w := by
  have : (digits w (by omega) (n - 3)).length ≤ 15 := by
    apply digits_length
    have : 2 ^ 60 ≤ 2 ^ (w * 15) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

theorem decode_consumes_positive {w : Nat} {l rest : List Nat} {c n : Nat}
    (h : decodeEntry w l = some (c, n, rest)) : 0 < n ∧ rest.length < l.length := by
  unfold decodeEntry at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h; simp
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h; simp
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; simp
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h; simp
        · split at h
          · simp at h
          · split at h
            · simp at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, rfl⟩ := h
              simp only [List.length_drop, List.length_cons]; omega

/-! ### Marker sections -/

def varint (w : Nat) (hw : 2 ≤ w) (v : Nat) : List Nat :=
  if _h : v < 2 ^ (w - 1) then [v]
  else (2 ^ (w - 1) + v % 2 ^ (w - 1)) :: varint w hw (v / 2 ^ (w - 1))
termination_by v
decreasing_by
  have := Nat.two_pow_pos (w - 1)
  exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))

def takeVarint (w : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | d :: rest =>
    if d < 2 ^ (w - 1) then some (d, rest)
    else (takeVarint w rest).map fun (v, rest) => (d % 2 ^ (w - 1) + 2 ^ (w - 1) * v, rest)

theorem varint_roundtrip {w : Nat} (hw : 2 ≤ w) (v : Nat) (rest : List Nat) :
    takeVarint w (varint w hw v ++ rest) = some (v, rest) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    have pos := Nat.two_pow_pos (w - 1)
    unfold varint
    split
    · rename_i h; simp [takeVarint, h]
    · have := ih (v / 2 ^ (w - 1))
        (Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega)))
      simp only [List.cons_append, takeVarint, this]
      rw [ite_eq_right (by omega)]
      simp only [Option.map_some, Nat.add_mod_left, Nat.mod_mod, Nat.mod_add_div]

theorem varint_length {w : Nat} (hw : 2 ≤ w) (v : Nat) : 1 ≤ (varint w hw v).length := by
  unfold varint; split <;> simp

def pack (w x y : Nat) := x * 2 ^ (w - w / 2) + y

theorem unpack {w x y : Nat} (hy : y < 2 ^ (w - w / 2)) :
    pack w x y / 2 ^ (w - w / 2) = x ∧ pack w x y % 2 ^ (w - w / 2) = y := by
  unfold pack
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy]; rfl
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

/-- `Marks::encode`, same cases in the same order. -/
def encodeFields (w : Nat) (hw : 2 ≤ w) (s e i d : Nat) : List Nat :=
  if s = 0 ∧ e = 0 ∧ i = 0 ∧ d = 0 then []
  else if s = 0 ∧ e = 0 ∧ i = 1 ∧ d = 0 then [midCode w]
  else if s = 0 ∧ e = 1 ∧ i = 0 ∧ d = 0 then [endCode w]
  else if s = 1 ∧ e = 0 ∧ i = 0 ∧ d = 0 then [midCode w, endCode w]
  else if s = 0 ∧ e = 1 ∧ i = 1 ∧ d = 0 then [endCode w, midCode w]
  else if s = 0 ∧ e = 0 ∧ i = 2 ∧ d = 0 then [midCode w, midCode w]
  else if s = 0 ∧ e = 2 ∧ i = 0 ∧ d = 0 then [endCode w, endCode w]
  else if s = 0 ∧ d = 0 then
    if e < 2 ^ w ∧ i < 2 ^ w then [endCode w, e, i]
    else endCode w :: (varint w hw e ++ varint w hw i)
  else if d = 0 ∧ s < 2 ^ w ∧ e < 2 ^ (w / 2) ∧ i < 2 ^ (w - w / 2) then
    [midCode w, s, pack w e i]
  else if s = 0 ∧ i = 0 ∧ e < 2 ^ (w / 2) ∧ d < 2 ^ (w - w / 2) then
    [midCode w, 0, pack w e d]
  else if d = 0 ∧ s < 2 ^ w ∧ e < 2 ^ w ∧ i < 2 ^ w then [midCode w, s, e, i]
  else if s = 0 ∧ e < 2 ^ (w / 2) ∧ d < 2 ^ (w - w / 2) ∧ i < 2 ^ w then
    [midCode w, 0, pack w e d, i]
  else midCode w :: (varint w hw s ++ (varint w hw e ++ (varint w hw i ++ varint w hw d)))

def encodeMarks (w : Nat) (hw : 2 ≤ w) (m : Marks) : List Nat :=
  encodeFields w hw m.singles m.ends m.inside m.drops

/-- `Marks::decode` for a section that extends to the end of its run. -/
def decodeMarks (w : Nat) (l : List Nat) : Option Marks :=
  let b := endCode w
  let c := midCode w
  let lo := 2 ^ (w - w / 2)
  match l with
  | [] => none
  | first :: rest =>
    if first < c then none
    else match rest with
    | [] => some (if first = c then ⟨0, 0, 1, 0⟩ else ⟨0, 1, 0, 0⟩)
    | [y] =>
      if first ≠ b ∧ y = b then some ⟨1, 0, 0, 0⟩
      else if first = b ∧ y = c then some ⟨0, 1, 1, 0⟩
      else if first ≠ b ∧ y = c then some ⟨0, 0, 2, 0⟩
      else if first = b ∧ y = b then some ⟨0, 2, 0, 0⟩
      else none
    | [y, z] =>
      if first = b then some ⟨0, y, z, 0⟩
      else if 0 < y then some ⟨y, z / lo, z % lo, 0⟩
      else some ⟨0, z / lo, 0, z % lo⟩
    | x :: y :: z :: more =>
      if more = [] ∧ first = c then
        if 0 < x then some ⟨x, y, z, 0⟩ else some ⟨0, y / lo, z, y % lo⟩
      else if first = b then do
        let (e, rest) ← takeVarint w rest
        let (i, rest) ← takeVarint w rest
        if rest = [] then some ⟨0, e, i, 0⟩ else none
      else do
        let (s, rest) ← takeVarint w rest
        let (e, rest) ← takeVarint w rest
        let (i, rest) ← takeVarint w rest
        let (d, rest) ← takeVarint w rest
        if rest = [] then some ⟨s, e, i, d⟩ else none

theorem varint_long {w v : Nat} (hw : 2 ≤ w) (h : 2 ^ w ≤ v) :
    2 ≤ (varint w hw v).length := by
  have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  unfold varint
  rw [dite_eq_right (by omega)]
  have := varint_length hw (v / 2 ^ (w - 1))
  simp; omega

theorem markers_roundtrip {w : Nat} (hw : 4 ≤ w) (m : Marks) (hm : m ≠ {}) :
    decodeMarks w (encodeMarks w (by omega) m) = some m := by
  have h16 : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have bc : endCode w ≠ midCode w := by unfold endCode midCode; omega
  have cb : midCode w ≠ endCode w := bc.symm
  have b1 : ¬ endCode w < midCode w := by unfold endCode midCode; omega
  obtain ⟨s, e, i, d⟩ := m
  unfold encodeMarks encodeFields
  simp only []
  rw [ite_eq_right (by rintro ⟨rfl, rfl, rfl, rfl⟩; exact hm rfl)]
  by_cases c1 : s = 0 ∧ e = 0 ∧ i = 1 ∧ d = 0
  · rw [ite_eq_left c1]; obtain ⟨rfl, rfl, rfl, rfl⟩ := c1; simp [decodeMarks]
  rw [ite_eq_right c1]
  by_cases c2 : s = 0 ∧ e = 1 ∧ i = 0 ∧ d = 0
  · rw [ite_eq_left c2]; obtain ⟨rfl, rfl, rfl, rfl⟩ := c2; simp [decodeMarks, b1, bc]
  rw [ite_eq_right c2]
  by_cases c3 : s = 1 ∧ e = 0 ∧ i = 0 ∧ d = 0
  · rw [ite_eq_left c3]; obtain ⟨rfl, rfl, rfl, rfl⟩ := c3; simp [decodeMarks, cb]
  rw [ite_eq_right c3]
  by_cases c4 : s = 0 ∧ e = 1 ∧ i = 1 ∧ d = 0
  · rw [ite_eq_left c4]; obtain ⟨rfl, rfl, rfl, rfl⟩ := c4; simp [decodeMarks, b1, cb]
  rw [ite_eq_right c4]
  by_cases c5 : s = 0 ∧ e = 0 ∧ i = 2 ∧ d = 0
  · rw [ite_eq_left c5]; obtain ⟨rfl, rfl, rfl, rfl⟩ := c5; simp [decodeMarks, cb]
  rw [ite_eq_right c5]
  by_cases c6 : s = 0 ∧ e = 2 ∧ i = 0 ∧ d = 0
  · rw [ite_eq_left c6]; obtain ⟨rfl, rfl, rfl, rfl⟩ := c6; simp [decodeMarks, b1, bc]
  rw [ite_eq_right c6]
  by_cases c7 : s = 0 ∧ d = 0
  · rw [ite_eq_left c7]
    obtain ⟨rfl, rfl⟩ := c7
    by_cases h : e < 2 ^ w ∧ i < 2 ^ w
    · rw [ite_eq_left h]; simp [decodeMarks, b1]
    · -- two varints after `B`
      rw [ite_eq_right h]
      have l1 := varint_length (w := w) (by omega) e
      have l2 := varint_length (w := w) (by omega) i
      have l3 : 3 ≤ (varint w (by omega) e ++ varint w (by omega) i).length := by
        rw [List.length_append]
        by_cases he : 2 ^ w ≤ e
        · have := varint_long (w := w) (by omega) he; omega
        · have := varint_long (w := w) (v := i) (by omega) (by omega); omega
      have r := varint_roundtrip (w := w) (by omega) e (varint w (by omega) i)
      have r2 := varint_roundtrip (w := w) (by omega) i []
      rw [List.append_nil] at r2
      generalize varint w (by omega) e ++ varint w (by omega) i = l at *
      match l, l3 with
      | x :: y :: z :: more, _ => simp [decodeMarks, b1, bc, r, r2]
  rw [ite_eq_right c7]
  have spos : d = 0 → 0 < s := fun h => by
    rcases Nat.eq_zero_or_pos s with h' | h'
    · exact absurd ⟨h', h⟩ c7
    · exact h'
  by_cases c8 : d = 0 ∧ s < 2 ^ w ∧ e < 2 ^ (w / 2) ∧ i < 2 ^ (w - w / 2)
  · rw [ite_eq_left c8]
    obtain ⟨rfl, _, _, hi⟩ := c8
    have u := unpack (w := w) (x := e) hi
    simp [decodeMarks, cb, spos rfl, u]
  rw [ite_eq_right c8]
  by_cases c9 : s = 0 ∧ i = 0 ∧ e < 2 ^ (w / 2) ∧ d < 2 ^ (w - w / 2)
  · rw [ite_eq_left c9]
    obtain ⟨rfl, rfl, _, hd⟩ := c9
    have u := unpack (w := w) (x := e) hd
    simp [decodeMarks, cb, u]
  rw [ite_eq_right c9]
  by_cases c10 : d = 0 ∧ s < 2 ^ w ∧ e < 2 ^ w ∧ i < 2 ^ w
  · rw [ite_eq_left c10]
    obtain ⟨rfl, _⟩ := c10
    simp [decodeMarks, spos rfl]
  rw [ite_eq_right c10]
  by_cases c11 : s = 0 ∧ e < 2 ^ (w / 2) ∧ d < 2 ^ (w - w / 2) ∧ i < 2 ^ w
  · rw [ite_eq_left c11]
    obtain ⟨rfl, _, hd, _⟩ := c11
    have u := unpack (w := w) (x := e) hd
    simp [decodeMarks, u]
  rw [ite_eq_right c11]
  have l1 := varint_length (w := w) (by omega) s
  have l2 := varint_length (w := w) (by omega) e
  have l3 := varint_length (w := w) (by omega) i
  have l4 := varint_length (w := w) (by omega) d
  have r1 := varint_roundtrip (w := w) (by omega) s
    (varint w (by omega) e ++ (varint w (by omega) i ++ varint w (by omega) d))
  have r2 := varint_roundtrip (w := w) (by omega) e
    (varint w (by omega) i ++ varint w (by omega) d)
  have r3 := varint_roundtrip (w := w) (by omega) i (varint w (by omega) d)
  have r4 := varint_roundtrip (w := w) (by omega) d []
  rw [List.append_nil] at r4
  have l5 : 4 ≤ (varint w (by omega) s ++ (varint w (by omega) e ++
      (varint w (by omega) i ++ varint w (by omega) d))).length := by
    simp only [List.length_append]; omega
  generalize varint w (by omega) s ++ (varint w (by omega) e ++
      (varint w (by omega) i ++ varint w (by omega) d)) = l at *
  match l, l5 with
  | x :: y :: z :: a :: more, _ => simp [decodeMarks, cb, r1, r2, r3, r4]

theorem marks_start {w : Nat} (hw : 2 ≤ w) (m : Marks) :
    ∀ x ∈ (encodeMarks w hw m).head?, midCode w ≤ x := by
  have h : midCode w ≤ endCode w := by unfold endCode midCode; omega
  have pick : ∀ (c : Prop) [Decidable c] (a b : List Nat),
      (∀ x ∈ a.head?, midCode w ≤ x) → (∀ x ∈ b.head?, midCode w ≤ x) →
      ∀ x ∈ (if c then a else b).head?, midCode w ≤ x := by
    intro c _ a b ha hb; split <;> assumption
  unfold encodeMarks encodeFields
  repeat' apply pick
  all_goals simp [h]

/-! ### Whole runs -/

/-- Adjacent equal codes become one counted entry. -/
def group : List Nat → List (Nat × Nat)
  | [] => []
  | c :: l => match group l with
    | (d, n) :: g => if d = c then (c, n + 1) :: g else (c, 1) :: (d, n) :: g
    | [] => [(c, 1)]

def ungroup (g : List (Nat × Nat)) : List Nat := g.flatMap fun x => List.replicate x.2 x.1

theorem ungroup_group (l : List Nat) : ungroup (group l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [group]
    split
    · rename_i d n g h
      rw [h] at ih
      split
      · rename_i e; subst e
        rw [← ih]; simp [ungroup, List.replicate_succ]
      · rw [← ih]; simp [ungroup]
    · rename_i h; rw [h] at ih; rw [← ih]; simp [ungroup]

/-- Neighbouring groups differ and none is empty. -/
def Grouped : List (Nat × Nat) → Prop
  | [] => True
  | (c, n) :: g => 0 < n ∧ (∀ x ∈ g.head?, x.1 ≠ c) ∧ Grouped g

theorem grouped_group (l : List Nat) : Grouped (group l) := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    simp only [group]
    split
    · rename_i d n g h
      rw [h] at ih
      split
      · rename_i e; subst e; exact ⟨by omega, ih.2.1, ih.2.2⟩
      · rename_i e; exact ⟨by omega, by simpa using e, ih⟩
    · exact ⟨by omega, by simp, trivial⟩

theorem group_codes (l : List Nat) : ∀ x ∈ group l, x.1 ∈ l := by
  intro x hx
  have g := grouped_group l
  have u := ungroup_group l
  have pos : ∀ (g : List (Nat × Nat)), Grouped g → ∀ x ∈ g, 0 < x.2 := by
    intro g
    induction g with
    | nil => simp
    | cons a g ih =>
      intro hg x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg.1
      · exact ih hg.2.2 x hx
  rw [← u]
  simp only [ungroup, List.mem_flatMap, List.mem_replicate]
  exact ⟨x, hx, by have := pos _ g x hx; omega, rfl⟩

def encodeGroups (w : Nat) (hw : 0 < w) (g : List (Nat × Nat)) : List Nat :=
  g.flatMap fun x => encodeEntry w hw x.1 x.2

/-- Slots of a run: counted entries, then the marker section. -/
def encodeRun (w : Nat) (hw : 2 ≤ w) (r : Run) : List Nat :=
  encodeGroups w (by omega) (group (r.entries.map (code w))) ++ encodeMarks w hw r.marks

/-- `Entries` followed by `Entries::marks`. -/
def decodeSlots (w : Nat) (l : List Nat) : Option (List (Nat × Nat) × Marks) :=
  match l with
  | [] => some ([], {})
  | c :: t =>
    if midCode w ≤ c then (decodeMarks w (c :: t)).map fun m => ([], m)
    else match _h : decodeEntry w (c :: t) with
      | none => none
      | some (c, n, rest) => (decodeSlots w rest).map fun (g, m) => ((c, n) :: g, m)
termination_by l.length
decreasing_by exact (decode_consumes_positive _h).2

def decodeRun (w : Nat) (l : List Nat) : Option Run :=
  (decodeSlots w l).map fun (g, m) => ⟨(ungroup g).map (decode w), m⟩

theorem encodeEntry_head {w : Nat} (hw : 0 < w) (c n : Nat) (hn : 0 < n) :
    ∃ t, encodeEntry w hw c n = c :: t := by
  unfold encodeEntry
  split
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨_, List.replicate_succ⟩
  · exact ⟨_, rfl⟩

theorem slots_roundtrip {w : Nat} (hw : 4 ≤ w) (m : Marks) (g : List (Nat × Nat))
    (hg : Grouped g) (hc : ∀ x ∈ g, x.1 < midCode w) :
    decodeSlots w (encodeGroups w (by omega) g ++ encodeMarks w (by omega) m) = some (g, m) := by
  induction g with
  | nil =>
    simp only [encodeGroups, List.flatMap_nil, List.nil_append]
    by_cases hm : m = {}
    · subst hm; unfold decodeSlots; simp [encodeMarks, encodeFields]
    · have r := markers_roundtrip hw m hm
      have s := marks_start (w := w) (by omega) m
      cases e : encodeMarks w (by omega) m with
      | nil => rw [e] at r; simp [decodeMarks] at r
      | cons c t =>
        rw [e] at r s
        unfold decodeSlots
        rw [ite_eq_left (s c (by simp)), r]; rfl
  | cons x g ih =>
    obtain ⟨c, n⟩ := x
    have ih := ih hg.2.2 (fun x hx => hc x (by simp [hx]))
    have hcc := hc (c, n) (by simp)
    simp only at hcc
    have next : ∀ d ∈ (encodeGroups w (by omega) g ++ encodeMarks w (by omega) m).head?, d ≠ c := by
      cases g with
      | nil =>
        intro d hd
        have := marks_start (w := w) (by omega) m d (by simpa [encodeGroups] using hd)
        omega
      | cons y g =>
        obtain ⟨t, ht⟩ := encodeEntry_head (w := w) (by omega) y.1 y.2 hg.2.2.1
        intro d hd
        simp only [encodeGroups, List.flatMap_cons, ht, List.cons_append, List.head?_cons,
          Option.mem_def, Option.some.injEq] at hd
        rw [← hd]; exact hg.2.1 y (by simp)
    have r := counter_roundtrip (w := w) (by omega) c n hg.1 _ next
    obtain ⟨t, ht⟩ := encodeEntry_head (w := w) (by omega) c n hg.1
    have e : encodeGroups w (by omega) ((c, n) :: g) ++ encodeMarks w (by omega) m =
        encodeEntry w (by omega) c n ++ (encodeGroups w (by omega) g ++
          encodeMarks w (by omega) m) := by simp [encodeGroups]
    rw [e]
    rw [ht, List.cons_append] at r ⊢
    unfold decodeSlots
    rw [ite_eq_right (by omega)]
    split
    · rename_i h; rw [r] at h; simp at h
    · rename_i c' n' rest h
      rw [r] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [ih]; rfl

/-- Reading back an encoded run gives the run. -/
theorem run_roundtrip {w : Nat} (hw : 4 ≤ w) (r : Run)
    (hr : ∀ p ∈ r.entries, p ≠ [] ∧ p.length < w) :
    decodeRun w (encodeRun w (by omega) r) = some r := by
  unfold decodeRun encodeRun
  rw [slots_roundtrip hw _ _ (grouped_group _) ?_]
  · simp only [Option.map_some, ungroup_group, List.map_map, Option.some.injEq]
    have : r.entries.map (decode w ∘ code w) = r.entries := by
      conv => rhs; rw [← List.map_id r.entries]
      exact List.map_congr_left fun p hp => decode_encode (hr p hp).2
    rw [this]
  · intro x hx
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (group_codes _ x hx)
    rw [← e]; exact marker_disjoint (hr p hp).1 (hr p hp).2

theorem encodeRun_eq_nil {w : Nat} (hw : 4 ≤ w) {r : Run} :
    encodeRun w (by omega) r = [] ↔ r = {} := by
  constructor
  · intro h
    have ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    have e : r.entries = [] := by
      cases he : r.entries with
      | nil => rfl
      | cons p t =>
        rw [he] at h1
        have g := grouped_group ((p :: t).map (code w))
        have u := ungroup_group ((p :: t).map (code w))
        cases hg : group ((p :: t).map (code w)) with
        | nil => rw [hg] at u; simp [ungroup] at u
        | cons x l =>
          rw [hg] at g h1
          obtain ⟨t, ht⟩ := encodeEntry_head (w := w) (by omega) x.1 x.2 g.1
          simp [encodeGroups, ht] at h1
    have m : r.marks = {} := by
      by_cases hm : r.marks = {}
      · exact hm
      · have := markers_roundtrip hw r.marks hm
        rw [h2] at this; simp [decodeMarks] at this
    cases r; simp_all
  · rintro rfl; simp [encodeRun, group, encodeGroups, encodeMarks, encodeFields]

/-! ### Packed slots

A unit's payload as one number, slot 0 in the lowest bits. -/

def getSlot (w x k : Nat) : Nat := x / 2 ^ (w * k) % 2 ^ w
def setSlot (w x k v : Nat) : Nat :=
  (x >>> (w * (k + 1))) <<< (w * (k + 1)) ||| v <<< (w * k) ||| x % 2 ^ (w * k)

theorem testBit_getSlot (w x k i : Nat) :
    (getSlot w x k).testBit i = (decide (i < w) && x.testBit (w * k + i)) := by
  simp [getSlot, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem testBit_setSlot {w x k v : Nat} (hv : v < 2 ^ w) (i : Nat) :
    (setSlot w x k v).testBit i =
      if w * k ≤ i ∧ i < w * (k + 1) then v.testBit (i - w * k) else x.testBit i := by
  have h : w * (k + 1) = w * k + w := Nat.mul_succ w k
  simp only [setSlot, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases h1 : i < w * k
  · have a : ¬ w * (k + 1) ≤ i := by omega
    have b : ¬ w * k ≤ i := by omega
    simp [h1, a, b]
  · by_cases h2 : i < w * (k + 1)
    · have a : ¬ w * (k + 1) ≤ i := by omega
      have b : w * k ≤ i := by omega
      simp [h1, h2, a, b]
    · have b : w * k ≤ i := by omega
      have : v.testBit (i - w * k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [Nat.not_lt] at h2
      simp [h1, h2, b, this, Nat.add_sub_cancel' h2]

theorem packed_set_get {w x k v : Nat} (hv : v < 2 ^ w) : getSlot w (setSlot w x k v) k = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getSlot, testBit_setSlot hv]
  have h : w * (k + 1) = w * k + w := Nat.mul_succ w k
  by_cases hi : i < w
  · rw [ite_eq_left (by omega)]; simp [hi]
  · have : v.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, this]

theorem other_bits_unchanged {w x k v j : Nat} (hv : v < 2 ^ w) (hj : j ≠ k) :
    getSlot w (setSlot w x k v) j = getSlot w x j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getSlot, testBit_getSlot, testBit_setSlot hv]
  by_cases hi : i < w
  · have : ¬ (w * k ≤ w * j + i ∧ w * j + i < w * (k + 1)) := by
      rcases Nat.lt_or_gt_of_ne hj with h | h
      · have := Nat.mul_le_mul_left w (show j + 1 ≤ k from h)
        rw [Nat.mul_succ] at this; omega
      · have := Nat.mul_le_mul_left w (show k + 1 ≤ j from h)
        omega
    rw [ite_eq_right this]
  · simp [hi]

/-- `widen_block` copies slot by slot into wider slots. -/
def widen (w w' x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => setSlot w' (widen w w' x n) n (getSlot w x n)

/-- Values survive widening; only a later doubling encodes entries anew. -/
theorem widen_refines {w w' x n k : Nat} (hw : w ≤ w') (hk : k < n) :
    getSlot w' (widen w w' x n) k = getSlot w x k := by
  have lt : ∀ k, getSlot w x k < 2 ^ w' := fun k =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hw)
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [widen]
    by_cases e : k = n
    · subst e; exact packed_set_get (lt _)
    · rw [other_bits_unchanged (lt _) e]; exact ih (by omega)

/-- A wider code still remembers exactly the same bits. -/
theorem widen_preserves_known_bits {w w' : Nat} {p : Bits} (h : p.length < w) (hw : w ≤ w') :
    decode w' (code w' (decode w (code w p))) = decode w (code w p) := by
  rw [decode_encode h, decode_encode (by omega)]
end Zeno
