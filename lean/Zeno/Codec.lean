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

/-! ### Lowering the ends of a stored section -/

/-- Writes `v` over the varint in front, digit for digit. -/
def putVarint (w : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | v, d :: rest =>
    if d < 2 ^ (w - 1) then v :: rest
    else (2 ^ (w - 1) + v % 2 ^ (w - 1)) :: putVarint w (v / 2 ^ (w - 1)) rest

/-- Rewrites what follows the varint in front. -/
def afterVarint (w : Nat) (f : List Nat → List Nat) : List Nat → List Nat
  | [] => []
  | d :: rest => if d < 2 ^ (w - 1) then d :: f rest else d :: afterVarint w f rest

/-- `codec::lower_ends`, same cases. -/
def lowerEnds (w e : Nat) (l : List Nat) : List Nat :=
  let b := endCode w
  let c := midCode w
  let keep := fun k x => if x = b ∧ e ≤ k then c else x
  let repack := fun z => pack w e (z % 2 ^ (w - w / 2))
  match l with
  | [] => []
  | [x] => [keep 0 x]
  | [x, y] => [keep 0 x, keep 1 y]
  | [x, y, z] => if x = b then [x, e, z] else [x, y, repack z]
  | x :: y :: z :: t :: more =>
    if more = [] ∧ x = c then
      if 0 < y then [x, y, e, t] else [x, y, repack z, t]
    else if x = b then x :: putVarint w e (y :: z :: t :: more)
    else x :: afterVarint w (putVarint w e) (y :: z :: t :: more)

theorem putVarint_refines {w v u : Nat} {l rest : List Nat} (hw : 1 ≤ w)
    (h : takeVarint w l = some (u, rest)) (hv : v ≤ u) (hl : ∀ x ∈ l, x < 2 ^ w) :
    takeVarint w (putVarint w v l) = some (v, rest) ∧
      (putVarint w v l).length = l.length ∧ ∀ x ∈ putVarint w v l, x < 2 ^ w := by
  have pos := Nat.two_pow_pos (w - 1)
  have dbl : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  induction l generalizing v u with
  | nil => simp [takeVarint] at h
  | cons d l ih =>
    simp only [takeVarint] at h
    simp only [putVarint]
    split at h
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left hd]
      refine ⟨by simp [takeVarint]; omega, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hl x (by simp [hx])
    · rename_i hd
      cases ht : takeVarint w l with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨u', rest'⟩ := p
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hu, rfl⟩ := h
        have mu := Nat.mod_lt d pos
        have hv' : v / 2 ^ (w - 1) ≤ u' := by
          rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul, Nat.mul_comm u']
          omega
        have ih := ih ht hv' fun x hx => hl x (by simp [hx])
        rw [ite_eq_right hd]
        refine ⟨?_, by simp [ih.2.1], fun x hx => ?_⟩
        · simp only [takeVarint, ih.1]
          rw [ite_eq_right (by omega)]
          simp only [Option.map_some, Nat.add_mod_left, Nat.mod_mod, Nat.mod_add_div]
        · have mv := Nat.mod_lt v pos
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact ih.2.2 x hx

theorem afterVarint_refines {w u : Nat} {f : List Nat → List Nat} {l rest : List Nat}
    (h : takeVarint w l = some (u, rest)) (hf : (f rest).length = rest.length)
    (hr : ∀ x ∈ f rest, x < 2 ^ w) (hl : ∀ x ∈ l, x < 2 ^ w) :
    takeVarint w (afterVarint w f l) = some (u, f rest) ∧
      (afterVarint w f l).length = l.length ∧ ∀ x ∈ afterVarint w f l, x < 2 ^ w := by
  induction l generalizing u with
  | nil => simp [takeVarint] at h
  | cons d l ih =>
    have hd' := hl d (by simp)
    simp only [takeVarint] at h
    simp only [afterVarint]
    split at h
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left hd]
      refine ⟨by simp [takeVarint, hd], by simp [hf], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd'
      · exact hr x hx
    · rename_i hd
      cases ht : takeVarint w l with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨u', rest'⟩ := p
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := ih ht fun x hx => hl x (by simp [hx])
        rw [ite_eq_right hd]
        refine ⟨by simp [takeVarint, hd, ih.1], by simp [ih.2.1], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hd'
        · exact ih.2.2 x hx

theorem takeVarint_mem {w u : Nat} {l rest : List Nat} (h : takeVarint w l = some (u, rest)) :
    ∀ x ∈ rest, x ∈ l := by
  induction l generalizing u with
  | nil => simp [takeVarint] at h
  | cons d l ih =>
    simp only [takeVarint] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      intro x hx; simp [hx]
    · cases ht : takeVarint w l with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨u', rest'⟩ := p
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        intro x hx; simp [ih ht x hx]

/-- Fewer ends fit where the old section was, any number of times in a row. Only the
inside count may change with them, and only upwards; `recount_refines` allows that. -/
theorem lower_ends_refines {w e : Nat} (hw : 4 ≤ w) {l : List Nat} {m : Marks}
    (hl : ∀ x ∈ l, x < 2 ^ w) (h : decodeMarks w l = some m) (he : e < m.ends) :
    ∃ i, m.inside ≤ i ∧ decodeMarks w (lowerEnds w e l) = some { m with ends := e, inside := i } ∧
      (lowerEnds w e l).length = l.length ∧ ∀ x ∈ lowerEnds w e l, x < 2 ^ w := by
  have h16 : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have bc : endCode w ≠ midCode w := by unfold endCode midCode; omega
  have b1 : ¬ endCode w < midCode w := by unfold endCode midCode; omega
  have bb : endCode w < 2 ^ w := by unfold endCode; omega
  have cc : midCode w < 2 ^ w := by unfold midCode; omega
  have two : ∀ x, x < 2 ^ w → ¬ x < midCode w → x = endCode w ∨ x = midCode w := by
    intro x; unfold endCode midCode; omega
  have re : ∀ z, z < 2 ^ w → e < z / 2 ^ (w - w / 2) →
      pack w e (z % 2 ^ (w - w / 2)) < 2 ^ w := by
    intro z hz hq
    have a := Nat.div_add_mod z (2 ^ (w - w / 2))
    have b := Nat.mul_le_mul_left (2 ^ (w - w / 2)) (Nat.le_of_lt hq)
    unfold pack
    rw [Nat.mul_comm]
    omega
  have un : ∀ z, pack w e (z % 2 ^ (w - w / 2)) / 2 ^ (w - w / 2) = e ∧
      pack w e (z % 2 ^ (w - w / 2)) % 2 ^ (w - w / 2) = z % 2 ^ (w - w / 2) :=
    fun z => unpack (Nat.mod_lt _ (Nat.two_pow_pos _))
  match l, hl, h with
  | [], _, h => simp [decodeMarks] at h
  | [x], hl, h =>
    simp only [decodeMarks] at h
    split at h
    · simp at h
    rename_i hx
    rcases two x (hl x (by simp)) hx with rfl | rfl
    · rw [ite_eq_right bc] at h
      simp only [Option.some.injEq] at h; subst h
      simp only at he
      obtain rfl : e = 0 := by omega
      exact ⟨1, by simp, by simp [lowerEnds, decodeMarks], by simp [lowerEnds],
        by simp [lowerEnds, cc]⟩
    · simp only [ite_true, Option.some.injEq] at h; subst h; simp at he
  | [x, y], hl, h =>
    simp only [decodeMarks] at h
    split at h
    · simp at h
    rename_i hx
    rcases two x (hl x (by simp)) hx with rfl | rfl
    · simp only [ne_eq, not_true_eq_false, false_and, ite_false, true_and] at h
      split at h
      · rename_i hy; subst hy
        simp only [Option.some.injEq] at h; subst h
        simp only at he
        obtain rfl : e = 0 := by omega
        refine ⟨2, by simp, ?_, by simp [lowerEnds], ?_⟩
        · simp [lowerEnds, decodeMarks, bc.symm]
        · simp [lowerEnds, cc, bc.symm]
      · split at h
        · rename_i hy; subst hy
          simp only [Option.some.injEq] at h; subst h
          simp only at he
          rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
          · refine ⟨2, by simp, ?_, by simp [lowerEnds], ?_⟩
            · simp [lowerEnds, decodeMarks, bc.symm]
            · simp [lowerEnds, cc]
          · refine ⟨1, by simp, ?_, by simp [lowerEnds], ?_⟩
            · simp [lowerEnds, decodeMarks, bc.symm, b1]
            · simp [lowerEnds, cc, bb]
        · simp at h
    · simp only [bc.symm, ne_eq, not_false_eq_true, true_and, false_and, ite_false] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp at he
      · split at h
        · simp only [Option.some.injEq] at h; subst h; simp at he
        · simp at h
  | [x, y, z], hl, h =>
    have hy := hl y (by simp)
    have hz := hl z (by simp)
    simp only [decodeMarks] at h
    split at h
    · simp at h
    rename_i hx
    rcases two x (hl x (by simp)) hx with rfl | rfl
    · simp only [ite_true, Option.some.injEq] at h; subst h
      simp only at he
      refine ⟨z, by simp, by simp [lowerEnds, decodeMarks, b1], by simp [lowerEnds], ?_⟩
      simp [lowerEnds, bb, hz]; omega
    · rw [ite_eq_right bc.symm] at h
      split at h
      · rename_i h0
        simp only [Option.some.injEq] at h; subst h
        simp only at he
        refine ⟨z % 2 ^ (w - w / 2), by simp, ?_, by simp [lowerEnds, bc.symm], ?_⟩
        · simp [lowerEnds, decodeMarks, bc.symm, h0, un z]
        · simp [lowerEnds, bc.symm, cc, hy, re z hz he]
      · rename_i h0
        simp only [Option.some.injEq] at h; subst h
        simp only at he
        refine ⟨0, by simp, ?_, by simp [lowerEnds, bc.symm], ?_⟩
        · simp [lowerEnds, decodeMarks, bc.symm, h0, un z]
        · simp [lowerEnds, bc.symm, cc, hy, re z hz he]
  | x :: y :: z :: t :: more, hl, h =>
    have hy := hl y (by simp)
    have hz := hl z (by simp)
    have ht := hl t (by simp)
    have tail : ∀ v ∈ y :: z :: t :: more, v < 2 ^ w := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    -- A list as long as this one is read by the same case.
    have again : ∀ l' : List Nat, l'.length = (y :: z :: t :: more).length →
        ∃ y' z' t' more', l' = y' :: z' :: t' :: more' ∧ (more' = [] ↔ more = []) := by
      intro l' hl'
      match l', hl' with
      | y' :: z' :: t' :: more', hl' =>
        refine ⟨y', z', t', more', rfl, ?_⟩
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
        simp only [List.length_cons] at hl'; omega
    simp only [decodeMarks] at h
    split at h
    · simp at h
    rename_i hx
    rcases two x (hl x (by simp)) hx with rfl | rfl
    · simp only [bc, and_false, ite_false, ite_true] at h
      cases h1 : takeVarint w (y :: z :: t :: more) with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨e0, r1⟩ := p
        simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
        cases h2 : takeVarint w r1 with
        | none => simp [h2] at h
        | some p =>
          obtain ⟨i0, r2⟩ := p
          simp only [h2, Option.bind_some] at h
          split at h
          · rename_i hr
            simp only [Option.some.injEq] at h; subst h
            simp only at he
            have pr := putVarint_refines (by omega) h1 (Nat.le_of_lt he) tail
            obtain ⟨y', z', t', more', eq, em⟩ := again _ pr.2.1
            refine ⟨i0, by simp, ?_, ?_, ?_⟩
            · simp only [lowerEnds, bc, and_false, ite_false, ite_true]
              rw [eq] at pr ⊢
              simp [decodeMarks, b1, bc, pr.1, h2, hr]
            · simp only [lowerEnds, bc, and_false, ite_false, ite_true, List.length_cons, pr.2.1]
            · simp only [lowerEnds, bc, and_false, ite_false, ite_true]
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv
              · exact bb
              · exact pr.2.2 v hv
          · simp at h
    · simp only [and_true] at h
      by_cases hm : more = []
      · subst hm
        simp only [ite_true] at h
        split at h
        · rename_i h0
          simp only [Option.some.injEq] at h; subst h
          simp only at he
          refine ⟨t, by simp, by simp [lowerEnds, decodeMarks, h0], by simp [lowerEnds, h0], ?_⟩
          simp [lowerEnds, h0, cc, hy, ht]; omega
        · rename_i h0
          simp only [Option.some.injEq] at h; subst h
          simp only at he
          refine ⟨t, by simp, by simp [lowerEnds, decodeMarks, h0, un z], by simp [lowerEnds, h0], ?_⟩
          simp [lowerEnds, h0, cc, hy, ht, re z hz he]
      · simp only [hm, bc.symm, ite_false] at h
        cases h1 : takeVarint w (y :: z :: t :: more) with
        | none => simp [h1] at h
        | some p =>
          obtain ⟨s0, r1⟩ := p
          simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
          cases h2 : takeVarint w r1 with
          | none => simp [h2] at h
          | some p =>
            obtain ⟨e0, r2⟩ := p
            simp only [h2, Option.bind_some] at h
            cases h3 : takeVarint w r2 with
            | none => simp [h3] at h
            | some p =>
              obtain ⟨i0, r3⟩ := p
              simp only [h3, Option.bind_some] at h
              cases h4 : takeVarint w r3 with
              | none => simp [h4] at h
              | some p =>
                obtain ⟨d0, r4⟩ := p
                simp only [h4, Option.bind_some] at h
                split at h
                · rename_i hr
                  simp only [Option.some.injEq] at h; subst h
                  simp only at he
                  have pr := putVarint_refines (by omega) h2 (Nat.le_of_lt he)
                    fun v hv => tail v (takeVarint_mem h1 v hv)
                  have ar := afterVarint_refines h1 pr.2.1 pr.2.2 tail
                  obtain ⟨y', z', t', more', eq, em⟩ := again _ ar.2.1
                  refine ⟨i0, by simp, ?_, ?_, ?_⟩
                  · simp only [lowerEnds, hm, bc.symm, false_and, ite_false]
                    rw [eq] at ar ⊢
                    simp [decodeMarks, bc.symm, em, hm, ar.1, pr.1, h3, h4, hr]
                  · simp only [lowerEnds, hm, bc.symm, false_and, ite_false, List.length_cons,
                      ar.2.1]
                  · simp only [lowerEnds, hm, bc.symm, false_and, ite_false]
                    intro v hv
                    rcases List.mem_cons.mp hv with rfl | hv
                    · exact cc
                    · exact ar.2.2 v hv
                · simp at h

theorem varint_mono {w : Nat} (hw : 2 ≤ w) {a b : Nat} (h : a ≤ b) :
    (varint w hw a).length ≤ (varint w hw b).length := by
  induction b using Nat.strongRecOn generalizing a with
  | _ b ih =>
    have pos := Nat.two_pow_pos (w - 1)
    unfold varint
    by_cases ha : a < 2 ^ (w - 1)
    · rw [dite_eq_left ha]; split <;> simp
    · rw [dite_eq_right ha, dite_eq_right (by omega)]
      have := ih (b / 2 ^ (w - 1)) (Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega)))
        (Nat.div_le_div_right h)
      simpa using this

theorem ite_length {p : Prop} [Decidable p] {a b : List Nat} {n : Nat}
    (h1 : p → a.length ≤ n) (h2 : b.length ≤ n) : (if p then a else b).length ≤ n := by
  by_cases h : p
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2

theorem length_ite {p : Prop} [Decidable p] {a b : List Nat} {n : Nat}
    (h1 : p → n ≤ a.length) (h2 : n ≤ b.length) : n ≤ (if p then a else b).length := by
  by_cases h : p
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2

/-- What fits a form with up to two slots takes no more than that. -/
theorem short_length {w : Nat} (hw : 2 ≤ w) {s e i n : Nat} (hn : n ≤ 2)
    (h : s = 0 ∧ e + i ≤ n ∨ n = 2 ∧ s ≤ 1 ∧ e = 0 ∧ i = 0) :
    (encodeFields w hw s e i 0).length ≤ n := by
  have z : encodeFields w hw 0 0 0 0 = [] := rfl
  have c : encodeFields w hw 0 0 1 0 = [midCode w] := rfl
  have b : encodeFields w hw 0 1 0 0 = [endCode w] := rfl
  have cb : encodeFields w hw 1 0 0 0 = [midCode w, endCode w] := rfl
  have bc : encodeFields w hw 0 1 1 0 = [endCode w, midCode w] := rfl
  have cc : encodeFields w hw 0 0 2 0 = [midCode w, midCode w] := rfl
  have bb : encodeFields w hw 0 2 0 0 = [endCode w, endCode w] := rfl
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, rfl, rfl⟩
  · have he : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
      first
      | omega
      | simp only [z, c, b, bc, cc, bb, List.length_cons, List.length_nil]; omega
  · have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · rw [z]; decide
    · rw [cb]; exact Nat.le_refl 2

/-- The same for the longer forms, in the order of `encodeFields`. -/
theorem long_length {w : Nat} (hw : 4 ≤ w) {s e i d n : Nat} (hn : 3 ≤ n)
    (h : s = 0 ∧ d = 0 ∧ e < 2 ^ w ∧ i < 2 ^ w ∨
      s = 0 ∧ d = 0 ∧ 1 + (varint w (by omega) e).length + (varint w (by omega) i).length ≤ n ∨
      d = 0 ∧ s < 2 ^ w ∧ e < 2 ^ (w / 2) ∧ i < 2 ^ (w - w / 2) ∨
      s = 0 ∧ i = 0 ∧ e < 2 ^ (w / 2) ∧ d < 2 ^ (w - w / 2) ∨
      4 ≤ n ∧ d = 0 ∧ s < 2 ^ w ∧ e < 2 ^ w ∧ i < 2 ^ w ∨
      4 ≤ n ∧ s = 0 ∧ e < 2 ^ (w / 2) ∧ d < 2 ^ (w - w / 2) ∧ i < 2 ^ w ∨
      4 ≤ n ∧ 1 + (varint w (by omega) s).length + (varint w (by omega) e).length +
        (varint w (by omega) i).length + (varint w (by omega) d).length ≤ n) :
    (encodeFields w (by omega) s e i d).length ≤ n := by
  have pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hhw : 2 ^ (w / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hlw : 2 ^ (w - w / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have n0 : 0 ≤ n := Nat.zero_le _
  have n1 : 1 ≤ n := by omega
  have n2 : 2 ≤ n := by omega
  unfold encodeFields
  refine ite_length (fun _ => n0) (ite_length (fun _ => n1) (ite_length (fun _ => n1)
    (ite_length (fun _ => n2) (ite_length (fun _ => n2) (ite_length (fun _ => n2)
    (ite_length (fun _ => n2) ?_))))))
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h | ⟨n4, h⟩ | ⟨n4, h⟩ | ⟨n4, h⟩
  · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h3]; exact hn
  · rw [ite_eq_left ⟨h1, h2⟩]
    refine ite_length (fun _ => hn) ?_
    simp only [List.length_cons, List.length_append]; omega
  · refine ite_length (fun _ => ?_) ?_
    · rw [ite_eq_left ⟨by omega, by omega⟩]; exact hn
    · rw [ite_eq_left ⟨h1, h2, h3, h4⟩]; exact hn
  · refine ite_length (fun _ => ?_) (ite_length (fun _ => hn) ?_)
    · rw [ite_eq_left ⟨by omega, by omega⟩]; exact hn
    · rw [ite_eq_left h]; exact hn
  · refine ite_length (fun _ => ?_) (ite_length (fun _ => hn) (ite_length (fun _ => hn) ?_))
    · rw [ite_eq_left ⟨by omega, by omega⟩]; exact hn
    · rw [ite_eq_left h]; exact n4
  · refine ite_length (fun _ => ?_) (ite_length (fun _ => hn) (ite_length (fun _ => hn)
      (ite_length (fun _ => n4) ?_)))
    · rw [ite_eq_left ⟨by omega, by omega⟩]; exact hn
    · rw [ite_eq_left h]; exact n4
  · refine ite_length (fun _ => ite_length (fun _ => hn) ?_) (ite_length (fun _ => hn)
      (ite_length (fun _ => hn) (ite_length (fun _ => n4) (ite_length (fun _ => n4) ?_))))
    all_goals simp only [List.length_cons, List.length_append]; omega

/-- Lower counts never need more slots, so what is left of a section fits where the
section was. -/
theorem lower_marks_fit {w : Nat} (hw : 4 ≤ w) {m m' : Marks} (hs : m'.singles ≤ m.singles)
    (he : m'.ends ≤ m.ends) (hi : m'.inside ≤ m.inside) (hd : m'.drops ≤ m.drops) :
    (encodeMarks w (by omega) m').length ≤ (encodeMarks w (by omega) m).length := by
  obtain ⟨s, e, i, d⟩ := m
  obtain ⟨s', e', i', d'⟩ := m'
  simp only at hs he hi hd
  simp only [encodeMarks]
  have short : ∀ n, n ≤ 2 → d = 0 → (s = 0 ∧ e + i ≤ n ∨ n = 2 ∧ s ≤ 1 ∧ e = 0 ∧ i = 0) →
      (encodeFields w (by omega) s' e' i' d').length ≤ n := by
    intro n hn h0 h
    obtain rfl : d' = 0 := by omega
    exact short_length _ hn (by omega)
  have ls := varint_mono (w := w) (by omega) hs
  have le := varint_mono (w := w) (by omega) he
  have li := varint_mono (w := w) (by omega) hi
  have ld := varint_mono (w := w) (by omega) hd
  have ls1 := varint_length (w := w) (by omega) s
  have le1 := varint_length (w := w) (by omega) e
  have li1 := varint_length (w := w) (by omega) i
  have ld1 := varint_length (w := w) (by omega) d
  conv => rhs; unfold encodeFields
  -- What fitted the old form still does.
  refine length_ite (fun h => short 0 (by omega) h.2.2.2 (by omega)) ?_
  refine length_ite (fun h => short 1 (by omega) h.2.2.2 (by omega)) ?_
  refine length_ite (fun h => short 1 (by omega) h.2.2.2 (by omega)) ?_
  refine length_ite (fun h => short 2 (by omega) h.2.2.2 (by omega)) ?_
  refine length_ite (fun h => short 2 (by omega) h.2.2.2 (by omega)) ?_
  refine length_ite (fun h => short 2 (by omega) h.2.2.2 (by omega)) ?_
  refine length_ite (fun h => short 2 (by omega) h.2.2.2 (by omega)) ?_
  clear short
  refine length_ite (fun a => length_ite (fun b => ?_) ?_) (length_ite (fun a => ?_)
    (length_ite (fun a => ?_) (length_ite (fun a => ?_) (length_ite (fun a => ?_) ?_))))
  · exact long_length hw (Nat.le_refl 3) (.inl (by omega))
  · have : (endCode w :: (varint w (by omega) e ++ varint w (by omega) i)).length =
        1 + (varint w (by omega) e).length + (varint w (by omega) i).length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [this]
    exact long_length hw (by omega) (.inr (.inl (by omega)))
  · exact long_length hw (Nat.le_refl 3) (.inr (.inr (.inl (by omega))))
  · exact long_length hw (Nat.le_refl 3) (.inr (.inr (.inr (.inl (by omega)))))
  · exact long_length hw (Nat.le_succ 3) (.inr (.inr (.inr (.inr (.inl
      ⟨Nat.le_refl 4, by omega⟩)))))
  · exact long_length hw (Nat.le_succ 3) (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨Nat.le_refl 4, by omega⟩))))))
  · have : (midCode w :: (varint w (by omega) s ++ (varint w (by omega) e ++
        (varint w (by omega) i ++ varint w (by omega) d)))).length =
        1 + (varint w (by omega) s).length + (varint w (by omega) e).length +
          (varint w (by omega) i).length + (varint w (by omega) d).length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [this]
    exact long_length hw (by omega) (.inr (.inr (.inr (.inr (.inr (.inr (by omega)))))))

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
