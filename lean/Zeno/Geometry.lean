import Zeno.Model
import Zeno.Schedule
/-! P1: quotient-to-slot mapping, growth monotonicity, directory layout. -/
namespace Zeno

/-- `⌈s * b / n⌉`, the only candidate preimage of slot `s`. -/
def unslot (b n s : Nat) := (s * b + (n - 1)) / n

theorem inverse_on_image {b n i : Nat} (hb : 0 < b) (hn : b ≤ n) :
    unslot b n (slot b n i) = i := by
  unfold unslot slot
  have h1 := Nat.div_mul_le_self (i * n) b
  have h2 := Nat.lt_div_mul_add (a := i * n) hb
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

/-- If the candidate does not map back to `s`, no quotient does. -/
theorem gap_rejected {b n s : Nat} (hb : 0 < b) (hn : b ≤ n)
    (h : slot b n (unslot b n s) ≠ s) (i : Nat) : slot b n i ≠ s := by
  intro e
  apply h
  rw [← e, inverse_on_image hb hn]

theorem epoch_monotone {b n n' : Nat} (h : n ≤ n') (i : Nat) :
    slot b n i ≤ slot b n' i :=
  Nat.div_le_div_right (Nat.mul_le_mul_left i h)

/-- Both children of a quotient live at or after its old slot. -/
theorem period_child_ge_old {b n i d : Nat} (hb : 0 < b) (hn : n ≤ 2 * b) :
    slot b n i ≤ slot (2 * b) (2 * b) (2 * i + d) := by
  rw [identity_slot (by omega)]
  have h : slot b n i ≤ i * 2 := by
    apply Nat.div_le_of_le_mul
    calc i * n ≤ i * (2 * b) := Nat.mul_le_mul_left i hn
      _ = b * (i * 2) := by rw [← Nat.mul_assoc, Nat.mul_comm]
  omega

theorem product_fits_u128 {i n : Nat} (hi : i < 2 ^ 40) (hn : n < 2 ^ 41) :
    i * n < 2 ^ 128 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hi hn) (by decide)

/-- The table inequality pins the slot count between `2^q` and `2^(q+1)`. -/
theorem slots_in_period {q r e n : Nat} (he : e < r)
    (lo : n ^ r ≤ 2 ^ (q * r + e)) (hi : 2 ^ (q * r + e) < (n + 1) ^ r) :
    2 ^ q ≤ n ∧ n < 2 ^ (q + 1) := by
  constructor
  · apply Nat.le_of_not_lt
    intro h
    have h1 : (n + 1) ^ r ≤ (2 ^ q) ^ r := Nat.pow_le_pow_left h r
    rw [← Nat.pow_mul] at h1
    have h2 : 2 ^ (q * r) ≤ 2 ^ (q * r + e) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · apply Nat.lt_of_not_le
    intro h
    have h1 : (2 ^ (q + 1)) ^ r ≤ n ^ r := Nat.pow_le_pow_left h r
    rw [← Nat.pow_mul, Nat.succ_mul] at h1
    have h2 : 2 ^ (q * r + e) < 2 ^ (q * r + r) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega

/-- Every committed row satisfies the hypotheses of the mapping theorems. -/
theorem schedule_sound {q r e n : Nat} (h : (q, r, e, n) ∈ scheduleRows) :
    2 ^ q ≤ n ∧ n < 2 ^ (q + 1) := by
  have := List.all_eq_true.mp schedule_rows_valid _ h
  simp only [rowOk, decide_eq_true_eq] at this
  exact slots_in_period this.1 this.2.1 this.2.2

/-! ### Directory. Level `l` holds `2^(l/2)` data blocks of `2^(l - l/2)` units. -/

def dirBase (l : Nat) := (2 + l % 2) * 2 ^ (l / 2) - 2
/-- Unit `u` as (level, block within level, unit within block). -/
def dirSplit (u : Nat) : Nat × Nat × Nat :=
  let j := u + 1
  let l := j.log2
  let b := l - l / 2
  (l, (j - 2 ^ l) / 2 ^ b, j % 2 ^ b)
def dirJoin (l inside off : Nat) := 2 ^ l + inside * 2 ^ (l - l / 2) + off - 1

theorem directory_decompose_inverse (u : Nat) :
    dirJoin (dirSplit u).1 (dirSplit u).2.1 (dirSplit u).2.2 = u := by
  simp only [dirSplit, dirJoin]
  have hle : 2 ^ (u + 1).log2 ≤ u + 1 := Nat.log2_self_le (by omega)
  generalize (u + 1).log2 = l at *
  have hd : 2 ^ (l - l / 2) ∣ 2 ^ l := Nat.pow_dvd_pow 2 (by omega)
  have hm : (u + 1) % 2 ^ (l - l / 2) = (u + 1 - 2 ^ l) % 2 ^ (l - l / 2) := by
    obtain ⟨k, hk⟩ := hd
    conv => lhs; rw [show u + 1 = (u + 1 - 2 ^ l) + 2 ^ l by omega, hk]
    rw [Nat.add_mul_mod_self_left, ← hk]
  rw [hm]
  have := Nat.div_add_mod' (u + 1 - 2 ^ l) (2 ^ (l - l / 2))
  omega

theorem directory_inside_lt (u : Nat) :
    (dirSplit u).2.1 < 2 ^ ((dirSplit u).1 / 2) ∧
    (dirSplit u).2.2 < 2 ^ ((dirSplit u).1 - (dirSplit u).1 / 2) := by
  simp only [dirSplit]
  have hlt : u + 1 < 2 ^ ((u + 1).log2 + 1) := Nat.lt_log2_self
  generalize (u + 1).log2 = l at *
  refine ⟨?_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, show l - l / 2 + l / 2 = l by omega]
  rw [Nat.pow_succ] at hlt
  omega

/-- Levels occupy consecutive directory ranges, so indices never collide. -/
theorem directory_levels_adjacent (l : Nat) :
    dirBase l + 2 ^ (l / 2) = dirBase (l + 1) := by
  unfold dirBase
  have hp := Nat.two_pow_pos (l / 2)
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · rw [show (l + 1) / 2 = l / 2 by omega, show (l + 1) % 2 = 1 by omega, h]
    omega
  · rw [show (l + 1) / 2 = l / 2 + 1 by omega, show (l + 1) % 2 = 0 by omega, h,
      Nat.pow_succ]
    omega

end Zeno
