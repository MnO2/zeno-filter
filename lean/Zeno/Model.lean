import Std
namespace Zeno
def slot (b n i : Nat) := i*n/b
theorem slot_lt {b n i : Nat} (hi : i < b) (hn : 0 < n) : slot b n i < n := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
  rw [Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right hi hn

theorem strict_slot {b n i j : Nat} (hb : 0 < b) (hn : b ≤ n) (h : i < j) :
    slot b n i < slot b n j := by
  have h1 := Nat.div_mul_le_self (i*n) b
  have h2 := Nat.mul_le_mul_right n (show i+1 ≤ j by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  apply (Nat.le_div_iff_mul_le hb).mpr
  unfold slot
  rw [Nat.succ_mul]
  omega

theorem identity_slot {b : Nat} (hb : 0 < b) (i : Nat) : slot b b i = i := by
  unfold slot
  exact Nat.mul_div_cancel i hb

theorem no_left {b n : Nat} (hb : 0 < b) (hn : b ≤ n) (i : Nat) : i ≤ slot b n i :=
  (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_le_mul_left i hn)

-- Bits in most-significant-first order. The represented prefix never changes.
theorem sacrifice (q f : List Bool) (bit : Bool) :
    (q ++ [bit]) ++ f = q ++ (bit :: f) := by simp

theorem void_cover (q : List Bool) (bit : Bool) (rest : List Bool) :
    q ++ bit :: rest = (q ++ [false]) ++ rest ∨
    q ++ bit :: rest = (q ++ [true]) ++ rest := by cases bit <;> simp

theorem token_swap (short extra rest : List Bool) :
    (short ++ extra) ++ rest = short ++ (extra ++ rest) := List.append_assoc .. 
end Zeno
