module
public import Operators
@[expose] public section
open Filter Six ReachBudget
namespace Reach
noncomputable section
def dy (r : ℕ) := ((1:ℝ)/2)^r
theorem dypos (r : ℕ) : 0 < dy r := by unfold dy; positivity

theorem dec (a n r : ℕ) (h : r ≤ n) : ‖(a:K) * 2^n‖ ≤ dy r := by
  rw [norm_mul, norm_pow, normTwo]
  have hh : ‖(a:K)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=2) a
  exact (mul_le_of_le_one_left (by positivity) hh).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

theorem diagJ (e : Bool) (n : ℕ) : poly (1+e.toNat) (n+1) (n+2) =
    (n+1)*2^n + (1+e.toNat)*2^(n+1) := by
  cases e <;> simp [poly, Finset.sum_range_succ, Nat.choose_one_right,
    show ¬n+1+2 ≤ n+2 by omega, show n+2-(n+1) = 1 by omega]

theorem diagP (e : Bool) (n : ℕ) : poly e.toNat n n = 2^n := by
  cases e <;> simp [poly]

theorem jdec (e : Bool) (k i r : ℕ) (hk : r+2 ≤ k) (hi : i ≤ k) :
    ‖j e k i‖ ≤ dy r := by
  unfold j
  split
  · rw [norm_zero]; exact (dypos r).le
  simp only [show i ≠ k+1 by omega, ↓reduceIte]
  split
  · omega
  rcases hi.eq_or_lt with h|h
  · subst i
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
    rw [Nat.sub_self, pow_zero, mul_one, show n+2-1 = n+1 by omega, diagJ]
    push_cast
    apply (Padic.nonarchimedean _ _).trans
    apply max_le
    · simpa using dec (n+1) n r (by omega)
    · simpa using dec (1+e.toNat) (n+1) r (by omega)
  · have := aboveDiagonal i k h
    exact dec _ _ _ (by omega)

theorem pdec (e : Bool) (k i r : ℕ) (hk : r+2 ≤ k) :
    ‖pull e k i‖ ≤ dy r := by
  unfold pull
  split
  · rw [norm_zero]; exact (dypos r).le
  rcases lt_trichotomy i k with h|h|h
  · have := aboveDiagonal i k h
    exact dec _ _ _ (by omega)
  · subst i
    rw [diagP, Nat.sub_self, pow_zero, mul_one]
    simpa using dec 1 k r (by omega)
  · have hp : poly e.toNat i k = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      simp [show ¬i+a ≤ k by omega]
    rw [hp, Nat.cast_zero, zero_mul, norm_zero]
    exact (dypos r).le
end
end Reach
