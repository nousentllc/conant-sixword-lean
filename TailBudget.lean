module
public import Std
@[expose] public section

namespace ReachBudget

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

theorem gain (n : Nat) (h : 5 ≤ n) : 2*n ≤ tri n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 5 ≤ n
    · rw [tri]
      specialize ih hn
      omega
    · have : n = 4 := by omega
      subst n
      decide

theorem mono (i k : Nat) (h : i ≤ k) : tri i ≤ tri k := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    by_cases e : i = k+1
    · rw [e]
      exact Nat.le_refl _
    · rw [tri]
      have := ih (by omega)
      omega

theorem cut (n k : Nat) (h : 5 ≤ n) (hk : n ≤ k) :
    n + n ≤ tri k := by
  have := gain n h
  have := mono n k hk
  omega

theorem aboveDiagonal (i k : Nat) (h : i < k) :
    tri i + (k-1) ≤ tri k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [tri]
    have := mono i k (by omega)
    omega

-- P t k means the coefficient in position k after t steps is below the threshold.
theorem transport (P : Nat → Nat → Prop) (R : Nat)
    (step : ∀ t k, R ≤ k → P t (k+1) → P (t+1) k)
    (t k : Nat) (hk : R ≤ k) (seed : P 0 (k+t)) : P t k := by
  induction t generalizing k with
  | zero => exact seed
  | succ t ih =>
    apply step t k hk
    apply ih (k+1) (by omega)
    rwa [show k+1+t = k+t.succ by omega]

end ReachBudget
