module
public import Shell
@[expose] public section
open Six
namespace Reach
noncomputable section

def point (row : Bool) (n k : ℕ) : Grid := if row then (n,k) else (k,n)
def along (row e f : Bool) := if row then f else e
def normal (row e f : Bool) := if row then e else f
def edge (row : Bool) (n k : ℕ) := k+row.toNat ≤ n
def slice (row : Bool) (x : F) (n k : ℕ) := x (point row n k)
def action (e : Bool) (u : ℕ → K) (k : ℕ) : K :=
  ∑ i ∈ Finset.range (k+2), j e k i * u i

theorem tensorAction (row e f : Bool) (x : F) (n k : ℕ) :
    slice row ((tensor (J e) (J f)).op x) n k =
    ∑ a ∈ Finset.range (n+2), j (normal row e f) n a *
      action (along row e f) (slice row x a) k := by
  change (tensor (J e) (J f)).run x (point row n k) = _
  cases row
  · simp only [Kernel.run, tensor, J, point, normal, along, slice, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_product_right, action, Finset.mul_sum, mul_assoc, mul_left_comm]
  · simp only [Kernel.run, tensor, J, point, normal, along, slice, ↓reduceIte,
      Finset.sum_product, action, Finset.mul_sum, mul_assoc]

theorem actionBound (e : Bool) (u : ℕ → K) (k : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i, i ≤ k+1 → ‖u i‖ ≤ b) : ‖action e u k‖ ≤ b := by
  apply sumBound _ _ _ hb
  intro i hi
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (junit _ _ _)).trans
    (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem leading (row e f : Bool) (x : F) (n k r : ℕ) (hn : r+2 ≤ n) :
    ‖slice row ((tensor (J e) (J f)).op x) n k -
      action (along row e f) (slice row x (n+1)) k‖ ≤ dy r * ‖x‖ := by
  rw [tensorAction, Finset.sum_range_succ, jshift, one_mul, add_sub_cancel_right]
  apply sumBound _ _ _ (mul_nonneg (dypos _).le (norm_nonneg _))
  intro i hi
  rw [norm_mul]
  exact mul_le_mul (jdec _ _ _ _ hn (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (actionBound _ _ _ _ (norm_nonneg _) (fun _ _ => coord x _)) (norm_nonneg _) (dypos _).le

theorem projected (τ : F) (ht : ‖τ‖ ≤ 1) (hz : ∀ y, τ (0,y) = 0)
    (row e f : Bool) (x : F) (n k r L : ℕ) (h : tail τ L r) (hn : L+r+2 ≤ n) :
    ‖slice row (T τ ht e f x) n k - action (along row e f) (slice row x (n+1)) k‖
      ≤ dy r * ‖x‖ := by
  have hk : n ≤ rad (point row n k) := by cases row <;> simp [rad,point]
  let A := (tensor (J e) (J f)).op x
  let B := (tensor (P e) (P f)).op x
  let C := (convolution τ ht).op ((tensor (J e) (P f)).op x)
  change ‖slice row A n k + B (point row n k) + C (point row n k) - _‖ ≤ _
  rw [add_sub_right_comm, add_sub_right_comm]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le _ (mixed τ ht hz e f x _ r L h (by omega))
  exact (Padic.nonarchimedean _ _).trans (max_le (leading row e f x n k r (by omega))
    (pp e f x _ r (by omega)))

theorem propagate (row e : Bool) (u v : ℕ → K) (n k : ℕ) (hk : edge row n k)
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ i, edge row (n+1) i → ‖u i - v i‖ ≤ b) :
    ‖action e u k - action e v k‖ ≤ b := by
  have H := actionBound e (fun i => u i - v i) k b hb
    (fun i hi => h i (by unfold edge at *; omega))
  simpa only [action, mul_sub, Finset.sum_sub_distrib] using H
end
end Reach
