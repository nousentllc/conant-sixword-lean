module
public import Six
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace Six
noncomputable section
abbrev K := ℚ_[2]
def act (A : Mat) (x : I → K) (i : I) : K := ∑ j, (A i j : K) * x j

theorem dot_sum (a b : I → ℤ) : dot a b = ∑ j, a j*b j := by
  simp [I, Fin.sum_univ_succ, dot, add_assoc]

theorem restore (A B : Mat)
    (h : ∀ i j, mul B A i j = if j = i then scale i else 0)
    (x : I → K) (i : I) : act B (act A x) i = (scale i : K) * x i := by
  unfold act
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have hh (j : I) : (∑ k, (B i k : K) * A k j) = if j = i then (scale i : K) else 0 := by
    have t := h i j
    unfold mul at t
    rw [dot_sum] at t
    simpa using congrArg (fun z : ℤ => (z : K)) t
  simp [hh, ite_mul]

theorem sumBound {α : Type} (s : Finset α) (g : α → K) (b : ℝ)
    (hb : 0 ≤ b) (hg : ∀ i ∈ s, ‖g i‖ ≤ b) : ‖∑ i ∈ s, g i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans (max_le (hg a (by simp))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))))

theorem normTwo : ‖(2 : K)‖ = (1:ℝ)/2 := by
  simpa [one_div] using Padic.norm_p (p:=2)

theorem normScale (i : I) :
    ‖(scale i : K)‖ = if i.val < 6 then (1:ℝ)/8 else 1/2 := by
  have h : ‖((45:ℕ) : K)‖ = 1 := (Padic.norm_natCast_eq_one_iff).mpr (by decide)
  unfold scale
  split
  · rw [show ((360:ℤ) : K) = (2:K)^3 * (45:ℕ) by norm_num, norm_mul, norm_pow, normTwo, h]
    norm_num
  · rw [show ((90:ℤ) : K) = (2:K) * (45:ℕ) by norm_num, norm_mul, normTwo, h, mul_one]

def jet (r : Bool) := if r then rowJet else colJet
def invJet (r : Bool) := if r then rowInv else colInv

theorem recover (r : Bool) (x y : I → K) (hy : ∀ j, act (jet r) x j = 4 * y j)
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ j, ‖y j‖ ≤ b) (i : I) :
    ‖x i‖ ≤ if i.val < 6 then 2*b else b/2 := by
  have H := restore (jet r) (invJet r) (by cases r; exact colCheck; exact rowCheck) x i
  have U : ‖act (invJet r) (act (jet r) x) i‖ ≤ b/4 := by
    apply sumBound _ _ _ (by linarith)
    intro j _
    rw [hy, norm_mul, norm_mul, show (4:K) = 2^2 by norm_num, norm_pow, normTwo]
    exact (mul_le_mul_of_nonneg_right (Padic.norm_int_le_one _) (by
      exact mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans (by linarith [h j])
  rw [H, norm_mul, normScale] at U
  split at U <;> split <;> first | contradiction | linarith

theorem injectiveJet (r : Bool) (x : I → K) (h : ∀ j, act (jet r) x j = 0) :
    x = 0 := by
  funext i
  have u := recover r x 0 (by simp [h]) 0 le_rfl (by simp) i
  simpa using u
end
end Six
