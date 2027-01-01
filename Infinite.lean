module
public import Projection
@[expose] public section
open Six ReachBudget
namespace Reach
noncomputable section

def Q (u : ℕ → K) (k : ℕ) : K :=
  if k < 2 then 0 else u k + (-1:K)^k * 2^tri k * u 1

theorem qfactor (k : ℕ) : ‖(-1:K)^k * 2^tri k‖ = dy (tri k) := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, normTwo]
  rfl

def supB (u : ℕ → K) (M : ℝ) := ∀ i, ‖u i‖ ≤ M

theorem qBound (u : ℕ → K) (M : ℝ) (h : supB u M) : supB (Q u) M := by
  intro i
  unfold Q
  split
  · rw [norm_zero]; exact (norm_nonneg _).trans (h i)
  apply (Padic.nonarchimedean _ _).trans
  apply max_le (h i)
  rw [norm_mul, qfactor]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by norm_num) (by norm_num) : dy _ ≤ 1)).trans (h _)

theorem qShift (e : Bool) (u : ℕ → K) (M : ℝ) (hm : 0 ≤ M) (h : supB u M)
    (k : ℕ) (hk : 3 ≤ k) :
    ‖Q (action e u) k - u (k+1)‖ ≤ M/2 := by
  rw [Q, ite_eq_right_of_eq_false _ _ (by simp; omega), add_sub_right_comm]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le
  · unfold action
    rw [Finset.sum_range_succ, jshift, one_mul, add_sub_cancel_right]
    apply sumBound _ _ _ (by linarith)
    intro i hi
    rw [norm_mul]
    have H := mul_le_mul (jdec e k i 1 hk (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (h i) (norm_nonneg _) (dypos 1).le
    norm_num [dy] at H
    linarith
  · rw [norm_mul, qfactor]
    have hu := actionBound e u 1 M hm (fun i _ => h i)
    have hd : dy (tri k) ≤ dy 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 1 ≤ tri k from (show 1 ≤ tri 3 by decide).trans (mono _ _ hk))
    have H := mul_le_mul hd hu (norm_nonneg _) (dypos _).le
    norm_num [dy] at H
    unfold dy
    linarith

theorem back (e : Bool) (u g : ℕ → K) (M D : ℝ) (hm : 0 ≤ M) (h : supB u M)
    (hg : supB g D) (hd : M/2 ≤ D) (k : ℕ) (hk : 3 ≤ k)
    (out : ‖Q (action e u) k + g k‖ ≤ D) : ‖u (k+1)‖ ≤ D := by
  have A := (Padic.nonarchimedean (Q (action e u) k + g k) (-(g k))).trans
    (max_le out (by rw [norm_neg]; exact hg k))
  rw [add_neg_cancel_right] at A
  have B := (Padic.nonarchimedean (Q (action e u) k) (-(Q (action e u) k - u (k+1)))).trans
    (max_le A (by rw [norm_neg]; exact (qShift e u M hm h k hk).trans hd))
  rwa [← sub_eq_add_neg, sub_sub_cancel] at B

-- x holds normalized seed coefficients 2 through 7, then alpha and beta.
-- y holds the eight observed coordinates. g and l are projected sources along 01.
theorem lower (row : Bool) (x y : I → K) (s g l : ℕ → K)
    (M b : ℝ) (hb : 0 ≤ b) (hs : supB s M) (hs0 : ∀ i < 2, s i = 0)
    (seed : ∀ i : I, i.val < 6 → x i = s (i.val+2))
    (jets : ∀ i, act (jet row) x i = 4 * y i) (obs : ∀ i, ‖y i‖ ≤ b)
    (hg : supB g (2 * max ‖x 6‖ ‖x 7‖))
    (hl : supB l (4 * max ‖x 6‖ ‖x 7‖))
    (out : supB (fun i => Q (action true (fun k => Q (action false s) k + g k)) i + l i) b)
    (sharp : ∀ D, supB s D → ‖x 6‖ ≤ D → ‖x 7‖ ≤ D → M ≤ D) : M ≤ 2*b := by
  have H := recover row x y jets b hb obs
  have a : ‖x 6‖ ≤ b/2 := H 6
  have c : ‖x 7‖ ≤ b/2 := H 7
  have ac := max_le a c
  by_contra! bad
  have hm : 0 ≤ M := by linarith
  let D := max (M/2) (2*b)
  have d := le_max_left (M/2) (2*b)
  have d' := le_max_right (M/2) (2*b)
  have dm : D < M := max_lt (by linarith) bad
  have G : supB g D := fun i => (hg i).trans (by unfold D; linarith)
  have L : supB l D := fun i => (hl i).trans (by unfold D; linarith)
  have mid : supB (fun k => Q (action false s) k + g k) M := fun k =>
    (Padic.nonarchimedean _ _).trans (max_le
      (qBound _ M (fun i => actionBound false s i M hm (fun j _ => hs j)) k) ((G k).trans dm.le))
  have sd : supB s D := by
    intro i
    by_cases hi : i < 2
    · rw [hs0 i hi, norm_zero]; unfold D; linarith
    by_cases hj : i < 8
    · let z : I := ⟨i-2,by omega⟩
      have hz : z.val < 6 := by unfold z; simp; omega
      have hx := H z
      rw [seed z hz, show z.val+2=i by unfold z; simp; omega] at hx
      simp only [hz, ↓reduceIte] at hx
      exact hx.trans d'
    have A := back true _ _ M D hm mid L d (i-2) (by omega)
      ((out (i-2)).trans (by unfold D; linarith))
    have B := back false s g M D hm hs G d (i-2+1) (by omega) A
    rwa [show i-2+1+1=i by omega] at B
  exact (not_le.mpr dm) (sharp D sd (by unfold D; linarith) (by unfold D; linarith))
end
end Reach
