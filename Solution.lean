module
public import Words
@[expose] public section

namespace Six
theorem control (r : Bool) (x : I → K) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, ‖observed r x i‖ ≤ b) (j : I) :
    ‖x j‖ ≤ if j.val < 6 then 2*b else b/2 := finiteLower r x b hb h j
end Six

namespace Six
theorem attained (r : Bool) : ∃ x : I → K, ‖x 0‖ = 1 ∧ ∀ i, ‖observed r x i‖ ≤ 1/2 := by
  let x : I → K := fun j => if j.val < 2 then 1 else 0
  refine ⟨x,by simp [x],?_⟩
  intro i
  have dv : ∀ (s : Bool) (j : I), (jet s j 0 + jet s j 1) % 8 = 0 := by decide +kernel
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero (dv r i)
  have u : act (jet r) x i = ((jet r i 0 + jet r i 1 : ℤ) : K) := by
    simp [act, I, Fin.sum_univ_succ, x]
  rw [identity,hk,Int.cast_mul,Int.cast_ofNat] at u
  have v : observed r x i = 2 * (k : K) := by
    apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
    rw [u,← mul_assoc]
    norm_num
  rw [v,norm_mul,normTwo]
  exact mul_le_of_le_one_right (by norm_num) (Padic.norm_int_le_one _)
end Six
