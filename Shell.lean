module
public import Decay
@[expose] public section
open Filter Six
namespace Reach
noncomputable section

def rad (k : Grid) := max k.1 k.2
def tail (τ : F) (L r : ℕ) := ∀ k, L ≤ rad k → ‖τ k‖ ≤ dy r

theorem cutoff (τ : F) (r : ℕ) : ∃ L, tail τ L r := by
  have hh := Metric.tendsto_nhds.mp (zero_at_infty τ) _ (dypos r)
  rw [cocompact_eq_cofinite, eventually_cofinite] at hh
  obtain ⟨m,hm⟩ := (hh.image rad).bddAbove
  refine ⟨m+1, ?_⟩
  intro k hk
  by_contra! h
  have H : rad k ≤ m := hm ⟨k, by simpa using h.le, rfl⟩
  omega

theorem productSmall {a b : K} {r : ℕ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a‖ ≤ dy r ∨ ‖b‖ ≤ dy r) : ‖a*b‖ ≤ dy r := by
  rw [norm_mul]
  rcases h with h|h
  · exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans h
  · exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h

theorem smallKernel (A : Kernel Grid) (x : F) (k : Grid) (r : ℕ)
    (h : ∀ i, ‖A.entry k i‖ ≤ dy r) :
    ‖A.op x k‖ ≤ dy r * ‖x‖ := by
  change ‖A.run x k‖ ≤ _
  apply sumBound _ _ _ (mul_nonneg (dypos r).le (norm_nonneg _))
  intro i _
  rw [norm_mul]
  exact mul_le_mul (h i) (coord x i) (norm_nonneg _) (dypos r).le

theorem pp (e f : Bool) (x : F) (k : Grid) (r : ℕ) (hk : r+2 ≤ rad k) :
    ‖(tensor (P e) (P f)).op x k‖ ≤ dy r * ‖x‖ := by
  apply smallKernel
  intro i
  apply productSmall (punit e k.1 i.1) (punit f k.2 i.2)
  rcases le_max_iff.mp hk with he|hf
  · exact Or.inl (pdec _ _ _ _ he)
  · exact Or.inr (pdec _ _ _ _ hf)

theorem jp (e f : Bool) (x : F) (k : Grid) (r : ℕ) (hk : r+2 ≤ k.2) :
    ‖(tensor (J e) (P f)).op x k‖ ≤ dy r * ‖x‖ := by
  apply smallKernel
  intro i
  exact productSmall (junit e k.1 i.1) (punit f k.2 i.2) (Or.inr (pdec _ _ _ _ hk))

theorem mixed (τ : F) (ht : ‖τ‖ ≤ 1) (hz : ∀ y, τ (0,y) = 0)
    (e f : Bool) (x : F) (k : Grid) (r L : ℕ) (h : tail τ L r)
    (hk : L+r+2 ≤ rad k) :
    ‖(convolution τ ht).op ((tensor (J e) (P f)).op x) k‖ ≤ dy r * ‖x‖ := by
  let y := (tensor (J e) (P f)).op x
  change ‖(convolution τ ht).run y k‖ ≤ _
  apply sumBound _ _ _ (mul_nonneg (dypos r).le (norm_nonneg _))
  intro i _
  change ‖convEntry τ k i * y i‖ ≤ _
  rw [norm_mul]
  by_cases hi : r+2 ≤ i.2
  · exact (mul_le_of_le_one_left (norm_nonneg _) ((convolution τ ht).unit k i)).trans
      (jp e f x i r hi)
  have hy : ‖y i‖ ≤ ‖x‖ := (coord y i).trans ((tensor (J e) (P f)).contraction x)
  suffices hc : ‖convEntry τ k i‖ ≤ dy r from
    mul_le_mul hc hy (norm_nonneg _) (dypos r).le
  by_cases hd : L ≤ rad (k-i)
  · exact (convLe _ _ _).trans (h _ hd)
  change ¬ L ≤ max (k.1-i.1) (k.2-i.2) at hd
  unfold rad at hk
  unfold convEntry
  split
  · by_cases hx : k.1-i.1 = 0
    · have hu : k-i = (0,k.2-i.2) := Prod.ext hx rfl
      rw [hu, hz, zero_mul, norm_zero]
      exact (dypos _).le
    have hr : r ≤ i.1 := by omega
    have hh : r ≤ cross k i := le_trans (hr.trans (Nat.le_mul_of_pos_right _ (by omega :
      0 < k.1-i.1))) (Nat.le_add_right _ _)
    rw [norm_mul, norm_pow, normTwo]
    exact (mul_le_of_le_one_left (by positivity) ((coord τ _).trans ht)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
  · rw [norm_zero]; exact (dypos _).le
end
end Reach
