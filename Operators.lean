module
public import Space
@[expose] public section
open Filter Six ReachBudget
open scoped Topology
namespace Reach
noncomputable section

-- Coefficient of λ^k in (1+λ)^e λ^i (2+λ)^i.
def poly (e i k : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (e+1), if i+a ≤ k then
    e.choose a * i.choose (k-i-a) * 2^(i-(k-i-a)) else 0

def j (e : Bool) (k i : ℕ) : K :=
  if 2*i < k then 0 else if i = k+1 then 1 else
  if i = 0 then (e.toNat : K) else
  (poly (1+e.toNat) (i-1) k : K) * 2^(tri k-tri i)
def pull (e : Bool) (k i : ℕ) : K :=
  if 2*i+1 < k then 0 else (poly e.toNat i k : K) * 2^(tri k-tri i)

theorem integral (a n : ℕ) : ‖(a:K) * 2^n‖ ≤ 1 := by
  rw [norm_mul, norm_pow, normTwo]
  have h : ‖(a:K)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=2) a
  exact (mul_le_of_le_one_left (by positivity) h).trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem jshift (e : Bool) (k : ℕ) : j e k (k+1) = 1 := by
  simp [j, show ¬2*(k+1)<k by omega]

theorem junit (e : Bool) (k i : ℕ) : ‖j e k i‖ ≤ 1 := by
  unfold j
  split
  · simp
  split
  · simp
  split
  · simpa using Padic.norm_int_le_one (p:=2) e.toNat
  exact integral _ _

theorem punit (e : Bool) (k i : ℕ) : ‖pull e k i‖ ≤ 1 := by
  unfold pull
  split
  · simp
  exact integral _ _

structure Band where
  coeff : ℕ → ℕ → K
  unit : ∀ k i, ‖coeff k i‖ ≤ 1
  stop : ∀ k i, 2*i+1 < k → coeff k i = 0

def J (e : Bool) : Band := ⟨j e, junit e, by
  intro k i h
  simp [j, show 2*i < k by omega]⟩
def P (e : Bool) : Band := ⟨pull e, punit e, by
  intro k i h
  simp [pull,h]⟩

def line (a : Band) : Kernel ℕ where
  support k := Finset.range (k+2)
  entry := a.coeff
  unit := a.unit
  fade i := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2*i+1)] with k hk
    exact (a.stop k i hk).symm

def tensor (a b : Band) : Kernel Grid where
  support k := Finset.range (k.1+2) ×ˢ Finset.range (k.2+2)
  entry k i := a.coeff k.1 i.1 * b.coeff k.2 i.2
  unit k i := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a.unit _ _)).trans (b.unit _ _)
  fade i := by
    rw [cocompact_eq_cofinite]
    apply tendsto_const_nhds.congr'
    apply eventually_cofinite.mpr
    apply ((Set.finite_Iic (2*i.1+1)).prod (Set.finite_Iic (2*i.2+1))).subset
    intro k hk
    change ¬ (0:K) = a.coeff k.1 i.1 * b.coeff k.2 i.2 at hk
    exact ⟨le_of_not_gt (fun h => hk (by rw [a.stop _ _ h, zero_mul])),
      le_of_not_gt (fun h => hk (by rw [b.stop _ _ h, mul_zero]))⟩

def cross (k i : Grid) := i.1*(k.1-i.1) + i.2*(k.2-i.2)
def convEntry (τ : F) (k i : Grid) : K :=
  if i ≤ k then τ (k-i) * 2^cross k i else 0

theorem convLe (τ : F) (k i : Grid) : ‖convEntry τ k i‖ ≤ ‖τ (k-i)‖ := by
  unfold convEntry
  split
  · rw [norm_mul, norm_pow, normTwo]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [norm_zero]; exact norm_nonneg _

def convolution (τ : F) (h : ‖τ‖ ≤ 1) : Kernel Grid where
  support k := Finset.range (k.1+1) ×ˢ Finset.range (k.2+1)
  entry := convEntry τ
  unit k i := (convLe τ k i).trans ((coord _ _).trans h)
  fade i := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hh := Metric.tendsto_nhds.mp (zero_at_infty τ) ε he
    rw [cocompact_eq_cofinite, eventually_cofinite] at hh ⊢
    apply (hh.image (fun u => u+i)).subset
    intro k hk
    change ¬dist (convEntry τ k i) 0 < ε at hk
    by_cases hi : i ≤ k
    · have hki : k-i+i = k := Prod.ext (Nat.sub_add_cancel hi.1) (Nat.sub_add_cancel hi.2)
      refine ⟨k-i, ?_, hki⟩
      rw [dist_zero_right] at hk
      change ¬dist (τ (k-i)) 0 < ε
      rw [dist_zero_right]
      exact fun H => hk (lt_of_le_of_lt (convLe τ k i) H)
    · simp [convEntry,hi,he] at hk

def T (τ : F) (h : ‖τ‖ ≤ 1) (e f : Bool) : F →L[K] F :=
  (tensor (J e) (J f)).op + (tensor (P e) (P f)).op +
  (convolution τ h).op.comp (tensor (J e) (P f)).op

theorem addBound (x y : F) (b : ℝ) (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖x+y‖ ≤ b := by
  apply (bound _ _ ((norm_nonneg x).trans hx)).mpr
  intro i
  change ‖x i + y i‖ ≤ b
  exact (Padic.nonarchimedean _ _).trans (max_le ((coord x i).trans hx) ((coord y i).trans hy))

theorem transfer (τ : F) (h : ‖τ‖ ≤ 1) (e f : Bool) (x : F) : ‖T τ h e f x‖ ≤ ‖x‖ :=
  addBound _ _ _ (addBound _ _ _ ((tensor (J e) (J f)).contraction x)
    ((tensor (P e) (P f)).contraction x))
    (((convolution τ h).contraction _).trans ((tensor (J e) (P f)).contraction x))

end
end Reach
