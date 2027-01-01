module
public import Recovery
public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import TailBudget
@[expose] public section
open scoped ZeroAtInfty Topology
open Filter Six
namespace Reach
noncomputable section
abbrev Grid := ℕ × ℕ
abbrev Space (α : Type) [TopologicalSpace α] := C₀(α, K)
abbrev F := Space Grid
abbrev V := Space ℕ
theorem complete : CompleteSpace F := inferInstance
theorem completeV : CompleteSpace V := inferInstance
def wt (p : Grid) := ReachBudget.tri p.1 + ReachBudget.tri p.2
def raw (x : F) (p : Grid) : K := x p / 2 ^ wt p
theorem weighted (x : F) (p : Grid) :
    ‖raw x p‖ * ((1:ℝ)/2)^wt p = ‖x p‖ := by
  rw [raw, norm_div, norm_pow, normTwo, div_mul_cancel₀]
  positivity

variable {α : Type} [TopologicalSpace α]
theorem coord (x : Space α) (i : α) : ‖x i‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF i
theorem bound (x : Space α) (b : ℝ) (hb : 0 ≤ b) :
    ‖x‖ ≤ b ↔ ∀ i, ‖x i‖ ≤ b :=
  BoundedContinuousFunction.norm_le (f:=x.toBCF) hb

structure Kernel (ι : Type) [TopologicalSpace ι] where
  support : ι → Finset ι
  entry : ι → ι → K
  unit : ∀ i j, ‖entry i j‖ ≤ 1
  fade : ∀ j, Tendsto (fun i => entry i j) (cocompact ι) (𝓝 0)

namespace Kernel
variable [DiscreteTopology α] (A : Kernel α)
def run (x : Space α) (i : α) : K := ∑ j ∈ A.support i, A.entry i j * x j

omit [DiscreteTopology α] in
theorem control (x : Space α) (i : α) : ‖A.run x i‖ ≤ ‖x‖ := by
  apply sumBound _ _ _ (norm_nonneg _)
  exact fun j _ => (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (A.unit i j)).trans (coord x j))

theorem vanishes (x : Space α) : Tendsto (A.run x) (cocompact α) (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := half_pos he
  have fx := Metric.tendsto_nhds.mp (zero_at_infty x) _ hp
  rw [cocompact_eq_cofinite, eventually_cofinite] at fx
  have ff : ∀ᶠ i in cocompact α, ∀ j ∈ fx.toFinset, dist (A.entry i j * x j) 0 < ε/2 := by
    apply (eventually_all_finset _).mpr
    intro j _
    have hh := (A.fade j).mul (tendsto_const_nhds (x:=x j))
    rw [zero_mul] at hh
    exact Metric.tendsto_nhds.mp hh _ hp
  filter_upwards [ff] with i hi
  rw [dist_zero_right]
  refine lt_of_le_of_lt (sumBound _ _ _ hp.le ?_) (half_lt_self he)
  intro j _
  by_cases h : j ∈ fx.toFinset
  · simpa using (hi j h).le
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, dist_zero_right] at h
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (A.unit i j)).trans h.le)

def linear : Space α →ₗ[K] Space α where
  toFun x := ⟨⟨A.run x, continuous_of_discreteTopology⟩, A.vanishes x⟩
  map_add' x y := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    change A.run (x+y) i = A.run x i + A.run y i
    simp [run, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    change A.run (a • x) i = a * A.run x i
    simp [run, Finset.mul_sum, mul_left_comm]

theorem contraction (x : Space α) : ‖A.linear x‖ ≤ ‖x‖ :=
  (bound _ _ (norm_nonneg x)).mpr (A.control x)

def op : Space α →L[K] Space α :=
  A.linear.mkContinuous 1 (fun x => by rw [one_mul]; exact A.contraction x)
end Kernel
end
end Reach
