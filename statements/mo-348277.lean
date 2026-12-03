import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Does every locally convex space with a Schauder basis have the approximation property?

Source: https://mathoverflow.net/questions/348277
Credit: @gawydion

The question asks whether every (Hausdorff) locally convex topological vector space with a
Schauder basis has the approximation property.

Conventions:
* We work over `ℝ` with Hausdorff locally convex topological vector spaces `E`.
* A Schauder basis of `E` is a sequence `e : ℕ → E` together with continuous linear coordinate
  functionals `f : ℕ → E →L[ℝ] ℝ` such that `f n (e m) = if n = m then 1 else 0` and for every
  `x : E`, the partial sums `∑ i ∈ Finset.range N, f i x • e i` converge to `x` as `N → ∞`.
* A locally convex space `E` has the approximation property if for every compact set `K ⊆ E`
  and every neighborhood `U ∈ nhds (0 : E)`, there exists a finite-rank continuous linear map
  `T : E →L[ℝ] E` such that `T x - x ∈ U` for all `x ∈ K`.
-/

namespace OMA.S_mo_348277

/-- A Hausdorff locally convex space `E` over `ℝ` has a Schauder basis if there exist vectors
`e : ℕ → E` and continuous coordinate functionals `f : ℕ → E →L[ℝ] ℝ` that are biorthogonal
and expand every vector as the limit of its partial sums. -/
def HasSchauderBasis (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∃ (e : ℕ → E) (f : ℕ → E →L[ℝ] ℝ),
    (∀ n m : ℕ, f n (e m) = if n = m then 1 else 0) ∧
    ∀ x : E,
      Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, f i x • e i) Filter.atTop (nhds x)

/-- A locally convex space `E` over `ℝ` has the approximation property if the identity operator
can be approximated uniformly on every compact subset by finite-rank continuous linear maps. -/
def HasApproximationProperty (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ (K : Set E), IsCompact K → ∀ U ∈ nhds (0 : E),
    ∃ T : E →L[ℝ] E,
      Module.Finite ℝ (LinearMap.range T.toLinearMap) ∧
      ∀ x ∈ K, T x - x ∈ U

theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E],
      HasSchauderBasis E → HasApproximationProperty E := by
  sorry

end OMA.S_mo_348277
