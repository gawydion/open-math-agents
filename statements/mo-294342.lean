import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Is there a convex three-dimensional body with constant width and only finitely-many equilibria?

Source: https://mathoverflow.net/questions/294342
Credit: @gawydion

The question asks whether there exists a three-dimensional compact convex body `K ⊆ ℝ³` (with
nonempty interior) of constant width `1` that has only finitely many static equilibrium points
when resting on a flat horizontal plane under uniform gravity (with center of mass at the
centroid of `K`).

Conventions:
* We work in `E3 := EuclideanSpace ℝ (Fin 3)` with Lebesgue volume measure.
* A compact convex body `K : Set E3` has constant width `1` if for every unit vector `u ∈ E3`,
  the width `sSup {⟪u, x⟫ | x ∈ K} - sInf {⟪u, x⟫ | x ∈ K}` equals `1`.
* The centroid (center of mass of a homogeneous body) is
  `centroid K = (MeasureTheory.volume K).toReal⁻¹ • ∫ x in K, x`.
* A boundary point `x ∈ frontier K` is an equilibrium point of `K` (with respect to `c`) if the
  vector `x - c` is an outward normal to a supporting hyperplane of `K` at `x`, i.e.,
  `∀ y ∈ K, inner ℝ (x - c) y ≤ inner ℝ (x - c) x`.
-/

namespace OMA.S_mo_294342

open MeasureTheory

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A set `K ⊆ ℝ³` has constant width `1` if its support width in every unit direction is `1`. -/
def HasConstantWidthOne (K : Set E3) : Prop :=
  ∀ u : E3, ‖u‖ = 1 →
    sSup (Set.image (fun x : E3 => inner ℝ u x) K) -
      sInf (Set.image (fun x : E3 => inner ℝ u x) K) = 1

/-- The centroid (center of mass) of a measurable set `K ⊆ ℝ³`. -/
noncomputable def centroid (K : Set E3) : E3 :=
  (volume K).toReal⁻¹ • ∫ x in K, x

/-- The set of static equilibrium points of a convex body `K` on a horizontal plane: boundary
points `x ∈ frontier K` where `x - centroid K` is an outward normal to `K`. -/
def EquilibriumPoints (K : Set E3) : Set E3 :=
  {x ∈ frontier K | ∀ y ∈ K, inner ℝ (x - centroid K) y ≤ inner ℝ (x - centroid K) x}

theorem main :
    ∃ K : Set E3,
      IsCompact K ∧
      Convex ℝ K ∧
      (interior K).Nonempty ∧
      HasConstantWidthOne K ∧
      (EquilibriumPoints K).Finite := by
  sorry

end OMA.S_mo_294342
