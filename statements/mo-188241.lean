import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Do we know that most finite groups are Galois groups of number fields?

Source: https://mathoverflow.net/questions/188241
Credit: @gawydion

Ordering finite groups up to isomorphism by their order `n ≤ x`, the author asks (clarified in
the Edit) whether a proportion exceeding `1 / 2` of all finite groups of order at most `x` are
realizable as Galois groups `Gal(K / ℚ)` of finite Galois extensions `K / ℚ`, as `x → ∞`.

Conventions:
* Finite groups of order `1 ≤ n ≤ x` are represented as pairs `⟨⟨n, _⟩, G⟩` where `G : Group (Fin n)`,
  quotiented by group isomorphism `Nonempty (Fin n₁ ≃* Fin n₂)`.
* A finite group `G` on `Fin n` is realizable over `ℚ` if there exists a finite Galois field
  extension `K / ℚ` whose Galois group `K ≃ₐ[ℚ] K` is isomorphic to `G`.
* The proportion exceeding `1 / 2` as `x → ∞` is stated as
  `∀ᶠ x : ℕ in Filter.atTop, (1 : ℝ) / 2 < (galoisGroupCount x : ℝ) / (finiteGroupCount x : ℝ)`.
-/

namespace OMA.S_mo_188241

/-- A finite group structure on `Fin n` with `1 ≤ n ≤ x`. -/
abbrev FinGroupLe (x : ℕ) : Type :=
  Σ n : {n : ℕ // 1 ≤ n ∧ n ≤ x}, Group (Fin n.1)

/-- Isomorphism relation on finite groups of order at most `x`. -/
def GroupIso {x : ℕ} (G H : FinGroupLe x) : Prop :=
  letI := G.2
  letI := H.2
  Nonempty (Fin G.1.1 ≃* Fin H.1.1)

/-- Isomorphism classes of finite groups of order `1 ≤ n ≤ x`. -/
abbrev GroupIsoClassLe (x : ℕ) : Type :=
  Quot (@GroupIso x)

/-- A finite group is realizable as a Galois group over `ℚ`. -/
def IsGaloisGroupOverRat {x : ℕ} (G : FinGroupLe x) : Prop :=
  letI := G.2
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : Module.Finite ℚ K),
    IsGalois ℚ K ∧ Nonempty (Fin G.1.1 ≃* (K ≃ₐ[ℚ] K))

/-- Number of isomorphism classes of finite groups of order at most `x`. -/
noncomputable def finiteGroupCount (x : ℕ) : ℕ :=
  Nat.card (GroupIsoClassLe x)

/-- Number of isomorphism classes of finite groups of order at most `x` realizable as Galois
groups over `ℚ`. -/
noncomputable def galoisGroupCount (x : ℕ) : ℕ :=
  Nat.card {c : GroupIsoClassLe x // ∃ G : FinGroupLe x, Quot.mk GroupIso G = c ∧
    IsGaloisGroupOverRat G}

theorem main :
    ∀ᶠ x : ℕ in Filter.atTop,
      (1 : ℝ) / 2 < (galoisGroupCount x : ℝ) / (finiteGroupCount x : ℝ) := by
  sorry

end OMA.S_mo_188241
