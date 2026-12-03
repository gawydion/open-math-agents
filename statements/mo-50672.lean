import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Quasi-fixed points of a polynomial map

Source: https://mathoverflow.net/questions/50672
Credit: @gawydion

Let `f(x, y), g(x, y)` be two polynomials with integer coefficients, `p` a prime, and
`K = AlgebraicClosure (ZMod p)`. A point `(a, b) ∈ K × K` is quasi-fixed of degree `k` if
`f(a, b) = a^(p^k)` and `g(a, b) = b^(p^k)`. Let `N_k` be the number of quasi-fixed points of
degree `k`. The question asks whether the generating series `∑_{k ≥ 1} N_k X^k` is a rational
function.

Conventions:
* We index the generating series over `k ≥ 1` (setting the constant term to `0`), since for the
  identity map `f(x, y) = x, g(x, y) = y` the `k = 0` locus is all of `K × K` (infinite), whereas
  for `k ≥ 1` one gets `N_k = p^(2k)`, matching the author's remark on the Weil conjectures.
* We assume `(QuasiFixedSet p f g k).Finite` for all `k ≥ 1` so each `N_k` is a well-defined
  finite count (excluding degenerate Frobenius-power maps where some locus is infinite).
* Rationality of a formal power series `S ∈ ℚ[[X]]` is stated as the existence of polynomials
  `P, Q ∈ ℚ[X]` with `Q ≠ 0` and `(Q : PowerSeries ℚ) * S = (P : PowerSeries ℚ)`.
-/

namespace OMA.S_mo_50672

/-- The set of quasi-fixed points of degree `k` of the polynomial map `(f, g)` over the algebraic
closure of `ZMod p`. -/
def QuasiFixedSet (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    Set (AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) :=
  {q | MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod p))) ![q.1, q.2] f =
        q.1 ^ (p ^ k) ∧
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod p))) ![q.1, q.2] g =
        q.2 ^ (p ^ k)}

/-- The number `N_k` of quasi-fixed points of degree `k`. -/
noncomputable def quasiFixedCount (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) ℤ)
    (k : ℕ) : ℕ :=
  Nat.card (QuasiFixedSet p f g k)

/-- The generating series `∑_{k ≥ 1} N_k X^k` in `ℚ[[X]]`. -/
noncomputable def quasiFixedSeries (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) ℤ) :
    PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (quasiFixedCount p f g k : ℚ)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) ℤ),
      (∀ k : ℕ, 1 ≤ k → (QuasiFixedSet p f g k).Finite) →
      ∃ (P Q : Polynomial ℚ), Q ≠ 0 ∧
        (Q : PowerSeries ℚ) * quasiFixedSeries p f g = (P : PowerSeries ℚ) := by
  sorry

end OMA.S_mo_50672
