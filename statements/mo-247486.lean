import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Is the bounded coset poset of a boolean interval of finite groups, Cohen-Macaulay?

Source: https://mathoverflow.net/questions/247486
Credit: @gawydion

Let `[H, G]` be a boolean interval of finite groups (meaning the subgroup interval
`{K : Subgroup G | H ≤ K}` is order-isomorphic to the power set `Set (Fin r)` for some `r`), and
let `Ĉ(H, G)` be its bounded coset poset: the poset of right cosets `K g` (`K ∈ [H, G]`, `g ∈ G`),
ordered by inclusion, with a minimum element `∅` adjoined (and maximum element `G`).
The question asks whether `Ĉ(H, G)` is Cohen-Macaulay (over `ℤ`).

Conventions:
* We represent `Ĉ(H, G)` as the subtype of `Set G` consisting of `∅` and all right cosets
  `{x * g | x ∈ K}` for `H ≤ K`, ordered by set inclusion `⊆`.
* A finite poset `P` is Cohen-Macaulay over `ℤ` if it is graded (for every `x < y`, all maximal
  chains in the open interval `(x, y)` have the same cardinality `d`) and for every `x < y` with
  open-interval chain length `d ≥ 2`, the reduced simplicial homology of the order complex
  `Δ(x, y)` vanishes in all dimensions `i < d - 1` (including `i = -1`, i.e., nonemptiness, and
  `i = 0`, i.e., connectedness).
-/

namespace OMA.S_mo_247486

/-- A right coset `K * g` as a subset of `G`. -/
def rightCosetSet {G : Type} [Group G] (K : Subgroup G) (g : G) : Set G :=
  Set.image (fun x => x * g) (K : Set G)

/-- The bounded coset poset `Ĉ(H, G)` of a subgroup interval `[H, G]`, ordered by inclusion. -/
def BoundedCosetPoset {G : Type} [Group G] (H : Subgroup G) : Type :=
  {S : Set G // S = ∅ ∨ ∃ K : Subgroup G, H ≤ K ∧ ∃ g : G, S = rightCosetSet K g}

instance {G : Type} [Group G] (H : Subgroup G) : PartialOrder (BoundedCosetPoset H) :=
  Subtype.partialOrder _

instance {G : Type} [Group G] [Fintype G] (H : Subgroup G) : Finite (BoundedCosetPoset H) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- A strictly increasing chain of `k + 1` elements in a poset `P` (a `k`-simplex of `Δ(P)`). -/
def Chain (P : Type) [PartialOrder P] (k : ℕ) : Type :=
  {c : Fin (k + 1) → P // StrictMono c}

instance {P : Type} [PartialOrder P] [Finite P] (k : ℕ) : Finite (Chain P k) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Deleting the `j`-th vertex of a `(k + 1)`-chain yields a `k`-chain. -/
def faceChain {P : Type} [PartialOrder P] {k : ℕ} (c : Chain P (k + 1)) (j : Fin (k + 2)) :
    Chain P k :=
  ⟨c.1 ∘ j.succAbove, c.2.comp (Fin.strictMono_succAbove j)⟩

/-- The simplicial boundary operator `∂_{k+1} : C_{k+1}(P; ℤ) → C_k(P; ℤ)`. -/
noncomputable def boundary {P : Type} [PartialOrder P] [Fintype P] (k : ℕ)
    (f : Chain P (k + 1) → ℤ) (σ : Chain P k) : ℤ :=
  letI := Classical.decEq (Chain P k)
  letI : Fintype (Chain P (k + 1)) := Fintype.ofFinite _
  ∑ τ : Chain P (k + 1), f τ *
    ∑ j : Fin (k + 2), if faceChain τ j = σ then (-1 : ℤ) ^ j.val else 0

/-- Augmentation map `ε : C_0(P; ℤ) → ℤ`. -/
noncomputable def augment {P : Type} [PartialOrder P] [Fintype P] (f : Chain P 0 → ℤ) : ℤ :=
  letI : Fintype (Chain P 0) := Fintype.ofFinite _
  ∑ σ : Chain P 0, f σ

/-- Reduced simplicial homology `H̃_i(Δ(P); ℤ)` vanishes. -/
def ReducedHomologyVanishes (P : Type) [PartialOrder P] [Fintype P] : ℕ → Prop
  | 0 => ∀ f : Chain P 0 → ℤ, augment f = 0 → ∃ g : Chain P 1 → ℤ, boundary 0 g = f
  | i + 1 => ∀ f : Chain P (i + 1) → ℤ, boundary i f = 0 →
      ∃ g : Chain P (i + 2) → ℤ, boundary (i + 1) g = f

/-- A maximal chain of length `d` in a poset `P` is a chain of `d` elements not properly
contained in any longer chain. -/
def IsMaximalChain {P : Type} [PartialOrder P] {d : ℕ} (c : Chain P d) : Prop :=
  ¬ ∃ (c' : Chain P (d + 1)), Set.range c.1 ⊆ Set.range c'.1

/-- A finite poset `Q` is Cohen-Macaulay over `ℤ` if every open interval `(x, y)` is pure
(all maximal chains have the same cardinality `d`) and has vanishing reduced homology in
dimensions `< d - 1`. -/
def IsCohenMacaulay (Q : Type) [PartialOrder Q] [Fintype Q] : Prop :=
  ∀ x y : Q, x < y →
    let I := {z : Q // x < z ∧ z < y}
    letI : Fintype I := Fintype.ofFinite _
    ∃ d : ℕ,
      (d = 0 ∧ IsEmpty I) ∨
      (0 < d ∧ Nonempty I ∧
        (∀ m (c : Chain I m), IsMaximalChain c → m + 1 = d) ∧
        ∀ i : ℕ, i + 1 < d → ReducedHomologyVanishes I i)

/-- The interval `[H, G]` of subgroups is boolean if it is order-isomorphic to `Set (Fin r)` for
some `r : ℕ`. -/
def IsBooleanInterval {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ r : ℕ, Nonempty ({K : Subgroup G // H ≤ K} ≃o Set (Fin r))

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G),
      IsBooleanInterval H →
      letI : Fintype (BoundedCosetPoset H) := Fintype.ofFinite _
      IsCohenMacaulay (BoundedCosetPoset H) := by
  sorry

end OMA.S_mo_247486
