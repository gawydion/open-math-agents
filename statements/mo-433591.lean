import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Defs

/-!
# Hamilton cycles in Cayley graphs: between Rapaport-Strasser and Fleischner

Source: https://mathoverflow.net/questions/433591
Credit: @gawydion

The question asks for the smallest `k(n)` such that for every finite connected Cayley graph
`Cay(G, S)` with `|S| = n`, there is a subset `T ⊆ G` of size at most `k(n)` for which
`Cay(G, S ∪ T)` is Hamiltonian, and explicitly states the conjecture `k(n) = 0` (the
Rapaport-Strasser / Lovasz conjecture for finite connected Cayley graphs).

Conventions:
* We state the conjectured answer `k(n) = 0`: every finite connected Cayley graph on at least 3
  vertices admits a Hamilton cycle (a simple cycle has length at least 3).
* `cayleyGraph G S` is the undirected simple Cayley graph with edges between distinct `x, y : G`
  satisfying `x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S`.
* `IsHamiltonian H` means there is a cyclic ordering `c : Fin (Fintype.card V) ≃ V` such that
  every consecutive pair (modulo `Fintype.card V`) is adjacent in `H`.
-/

namespace OMA.S_mo_433591

/-- The undirected simple Cayley graph of a group `G` with respect to a subset `S`. -/
def cayleyGraph (G : Type) [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- A finite simple graph is Hamiltonian if its vertices admit a cyclic ordering in which
every two consecutive vertices (modulo the number of vertices) are adjacent. -/
def IsHamiltonian {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ (hpos : 0 < Fintype.card V) (c : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V),
      H.Adj (c i) (c ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩)

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (S : Finset G),
      3 ≤ Fintype.card G →
      (cayleyGraph G S).Connected →
      IsHamiltonian (cayleyGraph G S) := by
  sorry

end OMA.S_mo_433591
