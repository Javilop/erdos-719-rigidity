import RigLiteral
import Decomposition

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I : Finset α}
variable {a b d e f h i j x y z u v t w : α}
variable {l k n : ℕ} {tip : Finset α → α}
theorem Data.amount (m : Data M F) :
    CoverCost F (if (poor M F).card = 0 then 3 * M.card else 3 * M.card + (poor M F).card - 2) := by
  by_cases e : (poor M F).card = 0
  · rw [if_pos e]
    obtain ⟨C,c,h,q⟩ := (m.rich (rich_of_empty (card_eq_zero.mp e))).1
    exact ⟨C,c,h,q⟩
  rw [if_neg e]
  obtain ⟨C,c,h,q⟩ := m.weak (card_pos.mp (Nat.pos_of_ne_zero e))
  exact ⟨C,c,h,by omega⟩

theorem Data.two_weak (m : Data M F) (e : (poor M F).card ≤ 2) : Desired F M 3 := by
  obtain ⟨C,c,h,q⟩ := m.amount
  exact ⟨C,c,h,by split at q <;> omega⟩

theorem Data.equality (m : Data M F) (e : (poor M F).card ≤ 1) :
    Optimal F (3 * M.card) ↔ BlockFamily F M.card := by
  constructor
  · rintro ⟨_,h⟩
    have n : ¬Saves M F 1 := by
      rintro ⟨C,c,v,q⟩
      have := h C c v
      omega
    by_cases b : (poor M F).Nonempty
    · obtain ⟨C,c,k,r⟩ := m.weak b
      exact (n ⟨C,c,k,by omega⟩).elim
    exact (m.rich (rich_of_empty (not_nonempty_iff_eq_empty.mp b))).2.mp n
  intro b
  exact ⟨m.two_weak (by omega),fun _ c h => b.cost c h⟩

/-- Theorem 1, including the equality classification. The count p is
computed from the actual replacement lists, for every maximum packing. -/
theorem rigidity (u : ∀ T ∈ F, T.card = 4) (m : Largest F M) :
    CoverCost F (if (weakRows F M).card = 0 then 3 * M.card
      else 3 * M.card + (weakRows F M).card - 2) ∧
    ((weakRows F M).card ≤ 1 → (Optimal F (3 * M.card) ↔ BlockFamily F M.card)) := by
  have a : Data M F := ⟨(largest_iff u).mp m,u⟩
  rw [a.literal]
  exact ⟨a.amount,a.equality⟩

theorem cover_at_most_two (u : ∀ T ∈ F, T.card = 4) (m : Largest F M)
    (e : (weakRows F M).card ≤ 2) :
    ∃ C : Family α, (∀ S ∈ C, S.card = 3) ∧ (∀ T ∈ F, ∃ S ∈ C, S ⊆ T) ∧
      C.card ≤ 3 * M.card := by
  have a : Data M F := ⟨(largest_iff u).mp m,u⟩
  rw [a.literal] at e
  exact a.two_weak e

/-- Application to the actual tetrahedra of a uniform triple system. -/
theorem erdos_719_rigidity (n : ℕ) (H : Family (Fin n)) (h : H.IsUniform 3)
    (p : ∃ M, Largest (simplices H 3) M ∧ (weakRows (simplices H 3) M).card ≤ 2) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  obtain ⟨M,i,e⟩ := p
  have u : Uniform 4 (simplices H 3) := fun _ j => (simplex.mp j).1
  obtain ⟨C,c,k,q⟩ := cover_at_most_two u i e
  have a := (largest_iff u).mp i
  obtain ⟨D,d,t⟩ := partition_of_packing h a.1 a.2.1
  refine ⟨D,d,?_⟩
  change D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1)
  have := after_cover h c k
  omega

end Sauer.Rigidity
