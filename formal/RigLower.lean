import RigBlocks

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
def within (C : Family α) (S : Finset α) := C.filter fun A => A ⊆ S

theorem mem_within : A ∈ within C S ↔ A ∈ C ∧ A ⊆ S := mem_filter

theorem overlap_triples (s : S.card = 5) (a : A.card = 3) (b : B.card = 3)
    (u : A ⊆ S) (v : B ⊆ S) : (A ∩ B).Nonempty := by
  have t := card_le_card (union_subset u v)
  have := card_union_add_card_inter A B
  exact card_pos.mp (by omega)

theorem common_point (s : S.card = 5) (c : Uniform 3 C) (k : (within C S).card ≤ 2) :
    ∃ d ∈ S, ∀ A ∈ within C S, d ∈ A := by
  by_cases v : 1 < (within C S).card
  · obtain ⟨A,B,n,e⟩ := card_eq_two.mp (show (within C S).card = 2 by omega)
    have i : A ∈ within C S := by rw [e];exact mem_insert_self _ _
    have j : B ∈ within C S := by rw [e];exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨a,u⟩ := mem_within.mp i
    obtain ⟨b,w⟩ := mem_within.mp j
    obtain ⟨d,h⟩ := overlap_triples s (c _ a) (c _ b) u w
    obtain ⟨x,y⟩ := mem_inter.mp h
    refine ⟨d,u x,?_⟩
    intro T t
    rw [e,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact x
    exact y
  by_cases p : (within C S).Nonempty
  · obtain ⟨A,i⟩ := p
    obtain ⟨a,u⟩ := mem_within.mp i
    obtain ⟨d,h⟩ := card_pos.mp (show 0 < A.card by rw [c _ a];decide)
    refine ⟨d,u h,?_⟩
    intro B j
    have e : A = B := card_le_one.mp (le_of_not_gt v) _ i _ j
    exact e ▸ h
  obtain ⟨d,h⟩ := card_pos.mp (show 0 < S.card by rw [s];decide)
  exact ⟨d,h,fun _ j => (p ⟨_,j⟩).elim⟩

theorem lower_five (s : S.card = 5) (c : Uniform 3 C) (h : TotalOn S C) :
    3 ≤ (within C S).card := by
  by_contra! p
  obtain ⟨d,i,j⟩ := common_point s c (by omega)
  obtain ⟨A,t,v⟩ := h (S.erase d) (by rw [card_erase_of_mem i,s]) (erase_subset _ _)
  exact notMem_erase _ _ (v (j A (mem_within.mpr ⟨t,v.trans (erase_subset _ _)⟩)))

end Sauer.Rigidity
