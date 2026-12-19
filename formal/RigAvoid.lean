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
def blockers (S T : Finset α) := by
  classical
  exact S.filter fun d => Touch (S.erase d) T

theorem mem_blockers : d ∈ blockers S T ↔ d ∈ S ∧ Touch (S.erase d) T := by
  classical
  exact mem_filter

theorem blocked_outside (n : ¬T ⊆ S) (h : d ∈ blockers S T) : d ∉ T := by
  obtain ⟨i,k⟩ := mem_blockers.mp h
  intro l
  apply n
  intro x t
  by_cases e : x = d
  · exact e.symm ▸ i
  exact mem_of_mem_erase (k.symm.keep l (notMem_erase _ _) t e)

theorem at_most_two (s : S.card = 5) (n : ¬T ⊆ S) : (blockers S T).card ≤ 2 := by
  by_cases b : (blockers S T).Nonempty
  · have sub : blockers S T ⊆ S \ T := fun _ h =>
      mem_sdiff.mpr ⟨(mem_blockers.mp h).1,blocked_outside n h⟩
    obtain ⟨d,k⟩ := b
    obtain ⟨i,h⟩ := mem_blockers.mp k
    obtain ⟨A,z,u,v⟩ := h.common (k := 3) (by rw [card_erase_of_mem i,s])
    have e := card_le_card (subset_inter (u.trans (erase_subset _ _)) v)
    have f := card_sdiff_add_card_inter S T
    exact (card_le_card sub).trans (by omega)
  rw [not_nonempty_iff_eq_empty.mp b,card_empty]
  decide

theorem omit_both (s : S.card = 5) (n : ¬T ⊆ S) (e : ¬P ⊆ S) :
    ∃ B, B.card = 4 ∧ B ⊆ S ∧ ¬Touch B T ∧ ¬Touch B P := by
  obtain ⟨d,i,k⟩ : ∃ d ∈ S, d ∉ blockers S T ∪ blockers S P := by
    by_contra! h
    have r := (card_le_card (show S ⊆ blockers S T ∪ blockers S P from fun _ j => h _ j)).trans
      (card_union_le _ _)
    have a := at_most_two s n
    have b := at_most_two s e
    omega
  exact ⟨S.erase d,by rw [card_erase_of_mem i,s],erase_subset _ _,
    fun r => k (mem_union_left _ (mem_blockers.mpr ⟨i,r⟩)),
    fun r => k (mem_union_right _ (mem_blockers.mpr ⟨i,r⟩))⟩

theorem Clear.untouched (z : Clear R tip) (i : U ∈ R) (j : V ∈ R)
    (n : U ≠ V) (w : T.card = 4) (t : T ⊆ insert (tip U) U)
    (p : P ⊆ insert (tip V) V) : ¬Touch T P := by
  intro h
  obtain ⟨S,s,u,v⟩ := h.common w
  exact n (z U i V j ⟨S,s,u.trans t,v.trans p⟩)

end Sauer.Rigidity
