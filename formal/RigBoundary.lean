import RigComplete
import RigEquality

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
theorem Residue.top_case (a : Residue M F U R G) (r : Rich R G)
    (n : ¬Saves R G 2) : ∃ tip, Tops R G tip := by
  by_cases b : R.Nonempty
  · obtain ⟨V,i⟩ := b
    exact a.smaller.tops r n i
  obtain ⟨d,_⟩ := a.toData.pos a.row
  exact ⟨fun _ => d,a.smaller,fun _ j => (b ⟨_,j⟩).elim,fun _ j => (b ⟨_,j⟩).elim⟩

theorem Data.singleton (m : Data M F) (e : poor M F = {U}) : Saves M F 1 := by
  have a := m.residue e
  by_cases k : Saves (M \ {U}) (Rigidity.peel F {U}) 2
  · exact a.tail k
  obtain ⟨_,t⟩ := a.top_case (rich_remainder e) k
  exact a.with_tops t k

theorem keep_one (i : U ∈ poor M F) :
    poor (M \ (poor M F).erase U) (Rigidity.peel F ((poor M F).erase U)) = {U} := by
  rw [peel_poor ((erase_subset _ _).trans poor_sub)]
  ext V
  simp only [mem_sdiff,mem_erase,mem_singleton]
  grind

/-- Deleting all but one weak neighbourhood costs at most four
faces per row. The last weak neighbourhood gives a strict bound. -/
theorem Data.weak (m : Data M F) (b : (poor M F).Nonempty) :
    ∃ C : Family α, Uniform 3 C ∧ Covers F C ∧ C.card + 2 ≤ 3 * M.card + (poor M F).card := by
  obtain ⟨U,i⟩ := b
  let D := (poor M F).erase U
  have e : D ⊆ M := (erase_subset _ _).trans poor_sub
  obtain ⟨C,c,h,s⟩ := (m.peel e).singleton (keep_one i)
  obtain ⟨X,x,q,t⟩ := m.pay_deleted e
  refine ⟨C ∪ X,fun _ j => (mem_union.mp j).elim (c _) (x _),?_,?_⟩
  · intro T j
    by_cases k : T ∈ Rigidity.peel F D
    · exact Pays.mono (h _ k) subset_union_left
    exact (t _ j k).mono subset_union_right
  have := card_union_le C X
  have a : D.card = (poor M F).card - 1 := card_erase_of_mem i
  have y := card_le_card e
  have p := card_pos.mpr (show (poor M F).Nonempty from ⟨_,i⟩)
  rw [card_sdiff_of_subset e] at s
  omega

end Sauer.Rigidity
