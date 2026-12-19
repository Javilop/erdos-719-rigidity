import RigFree
import RigMiddle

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
/-- Section 11. One exceptional support suffices. -/
theorem Residue.except (a : Residue M F U R G) (m : Tops R G tip) (j : V ∈ R)
    (z : Pure R G (R.erase V) tip) (h : Saves R G 1) : Saves M F 1 := by
  obtain ⟨A,y,s,l⟩ := exists_subsuperset_card_eq inter_subset_left (a.left j)
    (by rw [a.toData.size a.row];decide)
  obtain ⟨B,r,f⟩ := a.last m j z s l y
  obtain ⟨b,_,q⟩ := keep_size (a.toData.size a.row) s (by omega)
  obtain ⟨C,c,k,n⟩ := h
  refine a.attach c k (X := insert B (kept U A)) ?_ ?_ ?_
  · intro S i
    rcases mem_insert.mp i with rfl|e
    · exact r
    exact b _ e
  · intro T t v
    by_cases o : Pays (kept U A) T
    · exact o.mono ((subset_insert _ _).trans subset_union_right)
    exact ⟨B,mem_union_right _ (mem_insert_self _ _),f _ ⟨t,v,o⟩⟩
  have := card_insert_le B (kept U A)
  omega

def Near (F : Family α) (U T : Finset α) : Prop := T ∈ F ∧ Touch U T

theorem Residue.simple (a : Residue M F U R G) (h : Saves R G 0) (i : d ∈ U)
    (g : SameDeletion (Near F U) U d) : Saves M F 2 := by
  obtain ⟨C,c,k,n⟩ := h
  refine ⟨insert (U.erase d) C,?_,?_,?_⟩
  · intro S j
    rcases mem_insert.mp j with rfl|e
    · exact a.toData.short a.row i
    exact c _ e
  · intro T t
    by_cases v : Touch U T
    · refine ⟨_,mem_insert_self _ _,?_⟩
      by_cases e : T = U
      · rw [e];exact erase_subset _ _
      obtain ⟨_,_,o⟩ := a.toData.outside a.row t (a.stuck t v e) v
      exact deletion_face g ⟨t,v⟩ o
    exact Pays.mono (k _ (a.keep.mpr ⟨t,v⟩)) (subset_insert _ _)
  have := card_insert_le (U.erase d) C
  rw [a.size]
  omega

theorem Residue.first (a : Residue M F U R G) :
    ∃ B, B.card = 3 ∧ B ⊆ U ∧ ∀ T, Private M F U T → B ⊆ T := by
  by_cases k : ∃ T, Private M F U T
  · obtain ⟨T,t⟩ := k
    obtain ⟨A,z,x,y⟩ := t.hit.common (a.toData.size a.row)
    refine ⟨A,z,x,?_⟩
    intro P p
    have e : P = T := Classical.byContradiction fun n => a.weak ⟨P,T,p,t,n⟩
    exact e.symm ▸ y
  obtain ⟨d,i⟩ := a.toData.pos a.row
  exact ⟨_,a.toData.short a.row i,erase_subset _ _,fun _ p => (k ⟨_,p⟩).elim⟩

end Sauer.Rigidity
