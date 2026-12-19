import RigExtra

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
def Arrow (M F : Family α) (tip : Finset α → α) (U V : Finset α) : Prop :=
  (∃ T, Extra M F tip U T) ∧ proposal M F tip U ⊆ V

theorem Arrow.fresh (a : Arrow M F tip U V) : tip U ∈ V :=
  a.2 (mem_insert_self _ _)

theorem Tops.open_arrow (m : Tops M F tip) (i : U ∈ M) (k : Extra M F tip U T) :
    ∃ V ∈ M, Arrow M F tip U V := by
  obtain ⟨t,d,n,o⟩ := k
  have nt := m.toData.off_row i t o
  have ht := m.toData.owner_touch i t o
  obtain ⟨V,j,l,e⟩ : ∃ V ∈ M, Touch V T ∧ V ≠ U := by
    by_contra! h
    exact n (marked.mpr ⟨o.hole,T,⟨t,nt,ht,h⟩,o.not_hole⟩)
  obtain ⟨b,x,g⟩ := owner_coords ((m.toData.size j).trans (m.uniform _ t).symm)
    l (fun s => nt (s ▸ j))
  refine ⟨V,j,⟨T,t,d,n,o⟩,?_⟩
  have neq : b ≠ tip U := by
    rintro rfl
    exact e (m.maximum.2.1 _ j _ i (g.hole_inj (back o)))
  have out : b ∉ marks M F U := by
    intro mb
    obtain ⟨P,p,h⟩ := (m.top _ i).get mb
    apply e (p.only _ j ?_)
    refine touching_face ((m.toData.size j).trans (m.uniform _ p.mem).symm)
      (C := T.erase b) ?_ (by rw [g.eq];exact subset_insert _ _) ?_
    · rw [card_erase_of_mem g.hole,m.uniform _ t,m.toData.size j]
    intro a ha
    simp only [mem_erase,o.mem] at ha
    rw [h.mem]
    grind
  have q : proposal M F tip U ⊆ T := proposed ⟨t,d,n,o⟩
  exact fun a f => g.mem.mpr (.inr ⟨fun h =>
    (mem_insert.mp (show b ∈ proposal M F tip U from h ▸ f)).elim neq out,q f⟩)

theorem Tops.single_arrow (m : Tops M F tip) (i : U ∈ M) (d : Dual M F U)
    (j : V ∈ M) (l : W ∈ M) (a : Arrow M F tip U V) (b : Arrow M F tip U W) :
    V = W :=
  m.toData.share j l (m.proposal_card i d) a.2 b.2

theorem Tops.no_loop (m : Tops M F tip) (i : U ∈ M) (a : Arrow M F tip U U) :
    False := (m.top _ i).out a.fresh

theorem Tops.different (m : Tops M F tip) (j : V ∈ M) (a : Arrow M F tip U V) :
    tip U ≠ tip V :=
  fun h => (m.top _ j).out (h ▸ a.fresh)

end Sauer.Rigidity
