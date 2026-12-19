import RigWeak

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
structure JointOwner (U V T : Finset α) (d w : α) : Prop where
  size : (U ∩ V).card = 2
  away : d ∉ V
  new : w ∈ V \ U
  face : insert w (U ∩ V) ⊆ T

theorem Data.joint_owner (m : Data M F) (i : U ∈ M) (j : V ∈ M) (n : U ≠ V)
    (t : T ∈ F) (h : Touch V T) (o : Owner U T d w) : JointOwner U V T d w := by
  have z : T ∉ M := by
    intro k
    have r : Touch U T := touching_face ((m.size i).trans (m.uniform _ t).symm)
      (C := U.erase d) (by rw [m.short i o.hole,m.size i]) (erase_subset _ _)
      (by rw [o.eq];exact subset_insert _ _)
    exact o.new ((m.maximum.2.1 _ i _ k r).symm ▸ o.fresh)
  obtain ⟨b,x,g⟩ := owner_coords ((m.size j).trans (m.uniform _ t).symm)
    h (fun e => z (e ▸ j))
  have ne : w ≠ b := by
    intro l
    subst b
    exact n (m.maximum.2.1 _ i _ j ((back o).hole_inj g))
  have diff : d ≠ x := by
    intro l
    subst x
    exact n (m.maximum.2.1 _ i _ j ((back o).new_inj g))
  have away : d ∉ V := fun q =>
    (g.mem.mp q).elim diff (fun c => o.not_hole c.2)
  have f : w ∈ V := g.mem.mpr (.inr ⟨ne,o.fresh⟩)
  have bi := (o.mem.mp g.hole).resolve_left ne.symm
  have eq : U ∩ V = (U.erase d).erase b := by
    ext a
    simp only [mem_erase,mem_inter]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨fun l => g.not_hole (l ▸ v),fun l => away (l ▸ v),u⟩
    rintro ⟨l,r,u⟩
    exact ⟨u,g.mem.mpr (.inr ⟨l,o.mem.mpr (.inr ⟨r,u⟩)⟩)⟩
  refine ⟨?_,away,mem_sdiff.mpr ⟨f,o.new⟩,insert_subset o.fresh ?_⟩
  · rw [eq,card_erase_of_mem (mem_erase.mpr bi),m.short i o.hole]
  intro a l
  obtain ⟨u,v⟩ := mem_inter.mp l
  exact o.mem.mpr (.inr ⟨fun h => away (h ▸ v),u⟩)

end Sauer.Rigidity
