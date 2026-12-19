import RigOwners
import RigReserve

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
def wants (U V : Finset α) (h : α → Prop) : Family α := by
  classical
  exact if (U ∩ V).card = 2 then ((V \ U).filter h).image
    (fun w => insert w (U ∩ V)) else ∅

theorem want {p : α → Prop} : S ∈ wants U V p ↔
    (U ∩ V).card = 2 ∧ ∃ w ∈ V \ U, p w ∧ insert w (U ∩ V) = S := by
  classical
  unfold wants
  split_ifs with k
  · simp only [k,true_and,mem_image,mem_filter,and_assoc]
  simp [k]

theorem wants_two (j : V.card = 4) (p : α → Prop) : Prescribed V (wants U V p) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro S i
    obtain ⟨k,w,u,_,rfl⟩ := want.mp i
    have a := (mem_sdiff.mp u).2
    rw [card_insert_of_notMem (fun g => a (mem_inter.mp g).1),k]
  · intro S i
    obtain ⟨_,w,u,_,rfl⟩ := want.mp i
    exact insert_subset (mem_sdiff.mp u).1 inter_subset_right
  unfold wants
  split_ifs with k
  · have f := card_sdiff_add_card_inter V U
    rw [inter_comm V U,k,j] at f
    exact card_image_le.trans ((card_filter_le _ _).trans (by omega))
  rw [card_empty]
  decide

theorem wants_one (U V : Finset α) (w : α) : (wants U V (· = w)).card ≤ 1 := by
  apply card_le_one.mpr
  intro S i T j
  obtain ⟨_,x,_,e,rfl⟩ := want.mp i
  obtain ⟨_,y,_,f,rfl⟩ := want.mp j
  rw [e,f]

theorem Residue.joint (a : Residue M F U R G) (j : V ∈ R) (t : T ∈ F)
    (n : Touch V T) (o : Owner U T d w) : JointOwner U V T d w :=
  a.toData.joint_owner a.row (a.mem.mp j).1 (a.mem.mp j).2.symm t n o

theorem JointOwner.paid (g : JointOwner U V T d w) {p : α → Prop}
    (j : wants U V p ⊆ C) (k : p w) : Pays C T :=
  ⟨_,j (want.mpr ⟨g.size,w,g.new,k,rfl⟩),g.face⟩

end Sauer.Rigidity
