import RigReplace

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
/-- The extra pair would increase the original maximum packing. The
outside rows need not have pure blocks if both members avoid them. -/
theorem Residue.clique (a : Residue M F U R G) (m : Tops R G tip) (z : Pure R G D tip)
    (t : T ∈ F) (p : P ∈ F) (b : Touch U T) (c : Touch U P)
    (e : ∀ V ∈ R, V ∉ D → ¬Touch V T ∧ ¬Touch V P) : Touch T P := by
  by_contra x
  choose! pick h k using a.choose m z t p b c e
  have far (V) (i : V ∈ R) (W) (j : W ∈ R) (n : V ≠ W) :
      ¬Touch (pick V) (pick W) :=
    Choice.separate m.toData z i j n (h V i) (h W j) (k V i) (k W j)
  let N := R.image pick
  have inv : N.card = R.card := by
    refine card_image_iff.mpr ?_
    intro V i W j l
    exact Classical.byContradiction fun n => far _ i _ j n (by rw [l];exact self_touch _)
  have sub : N ⊆ F := by
    intro A l
    obtain ⟨V,i,rfl⟩ := mem_image.mp l
    exact (a.keep.mp (h V i).mem).1
  have pk : Packed N := by
    intro A l B q u
    obtain ⟨V,i,rfl⟩ := mem_image.mp l
    obtain ⟨W,j,rfl⟩ := mem_image.mp q
    exact congrArg pick (Classical.byContradiction fun n => far _ i _ j n u)
  have f (A) (i : A ∈ N) : ¬Touch A T ∧ ¬Touch A P := by
    obtain ⟨V,j,rfl⟩ := mem_image.mp i
    exact ⟨(h V j).left,(h V j).right⟩
  have ok : Packed (insert T (insert P N)) := by
    apply (pk.add (fun _ i => (f _ i).2)).add
    intro A i
    rcases mem_insert.mp i with rfl|q
    · exact fun g => x g.symm
    exact (f _ q).1
  have u := a.maximum.2.2 _ (insert_subset t (insert_subset p sub)) ok
  have q : P ∉ N := fun i => (f _ i).2 (self_touch _)
  have r : T ∉ insert P N :=
    fun i => (mem_insert.mp i).elim (fun h => x (h ▸ self_touch _))
      (fun j => (f _ j).1 (self_touch _))
  rw [card_insert_of_notMem r,card_insert_of_notMem q,inv,a.size] at u
  omega

theorem Residue.complete (a : Residue M F U R G) (m : Tops R G tip)
    (z : Pure R G R tip) (t : T ∈ F) (p : P ∈ F) (b : Touch U T) (c : Touch U P) :
    Touch T P :=
  a.clique m z t p b c (fun _ i k => (k i).elim)

end Sauer.Rigidity
