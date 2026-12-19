import RigOrders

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
theorem Residue.low (a : Residue M F U R G) : (marks M F U).card ≤ 1 := by
  apply card_le_one.mpr
  intro d i e j
  obtain ⟨k,P,p,v⟩ := marked.mp i
  obtain ⟨l,Q,q,u⟩ := marked.mp j
  have g : P = Q := Classical.byContradiction fun n => a.weak ⟨P,Q,p,q,n⟩
  subst Q
  exact p.hit.unique k v l u

theorem Residue.unmarked (a : Residue M F U R G) (t : 2 ≤ S.card) :
    ∃ d ∈ S, d ∉ marks M F U := by
  by_contra! h
  have b : S ⊆ marks M F U := fun _ i => h _ i
  have := (card_le_card b).trans a.low
  omega

theorem Residue.shelter (a : Residue M F U R G) (A : Finset α) :
    ∃ d ∈ U, d ∉ marks M F U ∧ ((U ∩ A).card = 2 → d ∈ A) := by
  by_cases k : (U ∩ A).card = 2
  · obtain ⟨d,l,v⟩ := a.unmarked k.ge
    exact ⟨d,(mem_inter.mp l).1,v,fun _ => (mem_inter.mp l).2⟩
  obtain ⟨d,l,v⟩ := a.unmarked (S := U) (by rw [a.toData.size a.row];decide)
  exact ⟨d,l,v,fun x => (k x).elim⟩

theorem Residue.elsewhere (a : Residue M F U R G) (t : T ∈ F) (z : Touch U T)
    (b : d ∉ marks M F U) (e : (U ∩ A).card = 2 → d ∈ A)
    (o : Owner U T d w) : ∃ V ∈ R, V ≠ A ∧ JointOwner U V T d w := by
  have h : ¬Private M F U T := fun p => b (marked.mpr ⟨o.hole,_,p,o.not_hole⟩)
  have f : T ≠ U := fun r => o.new (r ▸ o.fresh)
  obtain ⟨V,j,l⟩ := a.another t z f h
  have g := a.joint j t l o
  exact ⟨V,j,fun r => by subst V;exact g.away (e g.size),g⟩

end Sauer.Rigidity
