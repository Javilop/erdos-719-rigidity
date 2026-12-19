import RigFive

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
/-- The extra top members are precisely those arising from an unmarked
deletion. A request is issued only when one of them is present. -/
def Extra (M F : Family α) (tip : Finset α → α) (U T : Finset α) : Prop :=
  T ∈ F ∧ ∃ d ∉ marks M F U, Owner U T d (tip U)

def proposal (M F : Family α) (tip : Finset α → α) (U : Finset α) :=
  insert (tip U) (marks M F U)

theorem Tops.five (m : Tops M F tip) (i : U ∈ M) : (insert (tip U) U).card = 5 := by
  rw [card_insert_of_notMem (m.top _ i).out,m.toData.size i]

theorem Tops.in_top (m : Tops M F tip) (i : U ∈ M) (t : T ∈ F)
    (a : T ⊆ insert (tip U) U) : T = U ∨ ∃ d, Owner U T d (tip U) := by
  obtain ⟨d,w,rfl⟩ := one_less (m.five i) (m.uniform _ t) a
  rcases mem_insert.mp w with h|j
  · subst d
    exact .inl (erase_insert (m.top _ i).out)
  have l := (m.top _ i).out
  exact .inr ⟨d,j,l,by ext x; simp only [mem_insert,mem_erase];grind⟩

theorem Tops.proposal_card (m : Tops M F tip) (i : U ∈ M) (z : Dual M F U) :
    (proposal M F tip U).card = 3 := by
  rw [proposal,card_insert_of_notMem (fun a => (m.top _ i).out (mark_sub a))]
  exact congrArg Nat.succ z

theorem proposed (k : Extra M F tip U T) : proposal M F tip U ⊆ T := by
  obtain ⟨_,d,n,o⟩ := k
  exact insert_subset o.fresh (fun _ z =>
    o.mem.mpr (.inr ⟨fun h => n (h ▸ z),mark_sub z⟩))

theorem Data.owner_touch (m : Data M F) (i : U ∈ M) (t : T ∈ F) (o : Owner U T d y) :
    Touch U T := by
  apply touching_face ((m.size i).trans (m.uniform _ t).symm)
    (C := U.erase d) _ (erase_subset _ _) (by rw [o.eq];exact subset_insert _ _)
  rw [m.short i o.hole,m.size i]

theorem Data.off_row (m : Data M F) (i : U ∈ M) (t : T ∈ F) (o : Owner U T d y) :
    T ∉ M :=
  fun j => o.new ((m.maximum.2.1 U i T j (m.owner_touch i t o)).symm ▸ o.fresh)

theorem Tops.not_extra (m : Tops M F tip) (i : U ∈ M) (n : (marks M F U).card = 3)
    (k : Extra M F tip U T) : False := by
  obtain ⟨t,d,g,o⟩ := k
  exact last m.maximum m.uniform i (m.top _ i) t (m.toData.off_row i t o)
    (m.toData.owner_touch i t o) o g n

end Sauer.Rigidity
