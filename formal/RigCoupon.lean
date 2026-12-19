import RigTwo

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
def Honest (F : Family α) (tip : Finset α → α) (U : Finset α) (C : Family α) : Prop :=
  ∀ T ∈ F, T ⊆ insert (tip U) U → Pays C T

def Discount (F : Family α) (tip : Finset α → α) (U : Finset α) : Prop :=
  ∃ C : Family α, Uniform 3 C ∧ Honest F tip U C ∧ C.card ≤ 2

def Middle (M F : Family α) (U : Finset α) : Prop := (marks M F U).card = 3

def FullRow (M F : Family α) (U : Finset α) : Prop := (marks M F U).card = 4

theorem Tops.cases_row (m : Tops M F tip) (i : U ∈ M) :
    Dual M F U ∨ Middle M F U ∨ FullRow M F U := by
  have a := m.many _ i
  have b := m.toData.card i
  unfold Dual Middle FullRow
  omega

theorem Tops.discount (m : Tops M F tip) (i : U ∈ M) (l : (marks M F U).card ≤ 3)
    (n : ∀ T, ¬Extra M F tip U T) : Discount F tip U := by
  let A := insert (tip U) (marks M F U)
  have z : A ⊆ insert (tip U) U := insert_subset_insert _ mark_sub
  obtain ⟨C,c,h,s⟩ := top_cover (m.toData.size i) (m.top _ i).out z
  have f : A.card ≤ (marks M F U).card + 1 := card_insert_le _ _
  refine ⟨C,c,?_,by omega⟩
  intro T t u
  rcases m.in_top i t u with e|⟨d,o⟩
  · subst T
    have g := h (tip U) (mem_insert_self _ _)
    rw [erase_insert (m.top _ i).out] at g
    exact g
  have a : d ∈ marks M F U := Classical.byContradiction fun k => n T ⟨t,d,k,o⟩
  exact (slice o) ▸ h d (mem_insert_of_mem a)

theorem Tops.middle (m : Tops M F tip) (i : U ∈ M) (a : Middle M F U) :
    Discount F tip U :=
  m.discount i (le_of_eq a) (fun _ => m.not_extra i a)

omit [DecidableEq α] in
theorem no_requests (U : Finset α) : Prescribed U ∅ :=
  ⟨fun _ i => (notMem_empty _ i).elim,fun _ i => (notMem_empty _ i).elim,
    by rw [card_empty]; decide⟩

end Sauer.Rigidity
