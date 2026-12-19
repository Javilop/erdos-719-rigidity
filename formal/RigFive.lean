import RigTops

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
/-- The unhit rows on five points are indexed by the points
common to all prescribed triples. -/
def missing (S : Finset α) (X : Family α) :=
  S.filter fun d => ∀ A ∈ X, d ∈ A

def Prescribed (S : Finset α) (X : Family α) : Prop :=
  Uniform 3 X ∧ (∀ A ∈ X, A ⊆ S) ∧ X.card ≤ 2

def TotalOn (S : Finset α) (X : Family α) : Prop :=
  ∀ T : Finset α, T.card = 4 → T ⊆ S → Pays X T

theorem mem_missing : d ∈ missing S X ↔ d ∈ S ∧ ∀ A ∈ X, d ∈ A := mem_filter

theorem missing_sub (i : A ∈ X) (S : Finset α) : missing S X ⊆ A :=
  fun _ j => (mem_missing.mp j).2 _ i

theorem missing_bound (p : Prescribed S X) (s : S.card = 5) :
    (missing S X).card + 2 * X.card ≤ 6 := by
  have n := p.2.2
  by_cases k : 1 < X.card
  · obtain ⟨A,i,B,j,d⟩ := one_lt_card.mp k
    have a := missing_sub i S
    have b := missing_sub j S
    have c := p.1 A i
    have e := p.1 B j
    by_contra! h
    exact d ((eq_of_subset_of_card_le a (by omega)).symm.trans
      (eq_of_subset_of_card_le b (by omega)))
  by_cases i : X.Nonempty
  · obtain ⟨A,j⟩ := i
    have a := card_le_card (missing_sub j S)
    have b := p.1 A j
    omega
  have a : missing S X ⊆ S := filter_subset _ _
  have := card_le_card a
  have q : X.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp i)
  omega

theorem one_less (s : S.card = 5) (t : T.card = 4) (j : T ⊆ S) :
    ∃ d ∈ S, S.erase d = T := by
  obtain ⟨d,k,f⟩ : ∃ d ∈ S, d ∉ T := by
    by_contra! h
    have := card_le_card (show S ⊆ T from fun _ i => h _ i)
    omega
  exact ⟨d,k,(eq_of_subset_of_card_le
    (show T ⊆ S.erase d from fun _ x => mem_erase.mpr ⟨fun e => f (e ▸ x),j x⟩)
    (by rw [card_erase_of_mem k,t,s])).symm⟩

theorem prescribed (s : U.card = 4) (o : y ∉ U) (t : Prescribed (insert y U) X) :
    ∃ C : Family α, Uniform 3 C ∧ TotalOn (insert y U) (C ∪ X) ∧ C.card + X.card ≤ 3 := by
  have five : (insert y U).card = 5 := by rw [card_insert_of_notMem o,s]
  have sub : missing (insert y U) X ⊆ insert y U := filter_subset _ _
  obtain ⟨C,c,h,k⟩ := top_cover s o sub
  have := missing_bound t five
  refine ⟨C,c,?_,by omega⟩
  intro T a b
  obtain ⟨d,j,rfl⟩ := one_less five a b
  by_cases l : ∀ A ∈ X, d ∈ A
  · exact (h d (mem_missing.mpr ⟨j,l⟩)).mono subset_union_left
  push Not at l
  obtain ⟨A,i,x⟩ := l
  exact ⟨A,mem_union_right _ i,fun _ v => mem_erase.mpr ⟨fun g => x (g ▸ v),t.2.1 _ i v⟩⟩

theorem prescribed_all (s : U.card = 4) (o : y ∉ U) (t : Prescribed (insert y U) X) :
    ∃ C : Family α, Uniform 3 C ∧ X ⊆ C ∧ TotalOn (insert y U) C ∧ C.card ≤ 3 := by
  obtain ⟨C,c,h,l⟩ := prescribed s o t
  exact ⟨_,fun T k => (mem_union.mp k).elim (c T) (t.1 T),subset_union_right,h,
    (card_union_le _ _).trans l⟩

end Sauer.Rigidity
