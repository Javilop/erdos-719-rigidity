import RigRequest
import RigMarks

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
structure LocalPurchase (M F : Family α) (tip : Finset α → α) (U : Finset α)
    (X C : Family α) : Prop where
  uniform : Uniform 3 C
  meets : X ⊆ C
  keeps : X = ∅ → Dual M F U → Spent M F U C
  pays : ∀ T ∈ F, T ⊆ insert (tip U) U → Pays C T ∨ Extra M F tip U T

theorem Tops.sender (m : Tops M F tip) (i : U ∈ M) (d : Dual M F U)
    (p : Prescribed U X) (k : X.card ≤ 1) :
    ∃ C, LocalPurchase M F tip U X C ∧ C.card ≤ 2 := by
  by_cases n : X = ∅
  · subst X
    have q := m.toData.stamped_list i d
    refine ⟨_,⟨q.1,empty_subset _,fun _ _ _ l => stamped_mark l,?_⟩,q.2.2⟩
    intro T t u
    rcases m.in_top i t u with rfl|⟨a,o⟩
    · exact .inl (m.no_charge i)
    by_cases h : a ∈ marks M F U
    · exact .inl ⟨_,stamped_mark h,by rw [o.eq]; exact subset_insert _ _⟩
    exact .inr ⟨t,a,h,o⟩
  let S := stem M F tip U
  refine ⟨insert S X,⟨?_,subset_insert _ _,fun h => (n h).elim,?_⟩,
    (card_insert_le _ _).trans (by omega)⟩
  · intro R j
    rcases mem_insert.mp j with rfl|l
    · exact m.stem_card i d
    exact p.1 _ l
  intro T t u
  rcases m.in_top i t u with rfl|⟨a,o⟩
  · obtain ⟨A,j⟩ := nonempty_iff_ne_empty.mpr n
    exact .inl ⟨A,mem_insert_of_mem j,p.2.1 _ j⟩
  by_cases h : a ∈ marks M F U
  · exact .inl ⟨S,mem_insert_self _ _,stem_good o h⟩
  exact .inr ⟨t,a,h,o⟩

theorem Tops.receiver (m : Tops M F tip) (i : U ∈ M) (p : Prescribed U X) :
    ∃ C, LocalPurchase M F tip U X C ∧ C.card ≤ 3 ∧ TotalOn (insert (tip U) U) C := by
  by_cases s : X = ∅ ∧ Dual M F U
  · obtain ⟨n,d⟩ := s
    obtain ⟨C,c,k,h,q⟩ := prescribed_all (m.toData.size i) (m.top _ i).out
      ((m.toData.stamped_list i d).up (subset_insert _ _))
    exact ⟨C,⟨c,n ▸ empty_subset _,fun _ _ _ z => k (stamped_mark z),
      fun _ t b => .inl (h _ (m.uniform _ t) b)⟩,q,h⟩
  obtain ⟨C,c,k,h,q⟩ := prescribed_all (m.toData.size i) (m.top _ i).out
    (p.up (subset_insert _ _))
  exact ⟨C,⟨c,k,fun n d => (s ⟨n,d⟩).elim,
    fun _ t b => .inl (h _ (m.uniform _ t) b)⟩,q,h⟩

end Sauer.Rigidity
