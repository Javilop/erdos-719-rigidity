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
def clauses (X : Family α) (tip : Finset α → α) (V : Finset α) :=
  X.filter fun S => S ⊆ insert (tip V) V

def vendors (M : Family α) (tip : Finset α → α) (S : Finset α) :=
  M.filter fun V => S ⊆ insert (tip V) V

theorem mem_clauses : S ∈ clauses X tip V ↔ S ∈ X ∧ S ⊆ insert (tip V) V := mem_filter

theorem mem_vendors : V ∈ vendors M tip S ↔ V ∈ M ∧ S ⊆ insert (tip V) V := mem_filter

theorem count_clauses (X M : Family α) (tip : Finset α → α) :
    (∑ V ∈ M, (clauses X tip V).card) = ∑ S ∈ X, (vendors M tip S).card := by
  let f (V S : Finset α) : ℕ := if S ⊆ insert (tip V) V then 1 else 0
  have a (V) : (clauses X tip V).card = ∑ S ∈ X, f V S := by
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  have b (S) : (vendors M tip S).card = ∑ V ∈ M, f V S := by
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  simp_rw [a,b]
  exact sum_comm

def credit (X D : Family α) (tip : Finset α → α) (U : Finset α) :=
  (clauses X tip U).card + fee D U

theorem count_discount (e : D ⊆ M) (X : Family α) (tip : Finset α → α) :
    (∑ U ∈ M, credit X D tip U) = (∑ S ∈ X, (vendors M tip S).card) + D.card := by
  unfold credit
  rw [sum_add_distrib,fee_total e,count_clauses]

theorem Tops.discounted (m : Tops M F tip) (i : U ∈ M) (c : Uniform 3 X)
    (k : X.card ≤ 2) (d : U ∈ D → Discount F tip U ∧ clauses X tip U = ∅) :
    ∃ C : Family α, Uniform 3 C ∧ Honest F tip U (C ∪ X) ∧ C.card + credit X D tip U ≤ 3 := by
  by_cases a : U ∈ D
  · obtain ⟨⟨C,p,h,z⟩,e⟩ := d a
    refine ⟨C,p,fun T t u => (h _ t u).mono subset_union_left,?_⟩
    rw [credit,e,card_empty,zero_add,fee,if_pos a]
    omega
  have b : Prescribed (insert (tip U) U) (clauses X tip U) :=
    ⟨fun _ j => c _ (mem_clauses.mp j).1,fun _ j => (mem_clauses.mp j).2,
      (card_filter_le _ _).trans k⟩
  obtain ⟨C,p,h,z⟩ := prescribed (m.toData.size i) (m.top _ i).out b
  refine ⟨C,p,?_,by rw [credit,fee,if_neg a,add_zero];exact z⟩
  exact fun T t u => (h _ (m.uniform _ t) u).mono (union_subset_union
    Subset.rfl (filter_subset _ _))

end Sauer.Rigidity
