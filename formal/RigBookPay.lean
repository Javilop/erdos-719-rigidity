import RigBooks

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
theorem Data.save_book (m : Data M F) (g : Rich M F) (i : U ∈ M)
    (n : (marks M F U).card ≤ 1) : Saves M F 2 := by
  let charge := fun V : Finset α => if V = U then 2 else 0
  have each (V : Finset α) (j : V ∈ M) :
      ∃ C : Family α, Uniform 3 C ∧ C.card + charge V ≤ 3 ∧
        Lenient M F V C (fun _ => V ∈ ({U} : Family α) ∧ True) := by
    by_cases v : V = U
    · subst V
      obtain ⟨d,e,f,p,q,b⟩ := leaves m.maximum m.uniform i n (g _ i)
      have k := book_single m i p q b
      refine ⟨{U.erase d},?_,by simp [charge],?_⟩
      · simpa only [Uniform,mem_singleton,forall_eq] using m.short i p.old
      simpa only [mem_singleton,and_true] using k
    obtain ⟨C,c,h,t⟩ := m.affordable j (g _ j)
    exact ⟨C,c,by simpa [charge,v] using t,⟨h.1,fun T t a b d => .inl (h.2 T t a b d)⟩⟩
  choose! parts u l k using each
  have ok : GoodDiscount M F {U} (fun _ _ => True) := by
    intro T h a V v _ _
    exact ⟨live_card m.maximum m.uniform h a,fun _ w _ _ =>
      (mem_singleton.mp v).trans (mem_singleton.mp w).symm⟩
  have t := use_discount m.maximum m.uniform ok
    (fun V j => (k V j).enlarge (bundle_sub parts j))
  exact ⟨_,bundle_uniform u,t,(Nat.add_le_add_left (charge_one i charge (l := 2)
    (by simp [charge])) _).trans (bundle_cost l)⟩

theorem Data.many_rows (m : Data M F) (g : Rich M F) (n : ¬Saves M F 2) :
    ∀ U ∈ M, 2 ≤ (marks M F U).card :=
  fun _ i => Nat.le_of_not_gt fun d => n (m.save_book g i (by omega))

end Sauer.Rigidity
