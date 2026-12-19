import RigCoupon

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
variable {bill : Finset α → Family α}

theorem Tops.choice (m : Tops M F tip) (i : U ∈ M)
    (b : Prescribed (insert (tip U) U) (bill U))
    (d : U ∈ D → Discount F tip U ∧ bill U = ∅) :
    ∃ C : Family α, Uniform 3 C ∧ Honest F tip U C ∧ bill U ⊆ C ∧ C.card + fee D U ≤ 3 := by
  by_cases a : U ∈ D
  · obtain ⟨⟨C,c,h,k⟩,t⟩ := d a
    exact ⟨C,c,h,by rw [t]; exact empty_subset _,by rw [fee,if_pos a];omega⟩
  obtain ⟨C,c,k,h,q⟩ := prescribed_all (m.toData.size i) (m.top _ i).out b
  exact ⟨C,c,fun _ t v => h _ (m.uniform _ t) v,k,by simpa [fee,a] using q⟩

theorem Tops.reserve (m : Tops M F tip) (s : Sole M F) (e : D ⊆ M)
    (b : ∀ U ∈ M, Prescribed (insert (tip U) U) (bill U))
    (d : ∀ U ∈ D, Discount F tip U ∧ bill U = ∅) :
    ∃ C : Family α, Uniform 3 C ∧ Covers F C ∧ (∀ U ∈ M, bill U ⊆ C) ∧
      C.card + D.card ≤ 3 * M.card := by
  choose! parts c h k q using fun U (i : U ∈ M) => m.choice i (b _ i) (d U)
  have f := bundle_cost q
  rw [fee_total e] at f
  refine ⟨_,bundle_uniform c,?_,fun U i => (k _ i).trans (bundle_sub parts i),f⟩
  exact m.small (fun U i T t v => (h _ i _ t v).mono (bundle_sub parts i)) s

theorem Tops.cut (m : Tops M F tip) (s : Sole M F) (e : D ⊆ M)
    (d : ∀ U ∈ D, Discount F tip U) : Saves M F D.card := by
  obtain ⟨C,c,k,_,q⟩ := m.reserve (bill := fun _ => ∅) s e
    (fun _ _ => no_requests _) (fun _ i => ⟨d _ i,rfl⟩)
  exact ⟨C,c,k,q⟩

theorem Tops.one (m : Tops M F tip) (s : Sole M F) (i : U ∈ M)
    (d : Discount F tip U) : Saves M F 1 := by
  simpa only [card_singleton] using m.cut s (singleton_subset_iff.mpr i)
    (fun _ j => (mem_singleton.mp j).symm ▸ d)

theorem Tops.none (m : Tops M F tip) (s : Sole M F) : Saves M F 0 := by
  simpa only [card_empty] using m.cut s (empty_subset _)
    (fun _ i => (notMem_empty _ i).elim)

end Sauer.Rigidity
