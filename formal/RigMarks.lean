import RigExtra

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
def stamped (M F : Family α) (U : Finset α) :=
  (marks M F U).image U.erase

def stem (M F : Family α) (tip : Finset α → α) (U : Finset α) :=
  insert (tip U) (U \ marks M F U)

theorem stamped_mark (d : a ∈ marks M F U) : U.erase a ∈ stamped M F U :=
  mem_image_of_mem _ d

theorem Data.stamped_list (m : Data M F) (i : U ∈ M) (d : Dual M F U) :
    Prescribed U (stamped M F U) := by
  refine ⟨?_,?_,card_image_le.trans (le_of_eq d)⟩
  · intro S j
    obtain ⟨a,k,rfl⟩ := mem_image.mp j
    exact m.short i (mark_sub k)
  intro S j
  obtain ⟨a,_,rfl⟩ := mem_image.mp j
  exact erase_subset _ _

theorem Tops.stem_card (m : Tops M F tip) (i : U ∈ M) (d : Dual M F U) :
    (stem M F tip U).card = 3 := by
  have n : tip U ∉ U \ marks M F U := fun k => (m.top _ i).out (mem_sdiff.mp k).1
  unfold Dual at d
  rw [stem,card_insert_of_notMem n,card_sdiff_of_subset mark_sub,d,m.toData.size i]

theorem stem_good (o : Owner U T a (tip U)) (n : a ∈ marks M F U) :
    stem M F tip U ⊆ T := by
  refine insert_subset o.fresh ?_
  intro x j
  obtain ⟨h,k⟩ := mem_sdiff.mp j
  exact o.mem.mpr (.inr ⟨fun e => k (e.symm ▸ n),h⟩)

theorem Tops.no_charge (m : Tops M F tip) (i : U ∈ M) :
    Pays (stamped M F U) U := by
  obtain ⟨a,k⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (m.many _ i))
  exact ⟨_,stamped_mark k,erase_subset _ _⟩

omit [DecidableEq α] in
theorem Prescribed.up (h : Prescribed U X) (s : U ⊆ V) : Prescribed V X :=
  ⟨h.1,fun _ i => (h.2.1 _ i).trans s,h.2.2⟩

end Sauer.Rigidity
