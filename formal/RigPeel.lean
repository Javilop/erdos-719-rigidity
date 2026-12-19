import RigSetup
import OrRates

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
/-- Remove the neighbourhoods of a subcollection of the packing. -/
def peel (F D : Family α) := by
  classical
  exact F.filter fun T => ∀ U ∈ D, ¬Touch U T

theorem mem_peel : T ∈ peel F D ↔ T ∈ F ∧ ∀ U ∈ D, ¬Touch U T := by
  classical
  exact mem_filter

theorem peel_of_neighbour (t : T ∈ F) (e : T ∉ peel F D) : ∃ U ∈ D, Touch U T := by
  by_contra! h
  exact e (mem_peel.mpr ⟨t,h⟩)

theorem Data.peel (m : Data M F) (d : D ⊆ M) : Data (M \ D) (peel F D) := by
  refine ⟨⟨?_,?_,?_⟩,fun _ t => m.uniform _ (mem_peel.mp t).1⟩
  · intro U u
    obtain ⟨i,j⟩ := mem_sdiff.mp u
    exact mem_peel.mpr ⟨m.maximum.1 i,fun V v r =>
      j (m.maximum.2.1 V (d v) U i r ▸ v)⟩
  · exact fun _ i _ j => m.maximum.2.1 _ (mem_sdiff.mp i).1 _ (mem_sdiff.mp j).1
  intro N v p
  have a : Products.Apart D N := fun U i T t => (mem_peel.mp (v t)).2 _ i
  have b := a.packed (fun _ i _ j => m.maximum.2.1 _ (d i) _ (d j)) p
  have k := m.maximum.2.2 _ (union_subset (d.trans m.maximum.1)
    (fun _ j => (mem_peel.mp (v j)).1)) b
  rw [card_union_of_disjoint a.disjoint] at k
  rw [card_sdiff_of_subset d]
  omega

theorem peel_private (d : D ⊆ M) (i : U ∈ M \ D) :
    Private (M \ D) (peel F D) U P ↔ Private M F U P := by
  constructor
  · intro g
    obtain ⟨p,h⟩ := mem_peel.mp g.mem
    refine ⟨p,fun j => g.out (mem_sdiff.mpr ⟨j,fun k =>
      h _ k (self_touch P)⟩),g.hit,?_⟩
    exact fun V j n => g.only _ (mem_sdiff.mpr ⟨j,fun k => h _ k n⟩) n
  intro g
  refine ⟨mem_peel.mpr ⟨g.mem,?_⟩,fun j => g.out (mem_sdiff.mp j).1,g.hit,
    fun _ j => g.only _ (mem_sdiff.mp j).1⟩
  intro V v t
  exact (mem_sdiff.mp i).2 (g.only V (d v) t ▸ v)

end Sauer.Rigidity
