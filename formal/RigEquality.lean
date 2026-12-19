import RigLower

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
theorem BlockFamily.cost (b : BlockFamily F n) (c : Uniform 3 C) (h : Covers F C) :
    3 * n ≤ C.card := by
  obtain ⟨B,s,rfl,e,p⟩ := b
  have dis : Set.PairwiseDisjoint ↑B (within C) := by
    intro U i V j n
    apply disjoint_left.mpr
    intro A k l
    obtain ⟨t,z⟩ := mem_within.mp k
    have q := (card_le_card (subset_inter z (mem_within.mp l).2)).trans (e _ i _ j n)
    rw [c _ t] at q
    omega
  have small : B.biUnion (within C) ⊆ C := by
    intro S j
    obtain ⟨U,_,k⟩ := mem_biUnion.mp j
    exact (mem_within.mp k).1
  have q := card_le_card small
  rw [card_biUnion dis] at q
  have a (U) (i : U ∈ B) : 3 ≤ (within C U).card :=
    lower_five (s _ i) c (fun T t k => h _ ((p T).mpr ⟨t,U,i,k⟩))
  have g := sum_le_sum a
  rw [sum_const,smul_eq_mul,mul_comm B.card] at g
  exact g.trans q

theorem BlockFamily.tight (b : BlockFamily F M.card) : ¬Saves M F 1 := by
  rintro ⟨C,c,h,q⟩
  have := b.cost c h
  omega

theorem Data.vacant (m : Data M F) (z : M = ∅) : F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T t
  have s : ({T} : Family α) ⊆ F := singleton_subset_iff.mpr t
  have k : Packed ({T} : Family α) := fun _ i _ j _ =>
    (mem_singleton.mp i).trans (mem_singleton.mp j).symm
  have := m.maximum.2.2 _ s k
  rw [card_singleton,z,card_empty] at this
  omega

theorem Data.rich (m : Data M F) (g : Rich M F) :
    Saves M F 0 ∧ (¬Saves M F 1 ↔ BlockFamily F M.card) := by
  refine ⟨?_,?_,fun h => h.tight⟩
  · by_cases s : Saves M F 2
    · exact s.weaken (by decide)
    by_cases b : M.Nonempty
    · obtain ⟨U,i⟩ := b
      obtain ⟨tip,t⟩ := m.tops g s i
      exact t.none (t.sole s)
    have z := m.vacant (not_nonempty_iff_eq_empty.mp b)
    exact ⟨∅,fun _ i => (notMem_empty _ i).elim,
      fun T i => (notMem_empty T (z ▸ i)).elim,by simp⟩
  intro n
  by_cases b : M.Nonempty
  · obtain ⟨U,i⟩ := b
    have s : ¬Saves M F 2 := fun z => n (z.weaken (by decide))
    obtain ⟨tip,t⟩ := m.tops g s i
    exact t.blocks (t.sole s) (t.pure n)
  have e := not_nonempty_iff_eq_empty.mp b
  have z := m.vacant e
  rw [e,z]
  exact ⟨∅,fun _ i => (notMem_empty _ i).elim,rfl,
    fun _ i => (notMem_empty _ i).elim,by simp⟩

end Sauer.Rigidity
