import RigEdges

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
theorem Tops.extra_edge (m : Tops M F tip) (s : Sole M F) (i : U ∈ M)
    (d : Dual M F U) (k : A ∈ M) (l : B ∈ M)
    (g : Linked tip A B) (f : A ≠ B) (e : U ≠ A) (h : U ≠ B) : Saves M F 2 := by
  by_cases a : Alone M tip U
  · obtain ⟨S,q⟩ := g
    have r : clauses {S} tip U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T z
      obtain ⟨j,o⟩ := mem_clauses.mp z
      obtain rfl := mem_singleton.mp j
      exact e (a _ k ⟨_,q.1,o,q.2.1⟩)
    refine m.joint s (singleton_subset_iff.mpr i) (X := {S})
      ?_ (by rw [card_singleton];decide) ?_ ?_
    · intro T j
      rw [mem_singleton.mp j,q.1]
    · intro T j
      rw [mem_singleton.mp j]
      exact ⟨m.isolated i d a,r⟩
    rw [card_singleton,sum_singleton,card_singleton]
    have := q.pair k l f
    omega
  unfold Alone at a
  push Not at a
  obtain ⟨V,j,o,n⟩ := a
  exact m.edges s i j k l o g n f e h

def Pure (M F R : Family α) (tip : Finset α → α) : Prop :=
  (∀ U ∈ R, FullRow M F U) ∧ Clear R tip

def Basic (M F : Family α) : Prop :=
  ∀ U ∈ M, ¬Middle M F U

theorem Tops.four_of_not_dual (m : Tops M F tip) (b : Basic M F) (i : U ∈ M)
    (n : ¬ Dual M F U) : FullRow M F U :=
  ((m.cases_row i).resolve_left n).resolve_left (b _ i)

theorem Tops.dual_one (m : Tops M F tip) (s : Sole M F) (i : U ∈ M)
    (d : Dual M F U) : Saves M F 1 := by
  by_cases a : Alone M tip U
  · exact m.one s i (m.isolated i d a)
  unfold Alone at a
  push Not at a
  obtain ⟨V,j,o,n⟩ := a
  exact m.edge s i j n o

theorem Tops.delete_dual (m : Tops M F tip) (z : ¬Saves M F 2)
    (b : Basic M F) (i : U ∈ M) (d : Dual M F U) :
    Pure M F (M.erase U) tip := by
  have s := m.sole z
  constructor
  · intro V j
    obtain ⟨n,k⟩ := mem_erase.mp j
    exact m.four_of_not_dual b k (fun e => n (s _ k _ i e d))
  intro V j W l g
  obtain ⟨e,k⟩ := mem_erase.mp j
  obtain ⟨h,r⟩ := mem_erase.mp l
  exact Classical.byContradiction fun n => z (m.extra_edge s i d k r g n e.symm h.symm)

end Sauer.Rigidity
