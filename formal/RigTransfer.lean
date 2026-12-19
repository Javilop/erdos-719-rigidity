import RigDispatch
import RigSeparation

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
/-- Lemma 3. Every admissible set of senders saves its cardinality. -/
theorem Tops.save_transfers (m : Tops M F tip) (s : Transfer M F tip D) :
    Saves M F D.card := by
  choose! parts h c l using fun U (i : U ∈ M) => m.purchase s i
  have b := bundle_cost c
  rw [fee_total s.rows] at b
  refine ⟨_,bundle_uniform (parts := parts) (fun _ i => (h _ i).uniform),?_,b⟩
  apply m.paid _ (s.separation h)
  intro U i T t k
  by_cases d : U ∈ D
  · rcases (h _ i).pays _ t k with v|x
    · exact v.mono (bundle_sub parts i)
    exact m.delivery i d h x
  exact (l _ i d _ (m.uniform _ t) k).mono (bundle_sub parts i)

theorem Tops.two_transfer (m : Tops M F tip) (s : Senders M F D) (b : D.card ≤ 2)
    (a : ∀ U ∈ M, ∀ V ∈ M, Dual M F U → Dual M F V →
      (requests M F tip D U).Nonempty → (requests M F tip D V).Nonempty →
      tip U = tip V → U = V) : Transfer M F tip D := by
  refine ⟨s,fun _ _ => requests_cap.trans b,?_,a⟩
  intro V j
  exact (m.requests_self (s.rows j) j).trans (by omega)

theorem pair_senders (i : U ∈ M) (j : V ∈ M) (d : Dual M F U) (e : Dual M F V) :
    Senders M F {U,V} := by
  refine ⟨insert_subset i (singleton_subset_iff.mpr j),?_⟩
  intro W w
  exact (mem_insert.mp w).elim (fun h => h.symm ▸ d)
    (fun h => (mem_singleton.mp h).symm ▸ e)

end Sauer.Rigidity
