import RigArrow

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
/-- Only distinct triples requested by the senders at V count. -/
def requests (M F : Family α) (tip : Finset α → α) (D : Family α) (V : Finset α) :=
  by
    classical
    exact (D.filter (fun U => Arrow M F tip U V)).image (proposal M F tip)

theorem requested : S ∈ requests M F tip D V ↔
    ∃ U ∈ D, Arrow M F tip U V ∧ proposal M F tip U = S := by
  classical
  simp only [requests,mem_image,mem_filter,and_assoc]

theorem requests_cap : (requests M F tip D V).card ≤ D.card := by
  classical
  exact card_image_le.trans (card_filter_le _ _)

theorem Tops.requests_self (m : Tops M F tip) (i : U ∈ M) (d : U ∈ D) :
    (requests M F tip D U).card ≤ D.card - 1 := by
  classical
  have n : D.filter (fun V => Arrow M F tip V U) ⊆ D.erase U := by
    intro V j
    obtain ⟨l,r⟩ := mem_filter.mp j
    exact mem_erase.mpr ⟨fun h => m.no_loop i (h ▸ r),l⟩
  rw [← card_erase_of_mem d]
  exact card_image_le.trans (card_le_card n)

structure Senders (M F : Family α) (D : Family α) : Prop where
  rows : D ⊆ M
  dual : ∀ U ∈ D, Dual M F U

structure Transfer (M F : Family α) (tip : Finset α → α) (D : Family α) :
    Prop extends Senders M F D where
  capacity : ∀ V ∈ M, (requests M F tip D V).card ≤ 2
  here : ∀ V ∈ D, (requests M F tip D V).card ≤ 1
  apart : ∀ U ∈ M, ∀ V ∈ M, Dual M F U → Dual M F V →
    (requests M F tip D U).Nonempty → (requests M F tip D V).Nonempty →
    tip U = tip V → U = V

theorem Tops.receive (m : Tops M F tip) (s : Transfer M F tip D) (i : V ∈ M) :
    Prescribed V (requests M F tip D V) := by
  refine ⟨?_,?_,s.capacity _ i⟩
  · intro S j
    obtain ⟨U,l,_,rfl⟩ := requested.mp j
    exact m.proposal_card (s.rows l) (s.dual _ l)
  intro S j
  obtain ⟨U,_,k,rfl⟩ := requested.mp j
  exact k.2

end Sauer.Rigidity
