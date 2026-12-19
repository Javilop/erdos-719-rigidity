import RigBudget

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
def Shared (tip : Finset α → α) (U V S : Finset α) : Prop :=
  S.card = 3 ∧ S ⊆ insert (tip U) U ∧ S ⊆ insert (tip V) V

def Linked (tip : Finset α → α) (U V : Finset α) : Prop :=
  ∃ S, Shared tip U V S

def Clear (M : Family α) (tip : Finset α → α) : Prop :=
  ∀ U ∈ M, ∀ V ∈ M, Linked tip U V → U = V

def Alone (M : Family α) (tip : Finset α → α) (U : Finset α) : Prop :=
  ∀ V ∈ M, Linked tip U V → U = V

theorem Shared.flip (p : Shared tip U V S) : Shared tip V U S :=
  ⟨p.1,p.2.2,p.2.1⟩

theorem Linked.flip (p : Linked tip U V) : Linked tip V U :=
  ⟨p.choose,p.choose_spec.flip⟩

theorem Shared.earns (p : Shared tip U V S) (i : U ∈ M) (j : V ∈ M) :
    ({U,V} : Family α) ⊆ vendors M tip S :=
  insert_subset (mem_vendors.mpr ⟨i,p.2.1⟩)
    (singleton_subset_iff.mpr (mem_vendors.mpr ⟨j,p.2.2⟩))

theorem Shared.pair (p : Shared tip U V S) (i : U ∈ M) (j : V ∈ M) (n : U ≠ V) :
    2 ≤ (vendors M tip S).card :=
  (card_pair n).symm.le.trans (card_le_card (p.earns i j))

theorem Tops.isolated (m : Tops M F tip) (i : U ∈ M) (d : Dual M F U)
    (a : Alone M tip U) : Discount F tip U := by
  apply m.discount i ((le_of_eq d).trans (by decide))
  intro T k
  obtain ⟨V,j,r⟩ := m.open_arrow i k
  have b : Linked tip U V := ⟨_,m.proposal_card i d,
    insert_subset_insert _ mark_sub,r.2.trans (subset_insert _ _)⟩
  have e := a _ j b
  exact m.no_loop i (e.symm ▸ r)

theorem Tops.joint (m : Tops M F tip) (s : Sole M F) (e : D ⊆ M)
    (c : Uniform 3 X) (k : X.card ≤ 2)
    (d : ∀ U ∈ D, Discount F tip U ∧ clauses X tip U = ∅)
    (w : X.card + l ≤ (∑ S ∈ X, (vendors M tip S).card) + D.card) : Saves M F l := by
  choose! parts p h q using fun U (i : U ∈ M) => m.discounted i c k (d U)
  rw [← count_discount e] at w
  refine save_of_bundle p q c w (m.small ?_ s)
  exact fun U i T t v => (h _ i _ t v).mono
    (union_subset_union (bundle_sub parts i) Subset.rfl)

end Sauer.Rigidity
