import OneDiscount
import Regions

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
structure Data (M F : Family α) : Prop where
  maximum : MaximalSize F M
  uniform : Uniform 4 F

def Rich (M F : Family α) : Prop :=
  ∀ U ∈ M, Many M F U

/-- Saving l from a budget of three times the packing size. -/
def Saves (M F : Family α) (l : ℕ) : Prop :=
  ∃ C : Family α, Uniform 3 C ∧ Covers F C ∧ C.card + l ≤ 3 * M.card

def CoverCost (F : Family α) (k : ℕ) : Prop :=
  ∃ C : Family α, Uniform 3 C ∧ Covers F C ∧ C.card ≤ k

omit [DecidableEq α] in
theorem Saves.weaken (p : Saves M F l) (d : k ≤ l) : Saves M F k := by
  obtain ⟨C,c,h,s⟩ := p
  exact ⟨C,c,h,by omega⟩

omit [DecidableEq α] in
theorem Saves.desired (p : Saves M F l) : Desired F M 3 := by
  obtain ⟨C,c,h,s⟩ := p
  exact ⟨C,c,h,by omega⟩

theorem Data.size (p : Data M F) (i : U ∈ M) : U.card = 4 :=
  p.uniform _ (p.maximum.1 i)

theorem Data.pos (p : Data M F) (i : U ∈ M) : U.Nonempty :=
  card_pos.mp ((p.size i).symm ▸ (show 0 < 4 by decide))

theorem Data.card (p : Data M F) (i : U ∈ M) : (marks M F U).card ≤ 4 :=
  (card_le_card mark_sub).trans (p.size i).le

theorem Data.short (p : Data M F) (i : U ∈ M) (d : a ∈ U) :
    (U.erase a).card = 3 := by
  rw [card_erase_of_mem d,p.size i]

theorem Data.outside (p : Data M F) (i : U ∈ M) (m : T ∈ F) (n : T ∉ M)
    (k : Touch U T) : ∃ d y, Owner U T d y :=
  Sauer.Exchanges.Triples.outside p.maximum p.uniform i m n k

theorem Data.share (p : Data M F) (i : U ∈ M) (j : V ∈ M) (k : S.card = 3)
    (s : S ⊆ U) (t : S ⊆ V) : U = V :=
  p.maximum.2.1 _ i _ j (touching_face ((p.size i).trans (p.size j).symm)
    (by rw [k,p.size i]) s t)

theorem Data.meet (p : Data M F) (i : U ∈ M) (j : V ∈ M)
    (n : U ≠ V) : (U ∩ V).card ≤ 2 := by
  by_contra! h
  obtain ⟨S,hS,c⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ (U ∩ V).card from h)
  exact n (p.share i j c (hS.trans inter_subset_left) (hS.trans inter_subset_right))

end Sauer.Rigidity
