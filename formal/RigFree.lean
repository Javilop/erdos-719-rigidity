import RigFan
import RigClique
import RigOrders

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
def Misses (F : Family α) (U A T : Finset α) : Prop :=
  T ∈ F ∧ Touch U T ∧ ¬Pays (kept U A) T

theorem Residue.misses (a : Residue M F U R G) (s : A ⊆ U) (l : A.card = 2)
    (b : Misses F U A T) : ∃ d ∈ A, ∃ w, Owner U T d w := by
  obtain ⟨t,v,x⟩ := b
  have g := (keep_size (a.toData.size a.row) s (by omega)).2.1
  have n : T ≠ U := fun e => x (e.symm ▸ g)
  obtain ⟨d,w,o⟩ := a.toData.outside a.row t (a.stuck t v n) v
  exact ⟨d,lost o x,w,o⟩

theorem Residue.free (a : Residue M F U R G) (j : V ∈ R) (s : A ⊆ U) (l : A.card = 2)
    (y : U ∩ V ⊆ A) (b : Misses F U A T) : ¬Touch V T := by
  obtain ⟨d,k,w,o⟩ := a.misses s l b
  intro t
  have q := a.joint j b.1 t o
  have e : U ∩ V = A := eq_of_subset_of_card_le y (l.trans q.size.symm).le
  exact q.away (mem_inter.mp (e.symm ▸ k)).2

theorem Residue.pool (a : Residue M F U R G) (m : Tops R G tip) (j : V ∈ R)
    (z : Pure R G (R.erase V) tip) (s : A ⊆ U) (l : A.card = 2) (y : U ∩ V ⊆ A)
    (T) (b : Misses F U A T) (P) (c : Misses F U A P) : Touch T P := by
  apply a.clique m z b.1 c.1 b.2.1 c.2.1
  intro W i n
  have e : W = V := Classical.byContradiction fun k => n (mem_erase.mpr ⟨k,i⟩)
  subst W
  exact ⟨a.free j s l y b,a.free j s l y c⟩

theorem Residue.last (a : Residue M F U R G) (m : Tops R G tip) (j : V ∈ R)
    (z : Pure R G (R.erase V) tip) (s : A ⊆ U) (l : A.card = 2) (y : U ∩ V ⊆ A) :
    ∃ B : Finset α, B.card = 3 ∧ ∀ T, Misses F U A T → B ⊆ T := by
  rcases direction (a.toData.pos a.row) (a.pool m j z s l y) with ⟨d,i,k⟩|⟨w,i,k⟩
  · refine ⟨U.erase d,a.toData.short a.row i,?_⟩
    intro T b
    obtain ⟨_,_,_,o⟩ := a.misses s l b
    exact deletion_face k b o
  refine ⟨insert w (U \ A),?_,?_⟩
  · rw [card_insert_of_notMem (fun t => i (mem_sdiff.mp t).1),card_sdiff_of_subset s,
      l,a.toData.size a.row]
  intro T b
  obtain ⟨_,h,_,o⟩ := a.misses s l b
  exact tip_face k b o h

end Sauer.Rigidity
