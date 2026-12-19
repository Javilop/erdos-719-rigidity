import RigPoor
import RigLedger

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
structure Residue (M F : Family α) (U : Finset α) (R G : Family α) :
    Prop extends Data M F where
  row : U ∈ M
  weak : ¬Many M F U
  rows : R = M \ {U}
  family : G = Rigidity.peel F {U}

theorem Data.residue (m : Data M F) (e : poor M F = {U}) :
    Residue M F U (M \ {U}) (Rigidity.peel F {U}) := by
  obtain ⟨i,w⟩ := mem_poor.mp (show U ∈ poor M F from by rw [e];exact mem_singleton_self _)
  exact ⟨m,i,w,rfl,rfl⟩

theorem Residue.smaller (a : Residue M F U R G) : Data R G := by
  rw [a.rows,a.family]
  exact a.toData.peel (singleton_subset_iff.mpr a.row)

theorem Residue.mem (a : Residue M F U R G) : V ∈ R ↔ V ∈ M ∧ V ≠ U := by
  rw [a.rows,mem_sdiff,mem_singleton]

theorem Residue.keep (a : Residue M F U R G) : T ∈ G ↔ T ∈ F ∧ ¬Touch U T := by
  rw [a.family,mem_peel]
  simp

theorem Residue.left (a : Residue M F U R G) (j : V ∈ R) :
    (U ∩ V).card ≤ 2 :=
  a.toData.meet a.row (a.mem.mp j).1 (a.mem.mp j).2.symm

theorem Residue.size (a : Residue M F U R G) : M.card = R.card + 1 := by
  rw [a.rows,sdiff_singleton_eq_erase,card_erase_of_mem a.row]
  have z := card_pos.mpr (show M.Nonempty from ⟨_,a.row⟩)
  omega

theorem Residue.tail (a : Residue M F U R G) (p : Saves R G 2) : Saves M F 1 := by
  obtain ⟨C,c,h,s⟩ := p
  obtain ⟨X,x,q,t⟩ := a.toData.pay_deleted (singleton_subset_iff.mpr a.row)
  refine ⟨C ∪ X,fun T i => (mem_union.mp i).elim (c T) (x T),?_,?_⟩
  · intro T i
    by_cases b : T ∈ G
    · exact Pays.mono (h _ b) subset_union_left
    exact (t _ i (a.family ▸ b)).mono subset_union_right
  have := card_union_le C X
  rw [card_singleton] at q
  rw [a.size]
  omega

theorem Residue.stuck (a : Residue M F U R G) (_t : T ∈ F)
    (n : Touch U T) (z : T ≠ U) : T ∉ M :=
  fun i => z (a.maximum.2.1 _ i _ a.row n.symm)

theorem Residue.another (a : Residue M F U R G) (t : T ∈ F)
    (n : Touch U T) (z : T ≠ U) (x : ¬Private M F U T) : ∃ V ∈ R, Touch V T := by
  by_contra! h
  refine x ⟨t,a.stuck t n z,n,?_⟩
  intro V i k
  exact Classical.byContradiction fun e => h _ (a.mem.mpr ⟨i,e⟩) k

end Sauer.Rigidity
