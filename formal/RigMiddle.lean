import RigProtect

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
theorem Residue.attach (a : Residue M F U R G) (c : Uniform 3 C) (h : Covers G C)
    (x : Uniform 3 X) (p : ∀ T ∈ F, Touch U T → Pays (C ∪ X) T)
    (q : C.card + X.card ≤ 3 * R.card + 2) : Saves M F 1 := by
  refine ⟨C ∪ X,fun _ i => (mem_union.mp i).elim (c _) (x _),?_,?_⟩
  · intro T t
    by_cases v : Touch U T
    · exact p T t v
    exact Pays.mono (h _ (a.keep.mpr ⟨t,v⟩)) subset_union_left
  rw [a.size]
  have := card_union_le C X
  omega

/-- All but a protected three-mark row take up to two prescriptions.
The missing face of the weak row cannot leave a bill at that row. -/
theorem Residue.middle (a : Residue M F U R G) (m : Tops R G tip)
    (s : Sole R G) (i : A ∈ R) (j : Middle R G A) : Saves M F 1 := by
  obtain ⟨d,k,b,e⟩ := a.shelter A
  let bill (V : Finset α) := if V = A then (∅ : Family α) else wants U V (fun _ => True)
  have pres (V) (v : V ∈ R) : Prescribed (insert (tip V) V) (bill V) := by
    unfold bill
    split_ifs
    · exact no_requests _
    exact (wants_two (m.toData.size v) _).up (subset_insert _ _)
  have h (V) (v : V ∈ ({A} : Family α)) : Discount G tip V ∧ bill V = ∅ := by
    obtain rfl := mem_singleton.mp v
    exact ⟨m.middle i j,if_pos rfl⟩
  obtain ⟨C,c,r,f,u⟩ := m.reserve s (singleton_subset_iff.mpr i) pres h
  obtain ⟨x,g,z⟩ := keep_size (a.toData.size a.row) (singleton_subset_iff.mpr k)
    (by rw [card_singleton];decide)
  rw [card_singleton] at u z
  refine a.attach c r x ?_ (by omega)
  intro T t v
  by_cases o : Pays (kept U {d}) T
  · exact o.mono subset_union_right
  have n : T ≠ U := fun w => o (w.symm ▸ g)
  obtain ⟨y,w,l⟩ := a.toData.outside a.row t (a.stuck t v n) v
  have l' : Owner U T d w := mem_singleton.mp (lost l o) ▸ l
  obtain ⟨V,p,nv,q⟩ := a.elsewhere t v b e l'
  have yb : wants U V (fun _ => True) ⊆ C := by simpa [bill,nv] using f V p
  exact (q.paid yb True.intro).mono subset_union_left

end Sauer.Rigidity
