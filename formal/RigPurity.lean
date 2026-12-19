import RigReduced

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
theorem Tops.dichotomy (m : Tops M F tip) (z : ¬Saves M F 2) (b : Basic M F) :
    Pure M F M tip ∨ Saves M F 1 ∧ ∃ U ∈ M, Pure M F (M.erase U) tip := by
  by_cases d : ∃ U ∈ M, Dual M F U
  · obtain ⟨U,i,l⟩ := d
    exact .inr ⟨m.dual_one (m.sole z) i l,U,i,m.delete_dual z b i l⟩
  have full (V) (j : V ∈ M) : FullRow M F V :=
    m.four_of_not_dual b j (fun e => d ⟨_,j,e⟩)
  by_cases a : Clear M tip
  · exact .inl ⟨full,a⟩
  unfold Clear at a
  push Not at a
  obtain ⟨U,i,V,j,g,n⟩ := a
  refine .inr ⟨m.edge (m.sole z) i j n g,U,i,
    fun W k => full _ (mem_erase.mp k).2,?_⟩
  intro A h B t p
  obtain ⟨e,k⟩ := mem_erase.mp h
  obtain ⟨f,l⟩ := mem_erase.mp t
  exact Classical.byContradiction fun w =>
    z (m.edges (m.sole z) i j k l g p n w e.symm f.symm)

/-- Test Lemma 2 with the family of four-sets in the tops themselves.
This forces every member to lie in a top when there is at most one dual row. -/
theorem Tops.exhaust (m : Tops M F tip) (s : Sole M F) (t : T ∈ F) :
    ∃ U ∈ M, T ⊆ insert (tip U) U := by
  classical
  let K := F.filter fun A => ∃ U ∈ M, A ⊆ insert (tip U) U
  have h : Inside M F tip K :=
    fun U i A j p => ⟨A,mem_filter.mpr ⟨j,U,i,p⟩,Subset.rfl⟩
  obtain ⟨S,u,f⟩ := m.small h s T t
  obtain ⟨j,U,i,v⟩ := mem_filter.mp u
  have e := eq_of_subset_of_card_le f ((m.uniform _ t).trans (m.uniform _ j).symm).le
  exact ⟨U,i,e ▸ v⟩

theorem Tops.pure (m : Tops M F tip) (n : ¬Saves M F 1) : Pure M F M tip := by
  have k : ¬Saves M F 2 := fun q => n (q.weaken (by decide))
  exact (m.dichotomy k (fun _ i j => n (m.one (m.sole k) i (m.middle i j)))).resolve_right
    (fun h => n h.1)

end Sauer.Rigidity
