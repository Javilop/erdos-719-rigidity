import RigStrict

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
theorem Residue.predicted (a : Residue M F U R G) (m : Tops R G tip) (s : Sole R G)
    (g : SameTip (Near F U) U w) : Saves M F 2 := by
  let bill (V : Finset α) := wants U V (· = w)
  have pres (V) (v : V ∈ R) : Prescribed (insert (tip V) V) (bill V) :=
    (wants_two (m.toData.size v) _).up (subset_insert _ _)
  obtain ⟨C,c,r,f,u⟩ := m.reserve s (empty_subset _) pres
    (fun _ i => (notMem_empty _ i).elim)
  obtain ⟨B,h,b,k⟩ := a.first
  refine ⟨insert B C,?_,?_,?_⟩
  · intro S i
    rcases mem_insert.mp i with rfl|e
    · exact h
    exact c _ e
  · intro T t
    by_cases v : Touch U T
    · by_cases e : T = U
      · exact ⟨B,mem_insert_self _ _,e.symm ▸ b⟩
      by_cases x : Private M F U T
      · exact ⟨B,mem_insert_self _ _,k _ x⟩
      obtain ⟨V,j,l⟩ := a.another t v e x
      obtain ⟨d,y,o⟩ := a.toData.outside a.row t (a.stuck t v e) v
      exact ((a.joint j t l o).paid (f V j) (g T d y ⟨t,v⟩ o)).mono (subset_insert _ _)
    exact Pays.mono (r _ (a.keep.mpr ⟨t,v⟩)) (subset_insert _ _)
  have := card_insert_le B C
  rw [a.size]
  omega

/-- Section 12. Complete separated tops save two even after the
neighbourhood of the weak row has been restored. -/
theorem Residue.separated (a : Residue M F U R G) (m : Tops R G tip) (s : Sole R G)
    (z : Pure R G R tip) : Saves M F 2 := by
  have pair (T) (t : Near F U T) (P) (p : Near F U P) : Touch T P :=
    a.complete m z t.1 p.1 t.2 p.2
  rcases direction (a.toData.pos a.row) pair with ⟨_,i,k⟩|⟨_,_,k⟩
  · exact a.simple (m.none s) i k
  exact a.predicted m s k

theorem Residue.with_tops (a : Residue M F U R G) (m : Tops R G tip)
    (n : ¬Saves R G 2) : Saves M F 1 := by
  have s := m.sole n
  by_cases b : Basic R G
  · rcases m.dichotomy n b with z|⟨k,V,j,z⟩
    · exact (a.separated m s z).weaken (by decide)
    exact a.except m j z k
  unfold Basic at b
  push Not at b
  obtain ⟨V,i,j⟩ := b
  exact a.middle m s i j

end Sauer.Rigidity
