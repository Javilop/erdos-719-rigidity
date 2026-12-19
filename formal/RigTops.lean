import RigBookPay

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
structure Tops (M F : Family α) (tip : Finset α → α) : Prop extends Data M F where
  many : ∀ U ∈ M, 2 ≤ (marks M F U).card
  top : ∀ U ∈ M, Top M F U (tip U)

def Dual (M F : Family α) (U : Finset α) : Prop := (marks M F U).card = 2

def Spent (M F : Family α) (U : Finset α) (C : Family α) : Prop :=
  ∀ d ∈ marks M F U, U.erase d ∈ C

def Inside (M F : Family α) (tip : Finset α → α) (C : Family α) : Prop :=
  ∀ U ∈ M, ∀ T ∈ F, T ⊆ insert (tip U) U → Pays C T

def Separated (M F : Family α) (tip : Finset α → α) (C : Family α) : Prop :=
  ∀ U ∈ M, ∀ V ∈ M, Dual M F U → Dual M F V →
    ¬Spent M F U C → ¬Spent M F V C → tip U = tip V → U = V

theorem Data.tops (m : Data M F) (g : Rich M F) (n : ¬Saves M F 2) (u : U ∈ M) :
    ∃ tip, Tops M F tip := by
  obtain ⟨x,h⟩ := m.pos u
  let : Inhabited α := ⟨x⟩
  have t := m.many_rows g n
  choose! tip z using fun V (j : V ∈ M) => top_exists m.maximum m.uniform j (t V j)
  exact ⟨tip,m,t,z⟩

theorem Tops.support (m : Tops M F tip) (i : U ∈ M) (l : Private M F U P) :
    P ⊆ insert (tip U) U := by
  obtain ⟨d,y,o⟩ := m.toData.outside i l.mem l.out l.hit
  have h := m.many _ i
  obtain ⟨a,j,k⟩ : ∃ a ∈ marks M F U, a ≠ d := by
    by_contra! h
    have := (card_le_card (show marks M F U ⊆ {d} from fun _ i =>
      mem_singleton.mpr (h _ i))).trans (card_singleton _).le
    omega
  obtain ⟨Q,t,g⟩ := (m.top _ i).get j
  have s : y = tip U := by
    by_contra n
    exact apart o g k.symm n (l.meet m.maximum i t)
  rw [o.eq,s]
  exact insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans (subset_insert _ _))

theorem Tops.bending (m : Tops M F tip) (i : U ∈ M) (z : T ∈ F)
    (u : Owner T U a x) (l : Private M F U P) (f : ¬Touch P T) :
    ∃ d, Bent T P a x (tip U) d := by
  obtain ⟨y,d,h⟩ := alternative u l.hit f ((m.toData.size i).trans (m.uniform _ z).symm)
    ((m.uniform _ l.mem).trans (m.toData.size i).symm)
  have e : y = tip U := (mem_insert.mp (m.support i l h.second)).resolve_right
    (fun j => (u.mem.mp j).elim h.yx (fun k => h.hy k.2))
  exact ⟨d,e ▸ h⟩

end Sauer.Rigidity
