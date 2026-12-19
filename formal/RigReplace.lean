import RigAvoid
import RigWeak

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
structure Choice (R G : Family α) (tip : Finset α → α) (T P V A : Finset α) :
    Prop where
  mem : A ∈ G
  support : A ⊆ insert (tip V) V
  owned : A = V ∨ Private R G V A
  left : ¬Touch A T
  right : ¬Touch A P

theorem Choice.only (q : Choice R G tip T P V A) (m : Data R G)
    (i : U ∈ R) (j : V ∈ R) (k : Touch U A) : U = V := by
  rcases q.owned with rfl|b
  · exact m.maximum.2.1 U i _ j k
  exact b.only U i k

theorem Residue.replace (a : Residue M F U R G) (m : Tops R G tip)
    (j : V ∈ R) (l : FullRow R G V)
    (t : T ∈ F) (p : P ∈ F) (b : Touch U T) (c : Touch U P) : ∃ A, Choice R G tip T P V A := by
  have out {S} (s : S ∈ F) (v : Touch U S) : ¬S ⊆ insert (tip V) V := by
    intro w
    have d : S ∈ G := m.member_mem j l (a.uniform _ s) w
    exact (a.keep.mp d).2 v
  obtain ⟨A,s,t,f,g⟩ := omit_both (m.five j) (out t b) (out p c)
  exact ⟨A,m.member_mem j l s t,t,m.member j l s t,f,g⟩

theorem Residue.choose (a : Residue M F U R G) (m : Tops R G tip)
    (z : Pure R G D tip) (t : T ∈ F) (p : P ∈ F)
    (b : Touch U T) (c : Touch U P)
    (e : ∀ V ∈ R, V ∉ D → ¬Touch V T ∧ ¬Touch V P) (V) (j : V ∈ R) :
    ∃ A, Choice R G tip T P V A ∧ (V ∉ D → A = V) := by
  by_cases k : V ∈ D
  · obtain ⟨A,r⟩ := a.replace m j (z.1 _ k) t p b c
    exact ⟨A,r,fun h => (h k).elim⟩
  obtain ⟨x,y⟩ := e V j k
  exact ⟨V,⟨m.maximum.1 j,subset_insert _ _,.inl rfl,x,y⟩,fun _ => rfl⟩

theorem Choice.separate (m : Data R G) (z : Pure R G D tip)
    (i : V ∈ R) (j : W ∈ R) (n : V ≠ W)
    (h : Choice R G tip T P V A) (g : Choice R G tip T P W B)
    (e : V ∉ D → A = V) (w : W ∉ D → B = W) : ¬Touch A B := by
  intro l
  by_cases x : V ∈ D
  · by_cases y : W ∈ D
    · exact z.2.untouched x y n (m.uniform _ h.mem) h.support g.support l
    exact n (h.only m j i ((w y) ▸ l.symm)).symm
  exact n (g.only m i j (e x ▸ l))

end Sauer.Rigidity
