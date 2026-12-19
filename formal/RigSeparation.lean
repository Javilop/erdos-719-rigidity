import RigClash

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
theorem Tops.same_class (m : Tops M F tip)
    (t : T ∈ F) (r : T ∉ M) (l : Inside M F tip C) (k : ¬Pays C T)
    (s : Separated M F tip C) {c : Option α}
    (i : U ∈ classAt M F tip T c) (j : V ∈ classAt M F tip T c)
    (u : ¬Two M F T U) (v : ¬Two M F T V) : U = V := by
  obtain ⟨a,x⟩ := on_class.mp i
  obtain ⟨b,y⟩ := on_class.mp j
  obtain ⟨d,f⟩ := m.requires t r l k a u
  obtain ⟨e,g⟩ := m.requires t r l k b v
  apply s _ (in_contact.mp a).1 _ (in_contact.mp b).1 d e f g
  rw [listed_code a u] at x
  rw [listed_code b v] at y
  exact Option.some.inj (x.trans y.symm)

theorem Tops.paid (m : Tops M F tip)
    (l : Inside M F tip C) (s : Separated M F tip C) : Covers F C := by
  intro T t
  by_cases r : T ∈ M
  · exact l _ r _ t (subset_insert _ _)
  by_contra k
  let G := classAt M F tip T
  have asc (c) : G c ⊆ contacts M T := fun _ h => (on_class.mp h).1
  have choices (c : Option α) : ∃ f : ↥(G c) → Finset α,
      (∀ i, Private M F i.1 (f i) ∧ ¬Touch (f i) T) ∧
      ∀ i j, i ≠ j → ¬ Touch (f i) (f j) := by
    refine simultaneous4 m.maximum m.uniform t r (asc c)
      ((card_le_card (asc c)).trans (m.toData.contacts_le t r)) ?_
      (fun _ i _ j => m.same_class t r l k s i j)
    intro U i
    obtain ⟨_,_,o,e⟩ := m.external (asc c i) t r l k
    exact m.one_option (in_contact.mp (asc c i)).1 o e
  choose f h z using choices
  let R := contacts M T
  let w (i : ↥R) := code M F tip T i.1
  let j (i : ↥R) : ↥(G (w i)) := ⟨i.1,on_class.mpr ⟨i.property,rfl⟩⟩
  let v (i : ↥R) := f (w i) (j i)
  have old (i : ↥R) : Private M F i.1 (v i) ∧ ¬Touch (v i) T := h _ (j i)
  apply replace_contacts m.maximum t v (fun i => (old i).1) (fun i => (old i).2)
  intro x y n e
  have d : x.1 ≠ y.1 := fun k => n (Subtype.ext k)
  have eq : w x = w y :=
    m.class_clash t r l k x.property y.property d
      (old x).1 (old x).2 (old y).1 (old y).2 e
  have y0 : y.1 ∈ G (w x) := eq.symm ▸ (j y).property
  have move (i : ↥R) (c : Option α) (a : w i = c) (u : i.1 ∈ G c) :
      v i = f c ⟨i.1,u⟩ := by
    subst c
    rfl
  rw [move y _ eq.symm y0] at e
  exact z (w x) (j x) ⟨y.1,y0⟩ (fun u => d (congrArg (fun r : ↥(G (w x)) => r.1) u)) e

theorem Tops.small (m : Tops M F tip)
    (l : Inside M F tip C) (s : ∀ U ∈ M, ∀ V ∈ M, Dual M F U → Dual M F V → U = V) :
    Covers F C :=
  m.paid l (fun _ i _ j a b _ _ _ => s _ i _ j a b)

end Sauer.Rigidity
