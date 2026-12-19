import RigKey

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
theorem Tops.class_clash (m : Tops M F tip)
    (t : T ∈ F) (r : T ∉ M) (l : Inside M F tip C) (k : ¬Pays C T)
    (i : U ∈ contacts M T) (j : V ∈ contacts M T) (n : U ≠ V)
    (p : Private M F U P) (x : ¬Touch P T) (q : Private M F V Q) (y : ¬Touch Q T)
    (z : Touch P Q) : code M F tip T U = code M F tip T V := by
  obtain ⟨u,h⟩ := in_contact.mp i
  obtain ⟨v,f⟩ := in_contact.mp j
  obtain ⟨a,b,c⟩ := m.toData.outside u t r h
  obtain ⟨d,e,g⟩ := m.toData.outside v t r f
  obtain ⟨w,o⟩ := m.bending u t (back c) p x
  obtain ⟨w',o'⟩ := m.bending v t (back g) q y
  have be : b ≠ e := by
    rintro rfl
    exact n (m.maximum.2.1 _ u _ v ((back c).hole_inj (back g)))
  have ad : a ≠ d := by
    rintro rfl
    exact n (m.maximum.2.1 _ u _ v ((back c).new_inj (back g)))
  rcases o.clash o' (back c) (back g) be ad
    (fun z => n (p.only _ v z).symm) (fun z => n (q.only _ u z)) z with
    ⟨s,_⟩|⟨s,s',_⟩
  · unfold code
    rw [s]
  have no : ¬Listed M F tip T (tip U) := fun h =>
    m.blind_all t r l k h j (s.symm ▸ g.hole)
  have no' : ¬Listed M F tip T (tip V) := fun h =>
    m.blind_all t r l k h i (s'.symm ▸ c.hole)
  simp only [code,if_neg no,if_neg no']

theorem Tops.requires (m : Tops M F tip) (t : T ∈ F) (r : T ∉ M)
    (l : Inside M F tip C) (k : ¬Pays C T)
    (i : U ∈ contacts M T) (n : ¬Two M F T U) :
    Dual M F U ∧ ¬Spent M F U C := by
  obtain ⟨d,y,o,e⟩ := m.external i t r l k
  obtain ⟨z,x⟩ := m.low (in_contact.mp i).1 o e n
  exact ⟨z,fun h => k ⟨_,h _ x,by rw [o.eq];exact subset_insert _ _⟩⟩

end Sauer.Rigidity
