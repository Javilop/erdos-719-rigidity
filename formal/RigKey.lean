import RigShort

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
/-- The membership of a row in a class of potentially interfering
single-option rows. All classes without a single option can be merged. -/
def Listed (M F : Family α) (tip : Finset α → α) (T : Finset α) (x : α) : Prop :=
  ∃ U ∈ contacts M T, ¬Two M F T U ∧ tip U = x

def code (M F : Family α) (tip : Finset α → α) (T U : Finset α) : Option α := by
  classical
  exact if Listed M F tip T (tip U) then some (tip U) else none

def classAt (M F : Family α) (tip : Finset α → α) (T : Finset α) (c : Option α) : Family α :=
  (contacts M T).filter fun U => code M F tip T U = c

theorem on_class {c : Option α} : U ∈ classAt M F tip T c ↔
    U ∈ contacts M T ∧ code M F tip T U = c := mem_filter

theorem listed_code (j : U ∈ contacts M T) (n : ¬Two M F T U) (tip : Finset α → α) :
    code M F tip T U = some (tip U) := by
  classical
  exact if_pos (show Listed M F tip T (tip U) from ⟨_,j,n,rfl⟩)

theorem Data.contacts_le (m : Data M F) (z : T ∈ F) (n : T ∉ M) :
    (contacts M T).card ≤ 4 := by
  let R := contacts M T
  have v (i : ↥R) := in_contact.mp i.2
  choose h x g using fun i : ↥R =>
    owner_coords ((m.size (v i).1).trans (m.uniform _ z).symm)
      (v i).2 (show i.1 ≠ T from fun e => n (e ▸ (v i).1))
  have inj : Function.Injective h := by
    intro i j e
    have d : Owner T j.1 (h i) (x j) := by rw [e];exact g j
    exact Subtype.ext (m.maximum.2.1 _ (v i).1 _ (v j).1 ((g i).hole_inj d))
  have sub : R.attach.image h ⊆ T := image_subset_iff.mpr (fun i _ => (g i).hole)
  simpa only [card_image_of_injective _ inj,card_attach,m.uniform _ z,R] using card_le_card sub

theorem Tops.external (m : Tops M F tip) (j : U ∈ contacts M T)
    (t : T ∈ F) (r : T ∉ M) (l : Inside M F tip C) (k : ¬Pays C T) :
    ∃ d y, Owner U T d y ∧ y ≠ tip U := by
  obtain ⟨i,x⟩ := in_contact.mp j
  obtain ⟨d,y,o⟩ := m.toData.outside i t r x
  refine ⟨d,y,o,?_⟩
  rintro rfl
  exact k (l _ i _ t (by
    rw [o.eq]
    exact insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans (subset_insert _ _))))

theorem Tops.blind_all (m : Tops M F tip) (t : T ∈ F) (r : T ∉ M)
    (l : Inside M F tip C) (k : ¬Pays C T) (i : Listed M F tip T x)
    (j : V ∈ contacts M T) : x ∉ V := by
  obtain ⟨U,u,p,rfl⟩ := i
  obtain ⟨_,_,o,e⟩ := m.external u t r l k
  exact m.blind (in_contact.mp u).1 o e p t r j

end Sauer.Rigidity
