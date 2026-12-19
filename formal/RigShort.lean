import RigTops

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
theorem Tops.low (m : Tops M F tip) (i : U ∈ M) (o : Owner U T d y) (n : y ≠ tip U)
    (g : ¬Two M F T U) : Dual M F U ∧ d ∈ marks M F U := by
  have no : ((marks M F U).erase d).card < 2 :=
    Nat.lt_of_not_ge fun k => g ((m.top _ i).available o n.symm k)
  have s := m.many _ i
  by_cases f : d ∈ marks M F U
  · rw [card_erase_of_mem f] at no
    exact ⟨show (marks M F U).card = 2 by omega,f⟩
  rw [erase_eq_of_notMem f] at no
  omega

theorem Tops.one_option (m : Tops M F tip) (i : U ∈ M)
    (o : Owner U T d y) (n : y ≠ tip U) : Single M F T U := by
  have s := m.many _ i
  obtain ⟨a,j,k⟩ : ∃ a ∈ marks M F U, a ≠ d := by
    by_contra! h
    have := (card_le_card (show marks M F U ⊆ {d} from fun _ i =>
      mem_singleton.mpr (h _ i))).trans (card_singleton _).le
    omega
  obtain ⟨P,t,g⟩ := (m.top _ i).get j
  exact ⟨P,t,apart g o k n.symm⟩

theorem Tops.blind (m : Tops M F tip) (i : U ∈ M)
    (o : Owner U T d y) (n : y ≠ tip U)
    (g : ¬Two M F T U) (t : T ∈ F) (r : T ∉ M)
    (j : V ∈ contacts M T) : tip U ∉ V := by
  have e := (m.low i o n g).2
  obtain ⟨P,p,h⟩ := (m.top _ i).get e
  have x : tip U ∉ T := fun a => (o.mem.mp a).elim n.symm (fun b => (m.top _ i).out b.2)
  have yb : Owner T P y (tip U) := by
    refine ⟨o.fresh,x,?_⟩
    rw [o.eq,h.eq,erase_insert (show y ∉ U.erase d from fun k => o.new (mem_erase.mp k).2)]
  obtain ⟨v,a⟩ := in_contact.mp j
  obtain ⟨b,w,u⟩ := m.toData.outside v t r a
  intro f
  have z : tip U = b := ((back u).mem.mp f).resolve_right (fun k => x k.2)
  subst b
  exact (m.top _ i).out (p.only V v ((back u).new_inj yb) ▸ f)

end Sauer.Rigidity
