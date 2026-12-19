import RigTransfer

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
theorem Tops.cascade (m : Tops M F tip) (i : U ∈ M) (j : V ∈ M)
    (d : Dual M F U) (e : Dual M F V) (a : Arrow M F tip U V) :
    Transfer M F tip {U,V} := by
  have targets {W} (w : W ∈ M) (t : (requests M F tip {U,V} W).Nonempty) :
      W = V ∨ Arrow M F tip V W := by
    obtain ⟨S,h⟩ := t
    obtain ⟨P,l,f,_⟩ := requested.mp h
    rcases mem_insert.mp l with rfl|b
    · exact .inl (m.single_arrow i d w j f a)
    exact .inr ((mem_singleton.mp b) ▸ f)
  refine m.two_transfer (pair_senders i j d e) card_le_two ?_
  intro W w H h _ _ r s eq
  rcases targets w r with k|k <;> rcases targets h s with l|l
  · exact k.trans l.symm
  · subst W
    exact (m.different h l eq).elim
  · subst H
    exact (m.different w k eq.symm).elim
  exact m.single_arrow j e w h k l

/-- Corollary 4. In the presence of a request between dual rows use
its endpoints, otherwise any two dual rows work. -/
theorem Tops.two (m : Tops M F tip) (i : U ∈ M) (j : V ∈ M)
    (d : Dual M F U) (e : Dual M F V) (n : U ≠ V) : Saves M F 2 := by
  by_cases v : ∃ A ∈ M, ∃ B ∈ M, Dual M F A ∧ Dual M F B ∧ Arrow M F tip A B
  · obtain ⟨A,b,B,c,x,y,z⟩ := v
    have r : A ≠ B := fun h => m.no_loop c (h ▸ z)
    simpa only [card_pair r] using m.save_transfers (m.cascade b c x y z)
  have ss := pair_senders i j d e
  have tr : Transfer M F tip {U,V} := by
    refine m.two_transfer ss card_le_two ?_
    intro A a B _ b _ r _ _
    obtain ⟨S,h⟩ := r
    obtain ⟨W,l,k,_⟩ := requested.mp h
    exact (v ⟨_,ss.rows l,A,a,ss.dual _ l,b,k⟩).elim
  simpa only [card_pair n] using m.save_transfers tr

def Sole (M F : Family α) : Prop :=
  ∀ U ∈ M, ∀ V ∈ M, Dual M F U → Dual M F V → U = V

theorem Tops.sole (m : Tops M F tip) (k : ¬Saves M F 2) : Sole M F :=
  fun _ i _ j d e => Classical.byContradiction fun n => k (m.two i j d e n)

end Sauer.Rigidity
