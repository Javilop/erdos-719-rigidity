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
variable {pool : Finset α → Prop}

def SameDeletion (pool : Finset α → Prop) (U : Finset α) (a : α) : Prop :=
  ∀ T d w, pool T → Owner U T d w → d = a

def SameTip (pool : Finset α → Prop) (U : Finset α) (x : α) : Prop :=
  ∀ T d w, pool T → Owner U T d w → w = x

theorem same_tip (h : ∀ T, pool T → ∀ S, pool S → Touch T S)
    (t : pool T) (s : pool S) (o : Owner U T a x) (q : Owner U S b y)
    (n : a ≠ b) : SameTip pool U x := by
  have e : y = x := Classical.byContradiction fun k => apart q o n.symm k (h _ s _ t)
  subst y
  intro P d w p l
  by_contra f
  by_cases k : d = a
  · subst d
    exact apart l q n f (h _ p _ s)
  exact apart l o k f (h _ p _ t)

theorem direction (u : U.Nonempty) (h : ∀ T, pool T → ∀ S, pool S → Touch T S) :
    (∃ d ∈ U, SameDeletion pool U d) ∨ ∃ w ∉ U, SameTip pool U w := by
  by_cases b : ∃ T a x, pool T ∧ Owner U T a x
  · obtain ⟨T,a,x,t,o⟩ := b
    by_cases v : SameDeletion pool U a
    · exact .inl ⟨a,o.hole,v⟩
    unfold SameDeletion at v
    push Not at v
    obtain ⟨S,b,y,s,l,n⟩ := v
    exact .inr ⟨x,o.new,same_tip h t s o l n.symm⟩
  obtain ⟨a,i⟩ := u
  exact .inl ⟨a,i,fun T d w t o => (b ⟨T,d,w,t,o⟩).elim⟩

theorem deletion_face (k : SameDeletion pool U a) (t : pool T) (o : Owner U T d w) :
    U.erase a ⊆ T := by
  rw [← k T d w t o,o.eq]
  exact subset_insert _ _

theorem tip_face (k : SameTip pool U x) (t : pool T) (o : Owner U T d w)
    (j : d ∈ A) : insert x (U \ A) ⊆ T :=
  insert_subset ((k T d w t o) ▸ o.fresh) (fun _ z =>
    o.mem.mpr (.inr ⟨fun g => (mem_sdiff.mp z).2 (g.symm ▸ j),(mem_sdiff.mp z).1⟩))

end Sauer.Rigidity
