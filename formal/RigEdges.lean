import RigJoint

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
theorem Tops.face (m : Tops M F tip) (s : Sole M F) (z : S.card = 3)
    (n : 1 + l ≤ (vendors M tip S).card) : Saves M F l := by
  refine m.joint s (empty_subset _) (X := {S}) ?_ (by rw [card_singleton];decide)
    (fun _ i => (notMem_empty _ i).elim) ?_
  · intro A i
    rw [mem_singleton.mp i,z]
  rw [card_singleton,sum_singleton,card_empty,add_zero]
  exact n

theorem Tops.edge (m : Tops M F tip) (s : Sole M F) (i : U ∈ M) (j : V ∈ M)
    (n : U ≠ V) (q : Linked tip U V) : Saves M F 1 := by
  obtain ⟨S,h⟩ := q
  exact m.face s h.1 (h.pair i j n)

theorem Tops.pair_faces (m : Tops M F tip) (s : Sole M F)
    (z : S.card = 3) (t : T.card = 3)
    (n : 2 ≤ (vendors M tip S).card) (q : 2 ≤ (vendors M tip T).card)
    (w : S ≠ T) : Saves M F 2 := by
  refine m.joint s (empty_subset _) (X := {S,T}) ?_ card_le_two
    (fun _ i => (notMem_empty _ i).elim) ?_
  · intro A i
    rcases mem_insert.mp i with rfl|e
    · exact z
    rwa [mem_singleton.mp e]
  rw [card_pair w,sum_insert (by simpa only [mem_singleton] using w),sum_singleton]
  omega

/-- Two shared triples carried by different edges each save one. If
they coincide, the same purchase serves at least three rows. -/
theorem Tops.edges (m : Tops M F tip) (s : Sole M F)
    (i : U ∈ M) (j : V ∈ M) (k : A ∈ M) (l : B ∈ M)
    (h : Linked tip U V) (g : Linked tip A B)
    (n : U ≠ V) (f : A ≠ B) (e : U ≠ A) (d : U ≠ B) : Saves M F 2 := by
  obtain ⟨S,p⟩ := h
  obtain ⟨T,q⟩ := g
  by_cases r : S = T
  · subst T
    have t : ({U,A,B} : Family α) ⊆ vendors M tip S :=
      insert_subset (mem_vendors.mpr ⟨i,p.2.1⟩) (q.earns k l)
    exact m.face s p.1 ((card_eq_three.mpr ⟨_,_,_,e,d,f,rfl⟩).ge.trans (card_le_card t))
  exact m.pair_faces s p.1 q.1 (p.pair i j n) (q.pair k l f) r

end Sauer.Rigidity
