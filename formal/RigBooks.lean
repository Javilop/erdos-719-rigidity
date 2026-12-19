import RigLedger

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
theorem three_tips (p : Leaf M F U d e) (q : Leaf M F U d f) (n : e ≠ f) :
    ({d,e,f} : Finset α).card = 3 :=
  card_eq_three.mpr ⟨d,e,f,fun x => p.add (x ▸ p.old),fun x => q.add (x ▸ q.old),n,rfl⟩

theorem square_tips (p : Leaf M F U d e) (v : Square U V b x e f)
    (j : b ∈ U.erase d) (k : x ∈ U.erase d) : ({d,e,f} : Finset α) ⊆ V := by
  rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
  exact ⟨(v _).mpr (.inr (.inr ⟨p.old,(mem_erase.mp j).1.symm,(mem_erase.mp k).1.symm⟩)),
    (v _).mpr (.inl rfl),(v _).mpr (.inr (.inl rfl))⟩

/-- At four points three possible offenders would all contain the
same triple. Packedness forces them to be the same row. -/
theorem Data.affordable (m : Data M F) (i : U ∈ M) (h : Many M F U) :
    Affordable M F U 3 := by
  by_contra fail
  have n : (marks M F U).card ≤ 1 :=
    Nat.le_of_not_gt fun k => fail (multi m.maximum m.uniform i (by decide) k)
  obtain ⟨d,e,f,p,q,l⟩ := leaves m.maximum m.uniform i n h
  have sz := m.short i p.old
  obtain ⟨b,j⟩ := card_pos.mp (show 0 < (U.erase d).card by omega)
  obtain ⟨V,v,x,k,_,s,_⟩ := danger m.maximum m.uniform i (by decide) fail p q l j
  obtain ⟨a,r,ab,ax⟩ : ∃ a ∈ U.erase d, a ≠ b ∧ a ≠ x := by
    by_contra! no
    have sub : U.erase d ⊆ {b,x} := by
      intro c t
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (no c t)
    have := (card_le_card sub).trans card_le_two
    omega
  obtain ⟨W,w,y,t,_,g,o⟩ := danger m.maximum m.uniform i (by decide) fail p q l r
  have eq := m.share v w (three_tips p q l) (square_tips p s j k) (square_tips p g r t)
  exact o.add (eq ▸ (s _).mpr (.inr (.inr ⟨(mem_erase.mp r).2,ab,ax⟩)))

theorem book_single (m : Data M F) (i : U ∈ M)
    (p : Leaf M F U d e) (q : Leaf M F U d f) (ef : e ≠ f) :
    Lenient M F U {U.erase d} (fun _ => True) := by
  refine ⟨⟨_,mem_singleton_self _,erase_subset _ _⟩,?_⟩
  intro T t n h v
  obtain ⟨b,z,o⟩ := m.outside i t n h
  have db : d ≠ b := by
    rintro rfl
    exact v ⟨_,mem_singleton_self _,by rw [o.eq];exact subset_insert _ _⟩
  right
  refine ⟨?_,True.intro⟩
  by_cases a : e = z
  · exact ⟨_,q.pr,apart q.own o db (fun t => ef (a.trans t.symm))⟩
  exact ⟨_,p.pr,apart p.own o db a⟩

end Sauer.Rigidity
