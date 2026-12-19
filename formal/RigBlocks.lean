import RigPurity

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
/-- Distinct five-point supports share no triple. -/
def Discrete (B : Family α) : Prop :=
  ∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 2

/-- A union of entire five-point blocks separated on triples. -/
def BlockFamily (F : Family α) (m : ℕ) : Prop :=
  ∃ B : Family α, Uniform 5 B ∧ B.card = m ∧ Discrete B ∧
    ∀ T, T ∈ F ↔ T.card = 4 ∧ ∃ S ∈ B, T ⊆ S

theorem Tops.all_marks (m : Tops M F tip) (i : U ∈ M) (l : FullRow M F U) :
    marks M F U = U :=
  eq_of_subset_of_card_le mark_sub ((m.toData.size i).trans (Eq.symm l)).le

theorem Tops.member (m : Tops M F tip) (i : U ∈ M) (l : FullRow M F U)
    (s : T.card = 4) (v : T ⊆ insert (tip U) U) : T = U ∨ Private M F U T := by
  obtain ⟨d,k,rfl⟩ := one_less (m.five i) s v
  rcases mem_insert.mp k with h|j
  · subst d
    exact .inl (erase_insert (m.top _ i).out)
  have o : Owner U ((insert (tip U) U).erase d) d (tip U) := by
    have := (m.top _ i).out
    exact ⟨j,this,by ext x; simp only [mem_insert,mem_erase];grind⟩
  have b : d ∈ marks M F U := by rwa [m.all_marks i l]
  exact .inr (o.eq.symm ▸ (m.top _ i).atMark _ b)

theorem Tops.member_mem (m : Tops M F tip) (i : U ∈ M) (l : FullRow M F U)
    (s : T.card = 4) (v : T ⊆ insert (tip U) U) : T ∈ F :=
  (m.member i l s v).elim (fun h => h.symm ▸ m.maximum.1 i) Private.mem

theorem to_linked (c : 2 < (insert (tip U) U ∩ insert (tip V) V).card) :
    Linked tip U V := by
  obtain ⟨S,h,t⟩ := le_card_iff_exists_subset_card.mp
    (show 3 ≤ (insert (tip U) U ∩ insert (tip V) V).card from c)
  exact ⟨S,t,h.trans inter_subset_left,h.trans inter_subset_right⟩

theorem Tops.injective (m : Tops M F tip) (c : Clear M tip) :
    Set.InjOn (fun V => insert (tip V) V) ↑M := by
  intro U i V j g
  apply c _ i _ j
  apply to_linked
  change insert (tip U) U = insert (tip V) V at g
  rw [g,inter_self,m.five j]
  decide

theorem Tops.blocks (m : Tops M F tip) (s : Sole M F) (e : Pure M F M tip) :
    BlockFamily F M.card := by
  let B := M.image fun U => insert (tip U) U
  refine ⟨B,?_,card_image_iff.mpr (m.injective e.2),?_,?_⟩
  · intro S i
    obtain ⟨U,j,rfl⟩ := mem_image.mp i
    exact m.five j
  · intro S i T j n
    obtain ⟨U,k,rfl⟩ := mem_image.mp i
    obtain ⟨V,l,rfl⟩ := mem_image.mp j
    by_contra! h
    exact n (congrArg (fun Z => insert (tip Z) Z) (e.2 _ k _ l (to_linked h)))
  intro T
  constructor
  · intro t
    obtain ⟨U,i,k⟩ := m.exhaust s t
    exact ⟨m.uniform _ t,_,mem_image_of_mem _ i,k⟩
  rintro ⟨a,S,j,k⟩
  obtain ⟨U,i,rfl⟩ := mem_image.mp j
  exact m.member_mem i (e.1 _ i) a k

end Sauer.Rigidity
