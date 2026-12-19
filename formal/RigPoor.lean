import RigPeel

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
theorem peel_many (d : D ⊆ M) (i : U ∈ M \ D) :
    Many (M \ D) (Rigidity.peel F D) U ↔ Many M F U := by
  simp only [Many,peel_private d i]

theorem peel_poor (d : D ⊆ M) (F : Family α) :
    poor (M \ D) (Rigidity.peel F D) = poor M F \ D := by
  ext U
  rw [mem_poor]
  conv_rhs => rw [mem_sdiff,mem_poor]
  constructor
  · intro j
    obtain ⟨i,n⟩ := mem_sdiff.mp j.1
    exact ⟨⟨i,fun h => j.2 ((peel_many d j.1).mpr h)⟩,n⟩
  rintro ⟨⟨i,h⟩,n⟩
  have v := mem_sdiff.mpr ⟨i,n⟩
  exact ⟨v,fun a => h ((peel_many d v).mp a)⟩

theorem poor_sub : poor M F ⊆ M :=
  fun _ i => (mem_poor.mp i).1

theorem rich_of_empty (e : poor M F = ∅) : Rich M F := by
  intro U i
  by_contra v
  have z := mem_poor.mpr ⟨i,v⟩
  exact notMem_empty _ (e ▸ z)

theorem rich_remainder (h : poor M F = {U}) :
    Rich (M \ {U}) (Rigidity.peel F {U}) := by
  have v : ({U} : Family α) ⊆ M := h ▸ (poor_sub : poor M F ⊆ M)
  apply rich_of_empty
  rw [peel_poor v,h,sdiff_self]
  rfl

theorem Data.pay_deleted (m : Data M F) (e : D ⊆ M) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 4 * D.card ∧
      ∀ T ∈ F, T ∉ Rigidity.peel F D → Pays C T := by
  let parts := fun U : Finset α => kept U ∅
  have b (U) (i : U ∈ D) := full m.maximum m.uniform (e i)
  refine ⟨D.biUnion parts,?_,?_,?_⟩
  · intro S i
    obtain ⟨U,j,k⟩ := mem_biUnion.mp i
    exact (b _ j).1 _ k
  · have s := sum_le_sum (fun U i => (b U i).2.2)
    rw [sum_const,smul_eq_mul,mul_comm D.card] at s
    exact card_biUnion_le.trans s
  intro T t v
  obtain ⟨U,i,g⟩ := peel_of_neighbour t v
  have sub : parts U ⊆ D.biUnion parts := fun _ h => mem_biUnion.mpr ⟨_,i,h⟩
  by_cases a : T ∈ M
  · have f := m.maximum.2.1 U (e i) T a g
    exact f ▸ (b _ i).2.1.1.mono sub
  obtain ⟨d,y,o⟩ := m.outside (e i) t a g
  exact (through o (show d ∈ U \ ∅ from mem_sdiff.mpr ⟨o.hole,notMem_empty _⟩)).mono sub

end Sauer.Rigidity
