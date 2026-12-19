import RigSetup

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
variable {charge : Finset α → ℕ} {parts : Finset α → Family α}

theorem bundle_uniform (h : ∀ U ∈ M, Uniform 3 (parts U)) :
    Uniform 3 (M.biUnion parts) := by
  intro T i
  obtain ⟨U,u,t⟩ := mem_biUnion.mp i
  exact h _ u T t

theorem bundle_sub (parts : Finset α → Family α) (i : U ∈ M) :
    parts U ⊆ M.biUnion parts :=
  fun _ t => mem_biUnion.mpr ⟨_,i,t⟩

theorem bundle_cost (q : ∀ U ∈ M, (parts U).card + charge U ≤ 3) :
    (M.biUnion parts).card + (∑ U ∈ M, charge U) ≤ 3 * M.card := by
  have t := sum_le_sum q
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm M.card] at t
  exact (Nat.add_le_add_right card_biUnion_le _).trans t

theorem save_of_bundle (h : ∀ U ∈ M, Uniform 3 (parts U))
    (q : ∀ U ∈ M, (parts U).card + charge U ≤ 3) (z : Uniform 3 X)
    (v : X.card + l ≤ ∑ U ∈ M, charge U)
    (k : Covers F ((M.biUnion parts) ∪ X)) : Saves M F l := by
  refine ⟨_,fun T i => (mem_union.mp i).elim (bundle_uniform h T) (z T),k,?_⟩
  have s := bundle_cost q
  have t := card_union_le (M.biUnion parts) X
  omega

omit [DecidableEq α] in
theorem charge_one (i : U ∈ M) (charge : Finset α → ℕ)
    (k : l ≤ charge U) : l ≤ ∑ V ∈ M, charge V :=
  k.trans (single_le_sum (fun _ _ => Nat.zero_le _) i)

end Sauer.Rigidity
