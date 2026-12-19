import RigSender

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
def fee (D : Family α) (U : Finset α) : ℕ := if U ∈ D then 1 else 0

theorem fee_total (d : D ⊆ M) : (∑ U ∈ M, fee D U) = D.card := by
  unfold fee
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr d]

theorem Tops.purchase (m : Tops M F tip) (s : Transfer M F tip D) (i : U ∈ M) :
    ∃ C, LocalPurchase M F tip U (requests M F tip D U) C ∧ C.card + fee D U ≤ 3 ∧
      (U ∉ D → TotalOn (insert (tip U) U) C) := by
  have p := m.receive s i
  by_cases k : U ∈ D
  · obtain ⟨C,c,h⟩ := m.sender i (s.dual _ k) p (s.here _ k)
    exact ⟨C,c,by rw [fee,if_pos k];omega,fun n => (n k).elim⟩
  obtain ⟨C,c,h,t⟩ := m.receiver i p
  exact ⟨C,c,by simpa [fee,k] using h,fun _ => t⟩

variable {parts : Finset α → Family α}

theorem Tops.delivery (m : Tops M F tip) (i : U ∈ M) (d : U ∈ D)
    (h : ∀ V ∈ M, LocalPurchase M F tip V (requests M F tip D V) (parts V))
    (k : Extra M F tip U T) : Pays (M.biUnion parts) T := by
  obtain ⟨V,j,z⟩ := m.open_arrow i k
  have p : proposal M F tip U ∈ requests M F tip D V :=
    requested.mpr ⟨U,d,z,rfl⟩
  exact ⟨_,bundle_sub parts j ((h _ j).meets p),proposed k⟩

theorem Transfer.separation (s : Transfer M F tip D)
    (h : ∀ V ∈ M, LocalPurchase M F tip V (requests M F tip D V) (parts V)) :
    Separated M F tip (M.biUnion parts) := by
  have ok {U} (i : U ∈ M) (d : Dual M F U) (t : ¬Spent M F U (M.biUnion parts)) :
      (requests M F tip D U).Nonempty :=
    nonempty_iff_ne_empty.mpr fun b => t (fun _ k =>
      bundle_sub parts i ((h _ i).keeps b d _ k))
  exact fun _ i _ j d e g f => s.apart _ i _ j d e (ok i d g) (ok j e f)

end Sauer.Rigidity
