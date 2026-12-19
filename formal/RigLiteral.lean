import RigBoundary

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
/-- Presentation of the theorem using the literal condition of
sharing a triple, independent of the internal packing library. -/
def Shares (U W : Finset α) : Prop :=
  ∃ S : Finset α, S.card = 3 ∧ S ⊆ U ∧ S ⊆ W

def FacePacking (M : Family α) : Prop :=
  ∀ U ∈ M, ∀ W ∈ M, U ≠ W → ¬Shares U W

def Largest (F M : Family α) : Prop :=
  M ⊆ F ∧ FacePacking M ∧ ∀ N ⊆ F, FacePacking N → N.card ≤ M.card

def replacements (F M : Family α) (U : Finset α) : Family α := by
  classical
  exact F.filter fun T => T ∉ M ∧ Shares U T ∧ ∀ W ∈ M, Shares W T → W = U

def weakRows (F M : Family α) := M.filter fun U => (replacements F M U).card ≤ 1

def Optimal (F : Family α) (n : ℕ) : Prop :=
  CoverCost F n ∧ ∀ C : Family α, Uniform 3 C → Covers F C → n ≤ C.card

theorem shares_iff (u : U.card = 4) (v : W.card = 4) : Shares U W ↔ Touch U W := by
  constructor
  · rintro ⟨S,h,k,l⟩
    exact touching_face (u.trans v.symm) (by rw [u,h]) k l
  exact fun t => t.common u

theorem face_packing_iff (s : Uniform 4 F) (e : M ⊆ F) : FacePacking M ↔ Packed M := by
  constructor
  · intro j U i W t f
    by_contra n
    exact j U i W t n ((shares_iff (s U (e i)) (s W (e t))).mpr f)
  intro j U i W t n v
  exact n (j U i W t ((shares_iff (s U (e i)) (s W (e t))).mp v))

theorem largest_iff (s : Uniform 4 F) : Largest F M ↔ MaximalSize F M := by
  constructor
  · rintro ⟨e,h,g⟩
    exact ⟨e,(face_packing_iff s e).mp h,fun _ n t => g _ n ((face_packing_iff s n).mpr t)⟩
  rintro ⟨e,h,g⟩
  exact ⟨e,(face_packing_iff s e).mpr h,fun _ n t => g _ n ((face_packing_iff s n).mp t)⟩

theorem Data.replacements (m : Data M F) (i : U ∈ M) :
    T ∈ replacements F M U ↔ Private M F U T := by
  classical
  rw [Rigidity.replacements,mem_filter]
  constructor
  · rintro ⟨t,n,k,l⟩
    exact ⟨t,n,(shares_iff (m.size i) (m.uniform _ t)).mp k,
      fun W w z => l W w ((shares_iff (m.size w) (m.uniform _ t)).mpr z)⟩
  intro t
  exact ⟨t.mem,t.out,(shares_iff (m.size i) (m.uniform _ t.mem)).mpr t.hit,
    fun W w z => t.only W w ((shares_iff (m.size w) (m.uniform _ t.mem)).mp z)⟩

theorem Data.literal (m : Data M F) : weakRows F M = poor M F := by
  ext U
  rw [weakRows,mem_filter,mem_poor]
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    rintro ⟨P,Q,p,q,g⟩
    exact g (card_le_one.mp h _ ((m.replacements i).mpr p) _ ((m.replacements i).mpr q))
  rintro ⟨i,h⟩
  exact ⟨i,card_le_one.mpr (fun P p Q q => Classical.byContradiction fun n =>
    h ⟨P,Q,(m.replacements i).mp p,(m.replacements i).mp q,n⟩)⟩

end Sauer.Rigidity
