import Packing
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

/- Domains may have more than two options, and each option may supply
   several rows. This formulation also works above rank four. -/
def Apart (X Y : Family α) := ∀ U ∈ X, ∀ V ∈ Y, ¬ Touch U V

lemma Apart.symm (h : Apart X Y) : Apart Y X :=
  fun _ hv _ hu hit => h _ hu _ hv hit.symm

lemma Apart.disjoint (h : Apart X Y) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun _ u v => h _ u _ v (self_touch _)

lemma Apart.packed (h : Apart X Y) (a : Packed X) (b : Packed Y) : Packed (X ∪ Y) := by
  intro U hu V hv hit
  rcases mem_union.mp hu with u | u <;> rcases mem_union.mp hv with v | v
  · exact a _ u _ v hit
  · exact (h _ u _ v hit).elim
  · exact (h.symm _ u _ v hit).elim
  · exact b _ u _ v hit

lemma many_rows (D : ι → Family α) (a : ∀ i ∈ s, D i ⊆ F)
    (b : ∀ i ∈ s, Packed (D i))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (D i) (D j)) :
    s.biUnion D ⊆ F ∧ Packed (s.biUnion D) ∧
      (s.biUnion D).card = ∑ i ∈ s, (D i).card := by
  refine ⟨?_, ?_, card_biUnion ?_⟩
  · intro U u
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp u
    exact a _ hi h
  · intro U u V v touch
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp u
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp v
    by_cases h : i = j
    · subst j
      exact b _ hi _ hu _ hv touch
    · exact (cross _ hi _ hj h _ hu _ hv touch).elim
  · intro i hi j hj h
    exact (cross i hi j hj h).disjoint

/-- Each region i supplies an independent choice from its family of
    packings A i. A maximum packing can be obtained by making any choices. -/
structure Regions (F M : Family α) (s : Finset ι)
    (A : ι → Finset (Family α)) (n : ι → ℕ) : Prop where
  optimum : MaximalSize F M
  size : M.card = ∑ i ∈ s, n i
  exists_option : ∀ i ∈ s, (A i).Nonempty
  valid : ∀ i ∈ s, ∀ E ∈ A i, E ⊆ F ∧ Packed E ∧ E.card = n i
  separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∀ E ∈ A i, ∀ B ∈ A j, Apart E B

variable {A : ι → Finset (Family α)} {n : ι → ℕ}

/-- An arbitrary new packing X costs at least its size in omitted old
    rows. Each region can choose its best surviving subset separately. -/
theorem Regions.cost (h : Regions F M s A n) (x : X ⊆ F) (xp : Packed X)
    (c : ι → ℕ) (survive : ∀ i ∈ s, ∃ E ∈ A i, ∃ D ⊆ E,
        Apart D X ∧ n i ≤ D.card + c i) :
    X.card ≤ ∑ i ∈ s, c i := by
  classical
  have pick : ∀ i, ∃ D : Family α, i ∈ s →
      (∃ E ∈ A i, D ⊆ E) ∧ Apart D X ∧ n i ≤ D.card + c i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨E,he,D,d,sep,le⟩ := survive i hi
      exact ⟨D, fun _ => ⟨⟨E,he,d⟩,sep,le⟩⟩
    · exact ⟨∅, fun hh => (hi hh).elim⟩
  choose D d using pick
  have ok : ∀ i ∈ s, D i ⊆ F ∧ Packed (D i) := by
    intro i hi
    obtain ⟨E,he,sub⟩ := (d i hi).1
    obtain ⟨mem,p,_⟩ := h.valid i hi E he
    exact ⟨sub.trans mem,fun _ hu _ hv => p _ (sub hu) _ (sub hv)⟩
  have dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (D i) (D j) := by
    intro i hi j hj ne
    obtain ⟨E,he,sub⟩ := (d i hi).1
    obtain ⟨B,hb,inc⟩ := (d j hj).1
    exact fun _ u _ v => h.separate i hi j hj ne E he B hb _ (sub u) _ (inc v)
  obtain ⟨sub,p,sz⟩ := many_rows D (fun i hi => (ok i hi).1)
    (fun i hi => (ok i hi).2) dis
  have sep : Apart (s.biUnion D) X := by
    intro U u
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp u
    exact (d i hi).2.1 U hu
  have upper := h.optimum.2.2 _ (union_subset sub x) (sep.packed p xp)
  rw [card_union_of_disjoint sep.disjoint,sz,h.size] at upper
  have lower : (∑ i ∈ s, n i) ≤ ∑ i ∈ s, ((D i).card + c i) :=
    sum_le_sum fun i hi => (d i hi).2.2
  rw [sum_add_distrib] at lower
  omega

def Blocks (T : Finset α) (B : Finset (Family α)) :=
  ∀ E ∈ B, ∃ U ∈ E, Touch T U

theorem Regions.hit (h : Regions F M s A n) (t : T ∈ F) :
    ∃ i ∈ s, Blocks T (A i) := by
  by_contra! hno
  have x : ({T} : Family α) ⊆ F := singleton_subset_iff.mpr t
  have xp : Packed ({T} : Family α) := by simp [Packed]
  have z := h.cost x xp (fun _ => 0) (by
    intro i hi
    have d := hno i hi
    unfold Blocks at d
    push Not at d
    obtain ⟨E,he,havoid⟩ := d
    refine ⟨E,he,E,Subset.rfl,?_,by rw [(h.valid i hi E he).2.2]; simp⟩
    intro U u V v hv
    have : V = T := mem_singleton.mp v
    subst V
    exact havoid U u hv.symm)
  simp at z

/-- Combine covers of the families hitting every option at a given region. -/
theorem Regions.pay (h : Regions F M s A n) (k : ℕ)
    (pay : ∀ i ∈ s, ∃ L : Family α, Uniform k L ∧ L.card ≤ k * n i ∧
      ∀ T ∈ F, Blocks T (A i) → ∃ U ∈ L, U ⊆ T) :
    ∃ L : Family α, Uniform k L ∧ L.card ≤ k * M.card ∧ Covers F L := by
  classical
  have pick : ∀ i, ∃ L : Family α, i ∈ s → Uniform k L ∧ L.card ≤ k * n i ∧
      ∀ T ∈ F, Blocks T (A i) → ∃ U ∈ L, U ⊆ T := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨L,hl⟩ := pay i hi
      exact ⟨L,fun _ => hl⟩
    · exact ⟨∅,fun hh => (hi hh).elim⟩
  choose L d using pick
  refine ⟨s.biUnion L,?_,?_,?_⟩
  · intro U u
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp u
    exact (d i hi).1 U hu
  · rw [h.size, mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun i hi => (d i hi).2.1)
  · intro T t
    obtain ⟨i,hi,b⟩ := h.hit t
    obtain ⟨U,u,p⟩ := (d i hi).2.2 T t b
    exact ⟨U,mem_biUnion.mpr ⟨i,hi,u⟩,p⟩

end Sauer.Products
