module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.BeckFiala
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2609_19714.Components
public import Papers.arxiv_2609_19714.Defs
public import Papers.arxiv_2609_19714.WalkDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block Gluing, Acceptance-Test Retries, and Bootstrapping Algebra (`thm:main`)

Combinators, component-gluing bounds, and `iterLog` algebra for `thm:main` (Section 2 of
Dylan J. Altschuler, *"Improved Algorithms for Beck--Fiala with Bounded Sets"*,
`arXiv:2609.19714v1`): `BlockGluing` (`glueBlockSignings`, `piFinPMF`, `piListPMF`), `RetryPMF`
(`acceptedPMF`, `outerMeasure_compl_le_quarter`, `sum_inv_four_pow_le`), and `BootstrappingAlgebra`
(`bootstrapNext`, `bootstrapRecSize`, `fixed_depth_error_le`, `uniform_depth_error_le`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Component Decomposition, Block Gluing, and Finite Product PMFs -/

section BlockGluing

open scoped Matrix

/-- Glue component sign vectors `χC C` on the connected components `C` of `(columnGraph A)[B]`
into a vector on `Fin n`, keeping `x j` on coordinates `j ∉ B`. -/
noncomputable def glueBlockSignings {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card)) :
    Fin n → ℝ := fun j ↦
  if hj : j ∈ B then
    let C := ((columnGraph A).induce (B : Set (Fin n))).connectedComponentMk ⟨j, hj⟩
    let S := inducedComponent (columnGraph A) B C
    (χC C : Fin S.card → ℝ)
      ((S.orderIsoOfFin rfl).symm ⟨j, (mem_inducedComponent (columnGraph A) B C j).mpr ⟨hj, rfl⟩⟩)
  else x j

/-- Definitional formula for `glueBlockSignings`. -/
theorem glueBlockSignings_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card)) :
    glueBlockSignings A B x χC = fun j ↦ if hj : j ∈ B then
      let C := ((columnGraph A).induce (B : Set (Fin n))).connectedComponentMk ⟨j, hj⟩
      let S := inducedComponent (columnGraph A) B C
      (χC C : Fin S.card → ℝ) ((S.orderIsoOfFin rfl).symm
        ⟨j, (mem_inducedComponent (columnGraph A) B C j).mpr ⟨hj, rfl⟩⟩) else x j := by rfl

/-- Evaluation of `glueBlockSignings` at a coordinate `j ∈ B`. -/
theorem glueBlockSignings_apply_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    {j : Fin n} (hj : j ∈ B) :
    glueBlockSignings A B x χC j =
      (χC (((columnGraph A).induce (B : Set (Fin n))).connectedComponentMk ⟨j, hj⟩) :
        Fin (inducedComponent (columnGraph A) B
          (((columnGraph A).induce (B : Set (Fin n))).connectedComponentMk ⟨j, hj⟩)).card → ℝ)
        (((inducedComponent (columnGraph A) B (((columnGraph A).induce
          (B : Set (Fin n))).connectedComponentMk ⟨j, hj⟩)).orderIsoOfFin rfl).symm
          ⟨j, (mem_inducedComponent (columnGraph A) B _ j).mpr ⟨hj, rfl⟩⟩) := by
  rw [glueBlockSignings_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `glueBlockSignings` at a coordinate `j ∉ B`. -/
@[simp] theorem glueBlockSignings_apply_not_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    {j : Fin n} (hj : j ∉ B) : glueBlockSignings A B x χC j = x j := by
  rw [glueBlockSignings_def]; dsimp only; split_ifs; rfl

/-- If `x` takes values in `{-1, 1}` outside `B`, then `glueBlockSignings A B x χC` is a
hypercube sign vector on `Fin n`. -/
theorem glueBlockSignings_isSignVector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) {x : Fin n → ℝ} (hx : ∀ j ∉ B, x j = 1 ∨ x j = -1)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card)) :
    Discrepancy.IsSignVector (glueBlockSignings A B x χC) := by
  rw [Discrepancy.isSignVector_iff]; intro j; by_cases hj : j ∈ B
  · rw [glueBlockSignings_apply_mem A B x χC hj]; exact Discrepancy.isSignVector_iff.mp (χC _).2 _
  · rw [glueBlockSignings_apply_not_mem A B x χC hj]; exact hx j hj

/-- Distinct connected components of `(columnGraph A)[B]` have pairwise disjoint row supports. -/
theorem eq_zero_or_eq_zero_of_mem_inducedComponent_ne {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Finset (Fin n))
    {C₁ C₂ : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent}
    (hC : C₁ ≠ C₂) {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ inducedComponent (columnGraph A) B C₁)
    (hj₂ : j₂ ∈ inducedComponent (columnGraph A) B C₂) (i : Fin m) :
    A i j₁ = 0 ∨ A i j₂ = 0 := by
  by_contra! hne
  obtain ⟨hj₁B, hC₁⟩ := (mem_inducedComponent (columnGraph A) B C₁ j₁).mp hj₁
  obtain ⟨hj₂B, hC₂⟩ := (mem_inducedComponent (columnGraph A) B C₂ j₂).mp hj₂
  have hadj : ((columnGraph A).induce (B : Set (Fin n))).Adj ⟨j₁, hj₁B⟩ ⟨j₂, hj₂B⟩ := by
    rw [SimpleGraph.induce_adj, columnGraph_adj]
    exact ⟨fun h ↦ hC (hC₁.symm.trans (by subst h; exact hC₂)), i, hne.1, hne.2⟩
  exact hC (hC₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hC₂))

private theorem glueBlockSignings_eq_of_orderEmb {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    (C₀ : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent)
    (k : Fin (inducedComponent (columnGraph A) B C₀).card) :
    glueBlockSignings A B x χC ((inducedComponent (columnGraph A) B C₀).orderEmbOfFin rfl k) =
      (χC C₀ : Fin (inducedComponent (columnGraph A) B C₀).card → ℝ) k := by
  let S₀ := inducedComponent (columnGraph A) B C₀
  obtain ⟨hcB, hC⟩ := (mem_inducedComponent (columnGraph A) B C₀ (S₀.orderEmbOfFin rfl k)).mp
    (Finset.orderEmbOfFin_mem S₀ rfl k)
  rw [glueBlockSignings_apply_mem A B x χC hcB]
  have haux : ∀ C, C = C₀ → ∀ hc : S₀.orderEmbOfFin rfl k ∈ inducedComponent (columnGraph A) B C,
      (χC C : Fin (inducedComponent (columnGraph A) B C).card → ℝ)
        (((inducedComponent (columnGraph A) B C).orderIsoOfFin rfl).symm ⟨_, hc⟩) =
        (χC C₀ : Fin S₀.card → ℝ) k := fun C h hc ↦ by
    subst h
    exact congrArg (χC C : Fin (inducedComponent (columnGraph A) B C).card → ℝ)
      (((inducedComponent (columnGraph A) B C).orderIsoOfFin rfl).symm_apply_eq.mpr
        (Subtype.ext (Finset.coe_orderIsoOfFin_apply S₀ rfl k).symm))
  exact haux _ hC _

/-- On any row `i` vanishing identically on `B`, gluing component signings incurs zero error. -/
theorem glueBlockSignings_mulVec_sub_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    {i : Fin m} (hi : ∀ j ∈ B, A i j = 0) : (A *ᵥ (glueBlockSignings A B x χC - x)) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j ∈ B
  · rw [hi j hj, zero_mul]
  · rw [glueBlockSignings_apply_not_mem A B x χC hj, sub_self, mul_zero]

/-- On any row `i` supported on some `j₀ ∈ B`, the discrepancy change of `glueBlockSignings`
equals that of the unique connected component `C₀` containing `j₀`. -/
theorem glueBlockSignings_mulVec_sub_eq_colSubmatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    {i : Fin m} {j₀ : Fin n} (hj₀ : j₀ ∈ B) (hne : A i j₀ ≠ 0) :
    let C₀ := ((columnGraph A).induce (B : Set (Fin n))).connectedComponentMk ⟨j₀, hj₀⟩
    let S₀ := inducedComponent (columnGraph A) B C₀
    (A *ᵥ (glueBlockSignings A B x χC - x)) i = (colSubmatrix A S₀ *ᵥ
      ((χC C₀ : Fin S₀.card → ℝ) - fun k ↦ x (S₀.orderEmbOfFin rfl k))) i := by
  intro C₀ S₀
  have hj₀S₀ : j₀ ∈ S₀ := (mem_inducedComponent (columnGraph A) B C₀ j₀).mpr ⟨hj₀, rfl⟩
  have hsum_sub : (A *ᵥ (glueBlockSignings A B x χC - x)) i =
      ∑ c ∈ S₀, A i c * (glueBlockSignings A B x χC c - x c) := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine (Finset.sum_subset (Finset.subset_univ S₀) fun j _ hjS₀ ↦ ?_).symm
    by_cases hjB : j ∈ B
    · set C := ((columnGraph A).induce (B : Set (Fin n))).connectedComponentMk ⟨j, hjB⟩
      have hCC₀ : C ≠ C₀ := fun h ↦ hjS₀ ((mem_inducedComponent _ B C₀ j).mpr ⟨hjB, h⟩)
      rcases eq_zero_or_eq_zero_of_mem_inducedComponent_ne A B hCC₀
          ((mem_inducedComponent (columnGraph A) B C j).mpr ⟨hjB, rfl⟩) hj₀S₀ i with hz | hz
      · rw [hz, zero_mul]
      · exact absurd hz hne
    · rw [glueBlockSignings_apply_not_mem A B x χC hjB, sub_self, mul_zero]
  rw [hsum_sub, ← sum_colSubmatrix_mul A S₀ i (fun c ↦ glueBlockSignings A B x χC c - x c)]
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [glueBlockSignings_eq_of_orderEmb A B x χC C₀ k]

/-- **Non-additive block gluing bound**: if every component `C` of `(columnGraph A)[B]` has
discrepancy increment at most `E ≥ 0`, then `‖A *ᵥ (glueBlockSignings A B x χC - x)‖ ≤ E`. -/
theorem glueBlockSignings_norm_mulVec_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    {E : ℝ} (hE : 0 ≤ E)
    (hblock : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      ‖colSubmatrix A (inducedComponent (columnGraph A) B C) *ᵥ
        ((χC C : Fin (inducedComponent (columnGraph A) B C).card → ℝ) -
          fun k ↦ x ((inducedComponent (columnGraph A) B C).orderEmbOfFin rfl k))‖ ≤ E) :
    ‖A *ᵥ (glueBlockSignings A B x χC - x)‖ ≤ E := by
  rw [pi_norm_le_iff_of_nonneg hE]; intro i; rw [Real.norm_eq_abs]
  by_cases hi : ∀ j ∈ B, A i j = 0
  · rw [glueBlockSignings_mulVec_sub_eq_zero A B x χC hi, abs_zero]; exact hE
  · push Not at hi; obtain ⟨j₀, hj₀, hne⟩ := hi
    rw [glueBlockSignings_mulVec_sub_eq_colSubmatrix A B x χC hj₀ hne, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hblock _)

/-- Triangle-inequality form of `glueBlockSignings_norm_mulVec_sub_le` relative to `z`. -/
theorem glueBlockSignings_norm_mulVec_sub_le_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x z : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card))
    {E : ℝ} (hE : 0 ≤ E)
    (hblock : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      ‖colSubmatrix A (inducedComponent (columnGraph A) B C) *ᵥ
        ((χC C : Fin (inducedComponent (columnGraph A) B C).card → ℝ) -
          fun k ↦ x ((inducedComponent (columnGraph A) B C).orderEmbOfFin rfl k))‖ ≤ E) :
    ‖A *ᵥ (glueBlockSignings A B x χC - z)‖ ≤ ‖A *ᵥ (x - z)‖ + E := by
  have hsplit : glueBlockSignings A B x χC - z = (glueBlockSignings A B x χC - x) + (x - z) := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hsplit, Matrix.mulVec_add]
  linarith [glueBlockSignings_norm_mulVec_sub_le A B x χC hE hblock,
    norm_add_le (A *ᵥ (glueBlockSignings A B x χC - x)) (A *ᵥ (x - z))]

/-- Product `PMF` on `Fin k → β` constructed by independent recursion on `k`. -/
noncomputable def piFinPMF {β : Type*} : (k : ℕ) → (Fin k → PMF β) → PMF (Fin k → β)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, ps => (ps 0).bind fun x ↦ (piFinPMF k (fun i ↦ ps i.succ)).map (Fin.cons x)

/-- Base case of `piFinPMF` at `k = 0`. -/
@[simp] theorem piFinPMF_zero {β : Type*} (ps : Fin 0 → PMF β) :
    piFinPMF 0 ps = PMF.pure Fin.elim0 := by rfl

/-- Recursive step of `piFinPMF` at `k + 1`. -/
theorem piFinPMF_succ {β : Type*} (k : ℕ) (ps : Fin (k + 1) → PMF β) : piFinPMF (k + 1) ps =
    (ps 0).bind fun x ↦ (piFinPMF k (fun i ↦ ps i.succ)).map (Fin.cons x) := by rfl

/-- Outer-measure product bound for `piFinPMF` on i.i.d. coordinates in `ENNReal`. -/
theorem piFinPMF_toOuterMeasure_forall {β : Type*} (p : PMF β) (P : β → Prop)
    {q : ENNReal} (hq : p.toOuterMeasure {x | P x} ≤ q) (k : ℕ) :
    (piFinPMF k (fun _ ↦ p)).toOuterMeasure {f | ∀ t : Fin k, P (f t)} ≤ q ^ k := by
  classical
  induction k with
  | zero => rw [piFinPMF_zero, PMF.toOuterMeasure_pure_apply, pow_zero]
            split_ifs with h <;> [exact le_rfl; exact absurd (fun t ↦ Fin.elim0 t) h]
  | succ k ih =>
    rw [piFinPMF_succ, PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ x : β, p x * ((piFinPMF k (fun _ ↦ p)).map (Fin.cons x)).toOuterMeasure
        {f | ∀ t : Fin (k + 1), P (f t)} = ({x | P x}.indicator p x) *
          (piFinPMF k (fun _ ↦ p)).toOuterMeasure {f | ∀ i : Fin k, P (f i)} := by
      intro x; rw [PMF.toOuterMeasure_map_apply, show Fin.cons x ⁻¹'
        {f : Fin (k + 1) → β | ∀ t, P (f t)} = if P x then {f : Fin k → β | ∀ i, P (f i)} else ∅
        by split_ifs with hx <;> ext f <;> simp [Fin.forall_fin_succ, hx]]
      by_cases hx : P x <;> simp [hx]
    simp_rw [hterm]; rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, pow_succ']
    exact mul_le_mul' hq ih

/-- Real-valued outer-measure product bound for `piFinPMF` on i.i.d. coordinates. -/
theorem piFinPMF_toOuterMeasure_forall_toReal {β : Type*} (p : PMF β) (P : β → Prop)
    {q : ℝ} (hq : (p.toOuterMeasure {x | P x}).toReal ≤ q) (k : ℕ) :
    ((piFinPMF k (fun _ ↦ p)).toOuterMeasure {f | ∀ t : Fin k, P (f t)}).toReal ≤ q ^ k := by
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg.trans hq
  have hle1 : p.toOuterMeasure {x | P x} ≤ 1 := (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
    ((p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))
  have hENN : p.toOuterMeasure {x | P x} ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
    exact ENNReal.ofReal_le_ofReal hq
  have hpow : (piFinPMF k (fun _ ↦ p)).toOuterMeasure {f | ∀ t : Fin k, P (f t)} ≤
      ENNReal.ofReal (q ^ k) :=
    (piFinPMF_toOuterMeasure_forall p P hENN k).trans_eq (ENNReal.ofReal_pow hq0 k).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg hq0 k))

private theorem pmf_toMeasure_top_real {γ : Type*} (r : PMF γ) (s : Set γ) :
    (@MeasureTheory.Measure.real γ ⊤ (@PMF.toMeasure γ ⊤ r)) s = (r.toOuterMeasure s).toReal := by
  simp only [MeasureTheory.Measure.real]
  rw [@PMF.toMeasure_apply_eq_toOuterMeasure_apply γ ⊤ r s MeasurableSpace.measurableSet_top]

/-- Measure-space `⊤` specialization of `piFinPMF_toOuterMeasure_forall`. -/
theorem piFinPMF_toMeasure_forall {β : Type*} (p : PMF β) (P : β → Prop)
    {q : ℝ} (hq : (@MeasureTheory.Measure.real β ⊤ (@PMF.toMeasure β ⊤ p)) {x | P x} ≤ q)
    (k : ℕ) : (@MeasureTheory.Measure.real (Fin k → β) ⊤
      (@PMF.toMeasure (Fin k → β) ⊤ (piFinPMF k (fun _ ↦ p))))
      {f | ∀ t : Fin k, P (f t)} ≤ q ^ k := by
  rw [pmf_toMeasure_top_real] at hq ⊢; exact piFinPMF_toOuterMeasure_forall_toReal p P hq k

/-- Independent product `PMF` over a duplicate-free list `l : List ι`. -/
noncomputable def piListPMF {ι : Type*} {α : ι → Type*} :
    (l : List ι) → l.Nodup → (∀ i, PMF (α i)) → PMF (∀ i ∈ l, α i)
  | [], _, _ => PMF.pure fun _ hi ↦ False.elim (List.not_mem_nil hi)
  | a :: l, hnd, ps => by
    classical exact (ps a).bind fun y ↦
      (piListPMF l (List.nodup_cons.mp hnd).2 ps).map fun g j hj ↦
        if hja : j = a then hja ▸ y else g j ((List.mem_cons.mp hj).resolve_left hja)

/-- Base case of `piListPMF` on the empty list. -/
@[simp] theorem piListPMF_nil {ι : Type*} {α : ι → Type*} (hnd : ([] : List ι).Nodup)
    (ps : ∀ i, PMF (α i)) :
    piListPMF [] hnd ps = PMF.pure fun _ hi ↦ False.elim (List.not_mem_nil hi) := by rfl

/-- Step case of `piListPMF` on `a :: l`. -/
theorem piListPMF_cons {ι : Type*} [DecidableEq ι] {α : ι → Type*} (a : ι) (l : List ι)
    (hnd : (a :: l).Nodup) (ps : ∀ i, PMF (α i)) : piListPMF (a :: l) hnd ps = (ps a).bind fun y ↦
      (piListPMF l (List.nodup_cons.mp hnd).2 ps).map fun g j hj ↦
        if hja : j = a then hja ▸ y else g j ((List.mem_cons.mp hj).resolve_left hja) := by
  dsimp [piListPMF]; congr!

/-- Every function in `(piListPMF l hnd ps).support` has every coordinate in `(ps i).support`. -/
theorem mem_support_piListPMF {ι : Type*} {α : ι → Type*} :
    ∀ {l : List ι} {hnd : l.Nodup} {ps : ∀ i, PMF (α i)} {f : ∀ i ∈ l, α i},
      f ∈ (piListPMF l hnd ps).support → ∀ (i : ι) (hi : i ∈ l), f i hi ∈ (ps i).support
  | [], _, _, _, _, i, hi => False.elim (List.not_mem_nil hi)
  | a :: l, hnd, ps, f, hf, i, hi => by
    classical rw [piListPMF_cons, PMF.mem_support_bind_iff] at hf
    obtain ⟨y, hy, hf'⟩ := hf; rw [PMF.mem_support_map_iff] at hf'; obtain ⟨g, hg, rfl⟩ := hf'
    by_cases hia : i = a
    · subst hia; simpa using hy
    · simpa [hia] using mem_support_piListPMF hg i ((List.mem_cons.mp hi).resolve_left hia)

/-- Support-property transfer for `piListPMF`. -/
theorem forall_of_mem_support_piListPMF {ι : Type*} {α : ι → Type*}
    {l : List ι} {hnd : l.Nodup} {ps : ∀ i, PMF (α i)} (Q : ∀ i, α i → Prop)
    (hsupp : ∀ i, ∀ y ∈ (ps i).support, Q i y) {f : ∀ i ∈ l, α i}
    (hf : f ∈ (piListPMF l hnd ps).support) : ∀ (i : ι) (hi : i ∈ l), Q i (f i hi) :=
  fun i hi ↦ hsupp i _ (mem_support_piListPMF hf i hi)

/-- Independent product `PMF` over a finite index type `[Fintype ι]`. -/
noncomputable def piFintypePMF {ι : Type*} [Fintype ι] {α : ι → Type*}
    (ps : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  (piListPMF (Finset.univ : Finset ι).toList (Finset.nodup_toList _) ps).map
    fun f i ↦ f i (Finset.mem_toList.mpr (Finset.mem_univ i))

/-- Definitional formula for `piFintypePMF`. -/
theorem piFintypePMF_def {ι : Type*} [Fintype ι] {α : ι → Type*} (ps : ∀ i, PMF (α i)) :
    piFintypePMF ps = (piListPMF (Finset.univ : Finset ι).toList (Finset.nodup_toList _) ps).map
      fun f i ↦ f i (Finset.mem_toList.mpr (Finset.mem_univ i)) := by rfl

/-- Every dependent function in `(piFintypePMF ps).support` has all coordinates in support. -/
theorem mem_support_piFintypePMF {ι : Type*} [Fintype ι] {α : ι → Type*}
    {ps : ∀ i, PMF (α i)} {f : ∀ i, α i} (hf : f ∈ (piFintypePMF ps).support) (i : ι) :
    f i ∈ (ps i).support := by
  rw [piFintypePMF_def, PMF.mem_support_map_iff] at hf; obtain ⟨g, hg, rfl⟩ := hf
  exact mem_support_piListPMF hg i _

/-- Support-property transfer for `piFintypePMF`. -/
theorem forall_of_mem_support_piFintypePMF {ι : Type*} [Fintype ι] {α : ι → Type*}
    {ps : ∀ i, PMF (α i)} (Q : ∀ i, α i → Prop) (hsupp : ∀ i, ∀ y ∈ (ps i).support, Q i y)
    {f : ∀ i, α i} (hf : f ∈ (piFintypePMF ps).support) (i : ι) : Q i (f i) :=
  hsupp i _ (mem_support_piFintypePMF hf i)

end BlockGluing

/-! ### Acceptance-Test Filtering and Geometric Retry Bounds -/

section RetryPMF

/-- Any set of positive `toOuterMeasure.toReal` meets `p.support`. -/
theorem exists_mem_support_of_outerMeasure_pos {α : Type*} (p : PMF α) (s : Set α)
    (hpos : 0 < (p.toOuterMeasure s).toReal) : ∃ a ∈ s, a ∈ p.support := by
  have : p.toOuterMeasure s ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  obtain ⟨a, hap, has⟩ := Set.not_disjoint_iff.mp (by rwa [← p.toOuterMeasure_apply_eq_zero_iff s])
  exact ⟨a, has, hap⟩

/-- Conditioned `PMF` restricted to an acceptance set `s` of positive probability. -/
noncomputable def acceptedPMF {α : Type*} (p : PMF α) (s : Set α)
    (hpos : 0 < (p.toOuterMeasure s).toReal) : PMF α :=
  p.filter s (exists_mem_support_of_outerMeasure_pos p s hpos)

/-- Definitional formula for `acceptedPMF`. -/
theorem acceptedPMF_def {α : Type*} (p : PMF α) (s : Set α)
    (hpos : 0 < (p.toOuterMeasure s).toReal) : acceptedPMF p s hpos =
      p.filter s (exists_mem_support_of_outerMeasure_pos p s hpos) := by rfl

/-- Support characterization for `acceptedPMF`. -/
theorem mem_support_acceptedPMF_iff {α : Type*} (p : PMF α) (s : Set α)
    (hpos : 0 < (p.toOuterMeasure s).toReal) (a : α) :
    a ∈ (acceptedPMF p s hpos).support ↔ a ∈ s ∧ a ∈ p.support := by
  rw [acceptedPMF_def, PMF.mem_support_filter_iff]

/-- If `s` has outer measure at least `3 / 4`, then `sᶜ` has outer measure at most `1 / 4`. -/
theorem outerMeasure_compl_le_quarter {α : Type*} (p : PMF α) (s : Set α)
    (hs : (3 : ℝ) / 4 ≤ (p.toOuterMeasure s).toReal) : (p.toOuterMeasure sᶜ).toReal ≤ 1 / 4 := by
  have hadd := MeasureTheory.probReal_add_probReal_compl (μ := @PMF.toMeasure α ⊤ p) (s := s)
    MeasurableSpace.measurableSet_top
  rw [pmf_toMeasure_top_real p s, pmf_toMeasure_top_real p sᶜ] at hadd; linarith

/-- Failure probability of `K` independent trials missing `s` (mass `≥ 3/4`) is `≤ (1/4)^K`. -/
theorem piFinPMF_toOuterMeasure_not_mem_le {α : Type*} (p : PMF α) (s : Set α)
    (hs : (3 : ℝ) / 4 ≤ (p.toOuterMeasure s).toReal) (K : ℕ) :
    ((piFinPMF K (fun _ ↦ p)).toOuterMeasure {f | ∀ t : Fin K, f t ∉ s}).toReal ≤
      (1 / 4 : ℝ) ^ K :=
  piFinPMF_toOuterMeasure_forall_toReal p (fun a ↦ a ∉ s) (outerMeasure_compl_le_quarter p s hs) K

/-- Geometric series bound `∑ k ∈ Finset.range K, (1 / 4) ^ k ≤ 4 / 3` for expected retries. -/
theorem sum_inv_four_pow_le (K : ℕ) : ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  norm_num; linarith

end RetryPMF

/-! ### Bootstrapping Algebra and Smoothed `iterLog` Recurrence -/

section BootstrappingAlgebra

/-- One-step component-size recurrence `g(N) = ⌊a (1 + log N)⌋₊` (returning `0` at `N = 0`). -/
noncomputable def bootstrapNext (a : ℝ) (N : ℕ) : ℕ :=
  if N = 0 then 0 else Nat.floor (a * (1 + Real.log (N : ℝ)))

/-- Definitional formula for `bootstrapNext`. -/
theorem bootstrapNext_def (a : ℝ) (N : ℕ) :
    bootstrapNext a N = if N = 0 then 0 else Nat.floor (a * (1 + Real.log (N : ℝ))) := by rfl

/-- At `N = 0`, `bootstrapNext a 0 = 0`. -/
@[simp] theorem bootstrapNext_zero (a : ℝ) : bootstrapNext a 0 = 0 := by simp [bootstrapNext_def]

/-- For `N ≠ 0`, `bootstrapNext a N = Nat.floor (a * (1 + Real.log N))`. -/
theorem bootstrapNext_of_ne_zero (a : ℝ) {N : ℕ} (hN : N ≠ 0) :
    bootstrapNext a N = Nat.floor (a * (1 + Real.log (N : ℝ))) := by simp [bootstrapNext_def, hN]

/-- Real-cast upper bound `(bootstrapNext a N : ℝ) ≤ a * (1 + Real.log N)` for `0 ≤ a`, `1 ≤ N`. -/
theorem bootstrapNext_cast_le {a : ℝ} (ha : 0 ≤ a) {N : ℕ} (hN : 1 ≤ N) :
    (bootstrapNext a N : ℝ) ≤ a * (1 + Real.log (N : ℝ)) := by
  rw [bootstrapNext_of_ne_zero a (Nat.pos_iff_ne_zero.mp hN)]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  exact Nat.floor_le (mul_nonneg ha (by linarith))

/-- Iterated block-size recurrence `N_0 = n`, `N_{r+1} = bootstrapNext a N_r`. -/
noncomputable def bootstrapRecSize (a : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => n | r + 1 => bootstrapNext a (bootstrapRecSize a n r)

/-- Base case `bootstrapRecSize a n 0 = n`. -/
@[simp] theorem bootstrapRecSize_zero (a : ℝ) (n : ℕ) : bootstrapRecSize a n 0 = n := by rfl

/-- Step formula `bootstrapRecSize a n (r + 1) = bootstrapNext a (bootstrapRecSize a n r)`. -/
@[simp] theorem bootstrapRecSize_succ (a : ℝ) (n r : ℕ) :
    bootstrapRecSize a n (r + 1) = bootstrapNext a (bootstrapRecSize a n r) := by rfl

/-- Elementary logarithm inequality `1 + 2 * Real.log a ≤ a - 1` for `8 ≤ a`. -/
theorem one_add_two_mul_log_le_sub_one {a : ℝ} (ha : 8 ≤ a) : 1 + 2 * Real.log a ≤ a - 1 := by
  have ha4 : 0 < a / 4 := by linarith
  have := Real.log_le_sub_one_of_pos ha4
  have : Real.log a = Real.log (a / 4) + Real.log 4 := by
    rw [← Real.log_mul ha4.ne' (by norm_num)]; ring_nf
  have : Real.log 4 < 2 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  linarith

/-- One-step bootstrapping recurrence inequality `a * (1 + log (a^2 * u)) ≤ a^2 * log (e + u)`
for `8 ≤ a` and `1 ≤ u`. -/
theorem bootstrap_step_ineq {a u : ℝ} (ha : 8 ≤ a) (hu : 1 ≤ u) :
    a * (1 + Real.log (a ^ 2 * u)) ≤ a ^ 2 * Real.log (Real.exp 1 + u) := by
  have ha_pos : 0 < a := by linarith
  have := (by rw [Real.log_mul (pow_ne_zero 2 ha_pos.ne') (by linarith), Real.log_pow]; norm_num :
    Real.log (a ^ 2 * u) = 2 * Real.log a + Real.log u)
  have := one_add_two_mul_log_le_sub_one ha
  have hle : 1 ≤ Real.log (Real.exp 1 + u) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]; linarith
  have := Real.log_le_log (by linarith : 0 < u) (by linarith [Real.exp_pos 1] : u ≤ Real.exp 1 + u)
  have := le_mul_of_one_le_right (by linarith : 0 ≤ a - 1) hle
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (a ^ 2 * u) ≤
    a * Real.log (Real.exp 1 + u)) ha_pos.le).trans_eq (by ring)

/-- Upper bound `(bootstrapRecSize a n r : ℝ) ≤ a ^ 2 * iterLog r n` for `8 ≤ a` and `1 ≤ n`. -/
theorem bootstrapRecSize_le {a : ℝ} (ha : 8 ≤ a) (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    (bootstrapRecSize a n r : ℝ) ≤ a ^ 2 * iterLog r (n : ℝ) := by
  induction r with
  | zero => rw [bootstrapRecSize_zero, iterLog_zero]; have : 1 ≤ a ^ 2 := by nlinarith
            nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  | succ r ih =>
    rw [bootstrapRecSize_succ]; set N := bootstrapRecSize a n r
    by_cases hN0 : N = 0
    · rw [hN0, bootstrapNext_zero, Nat.cast_zero]
      exact mul_nonneg (sq_nonneg a) (iterLog_nonneg (Nat.cast_nonneg n))
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hlog := Real.log_le_log (by exact_mod_cast hN1) ih
      refine (bootstrapNext_cast_le (by linarith) hN1).trans
        ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by linarith)).trans ?_)
      rw [iterLog_succ]; exact bootstrap_step_ineq ha (one_le_iterLog (by exact_mod_cast hn))

/-- Terminal block-size bound `(bootstrapRecSize a n (iterLogStar n) : ℝ) ≤ a^2 * exp 1`. -/
theorem bootstrapRecSize_iterLogStar_le {a : ℝ} (ha : 8 ≤ a) (n : ℕ) (hn : 1 ≤ n) :
    (bootstrapRecSize a n (iterLogStar n) : ℝ) ≤ a ^ 2 * Real.exp 1 :=
  (bootstrapRecSize_le ha n hn (iterLogStar n)).trans
    (mul_le_mul_of_nonneg_left (iterLog_iterLogStar_le n) (sq_nonneg a))

/-- Recurrence scale parameter `bootstrapA d s = max 8 (8 * d * s)`. -/
def bootstrapA (d s : ℝ) : ℝ := max 8 (8 * d * s)

/-- Definitional formula for `bootstrapA`. -/
theorem bootstrapA_def (d s : ℝ) : bootstrapA d s = max 8 (8 * d * s) := by rfl

/-- Compatibility between `components_bound` and `bootstrapNext`: component sizes bounded by
`2 * (max 1 (d * (s - 1)) + 1) * (1 + log (4 * N) / K)` are `≤ bootstrapNext (bootstrapA d s) N`. -/
theorem components_bound_le_bootstrapNext {d s K : ℝ} {N M : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hK : 2 * Real.log (4 * (max 1 (d * (s - 1))) ^ 2) ≤ K)
    (hM : (M : ℝ) ≤ 2 * (max 1 (d * (s - 1)) + 1) * (1 + Real.log (4 * (N : ℝ)) / K)) :
    M ≤ bootstrapNext (bootstrapA d s) N := by
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_real
  have hlog4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_three]
  have hK_low : 2 * Real.log 4 ≤ K := (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
    (by nlinarith [le_max_left (1 : ℝ) (d * (s - 1))])) (by norm_num)).trans hK
  have hK_pos : 0 < K := by linarith
  have hlog4N : Real.log (4 * (N : ℝ)) / K ≤ 1 + 2 * Real.log (N : ℝ) := by
    have := (div_le_one hK_pos).mpr (by linarith : Real.log 4 ≤ K)
    have := div_le_self hlogN (by linarith : 1 ≤ K)
    rw [Real.log_mul (by norm_num) (by linarith), add_div]; linarith
  have hfactor : 2 * (max 1 (d * (s - 1)) + 1) ≤ 4 * d * s := by
    have := add_le_of_le_sub_right (max_le (by nlinarith : (1 : ℝ) ≤ 2 * d * s - 1)
      (by nlinarith : d * (s - 1) ≤ 2 * d * s - 1))
    linarith
  have h1 : 1 + Real.log (4 * (N : ℝ)) / K ≤ 2 * (1 + Real.log (N : ℝ)) := by linarith
  have hM_le : (M : ℝ) ≤ bootstrapA d s * (1 + Real.log (N : ℝ)) :=
    hM.trans ((mul_le_mul hfactor h1
      (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg (by linarith)) hK_pos.le))
      (by nlinarith)).trans ((by ring : 4 * d * s * (2 * (1 + Real.log (N : ℝ))) =
        8 * d * s * (1 + Real.log (N : ℝ))).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right 8 (8 * d * s)) (by linarith))))
  rw [bootstrapNext_of_ne_zero _ (Nat.pos_iff_ne_zero.mp hN)]; exact Nat.le_floor hM_le

/-- Universal constant `bootstrapConst C_alg c_tail = max C_alg ((8 / c_tail) ^ (1 / 3))`. -/
noncomputable def bootstrapConst (C_alg c_tail : ℝ) : ℝ := max C_alg ((8 / c_tail) ^ (1 / 3 : ℝ))

/-- Definitional formula for `bootstrapConst`. -/
theorem bootstrapConst_def (C_alg c_tail : ℝ) :
    bootstrapConst C_alg c_tail = max C_alg ((8 / c_tail) ^ (1 / 3 : ℝ)) := by rfl

/-- Positivity of `bootstrapConst` whenever `0 < C_alg`. -/
theorem bootstrapConst_pos {C_alg c_tail : ℝ} (hC : 0 < C_alg) :
    0 < bootstrapConst C_alg c_tail := lt_of_lt_of_le hC (le_max_left _ _)

private theorem rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private theorem rpow_one_third_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) + y ^ (1 / 3 : ℝ) := by
  set u := x ^ (1 / 3 : ℝ); set v := y ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hx _; have hv : 0 ≤ v := Real.rpow_nonneg hy _
  have := rpow_one_third_pow_three hx; have := rpow_one_third_pow_three hy
  exact (Real.rpow_le_rpow (add_nonneg hx hy) (by nlinarith [sq_nonneg u, sq_nonneg v] :
    x + y ≤ (u + v) ^ 3) (by norm_num)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg hu hv)]; norm_num)

/-- Recursive-level partial-rounding target `bootstrapB`. -/
noncomputable def bootstrapB (C_alg c_tail d s : ℝ) : ℝ :=
  bootstrapConst C_alg c_tail * (√d + (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ))

/-- Definitional formula for `bootstrapB`. -/
theorem bootstrapB_def (C_alg c_tail d s : ℝ) : bootstrapB C_alg c_tail d s =
    bootstrapConst C_alg c_tail * (√d + (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ)) := by rfl

/-- Terminal-block partial-rounding target `bootstrapBlockB`. -/
noncomputable def bootstrapBlockB (C_alg c_tail d : ℝ) (N : ℕ) : ℝ :=
  bootstrapConst C_alg c_tail * (√d + (d * Real.log (2 * (N : ℝ))) ^ (1 / 3 : ℝ))

/-- Definitional formula for `bootstrapBlockB`. -/
theorem bootstrapBlockB_def (C_alg c_tail d : ℝ) (N : ℕ) : bootstrapBlockB C_alg c_tail d N =
    bootstrapConst C_alg c_tail * (√d + (d * Real.log (2 * (N : ℝ))) ^ (1 / 3 : ℝ)) := by rfl

/-- Lower bound `C_alg * √d ≤ bootstrapB C_alg c_tail d s` for `0 ≤ C_alg`, `1 ≤ d`, `1 ≤ s`. -/
theorem bootstrapB_ge_mul_sqrt {C_alg c_tail d s : ℝ} (hC : 0 ≤ C_alg) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    C_alg * √d ≤ bootstrapB C_alg c_tail d s := by
  have hK0 : C_alg ≤ bootstrapConst C_alg c_tail := le_max_left _ _
  have hrpow : 0 ≤ (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by nlinarith))) _
  rw [bootstrapB_def]
  exact (mul_le_mul_of_nonneg_right hK0 (Real.sqrt_nonneg d)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrpow) (hC.trans hK0))

private theorem tail_exponent_ge_eight_mul_log {C_alg c_tail d x : ℝ}
    (hc : 0 < c_tail) (hd : 0 < d) (hx : 0 ≤ x) :
    8 * x ≤ c_tail * (bootstrapConst C_alg c_tail * (√d + (d * x) ^ (1 / 3 : ℝ))) ^ 3 / d := by
  have hK0 : 0 ≤ bootstrapConst C_alg c_tail :=
    (Real.rpow_nonneg (by positivity) _).trans (le_max_right _ _)
  have hdx : 0 ≤ d * x := mul_nonneg hd.le hx
  have hcube : (bootstrapConst C_alg c_tail) ^ 3 * (d * x) ≤
      (bootstrapConst C_alg c_tail * (√d + (d * x) ^ (1 / 3 : ℝ))) ^ 3 :=
    (by rw [mul_pow, rpow_one_third_pow_three hdx] : (bootstrapConst C_alg c_tail) ^ 3 * (d * x) =
      (bootstrapConst C_alg c_tail * (d * x) ^ (1 / 3 : ℝ)) ^ 3).trans_le
      (pow_le_pow_left₀ (mul_nonneg hK0 (Real.rpow_nonneg hdx _))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg d)) hK0) 3)
  have h8 : 8 / c_tail ≤ (bootstrapConst C_alg c_tail) ^ 3 := by
    conv_lhs => rw [← rpow_one_third_pow_three (by positivity : 0 ≤ 8 / c_tail)]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (le_max_right _ _) 3
  calc 8 * x = c_tail * ((8 / c_tail) * (d * x)) / d := by field_simp [hc.ne', hd.ne']
    _ ≤ c_tail * ((bootstrapConst C_alg c_tail) ^ 3 * (d * x)) / d := by gcongr
    _ ≤ c_tail * (bootstrapConst C_alg c_tail * (√d + (d * x) ^ (1 / 3 : ℝ))) ^ 3 / d := by gcongr

/-- Verification of the component-size exponent condition `2 * log (4 * Δ^2) ≤ K` for
`K = c_tail * (bootstrapB C_alg c_tail d s)^3 / d`. -/
theorem two_mul_log_four_deg_sq_le_K {C_alg c_tail d s : ℝ}
    (hc : 0 < c_tail) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    0 < c_tail * (bootstrapB C_alg c_tail d s) ^ 3 / d ∧
      2 * Real.log (4 * (max 1 (d * (s - 1))) ^ 2) ≤
        c_tail * (bootstrapB C_alg c_tail d s) ^ 3 / d := by
  have hlog : 0 < Real.log (2 * d * s) := Real.log_pos (by nlinarith)
  have htail := tail_exponent_ge_eight_mul_log (C_alg := C_alg) (d := d) hc (by linarith) hlog.le
  rw [← bootstrapB_def] at htail
  have hsq : 4 * (max 1 (d * (s - 1))) ^ 2 ≤ (2 * d * s) ^ 2 := by
    have := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 (d * (s - 1))))
      (max_le (by nlinarith) (by nlinarith) : max 1 (d * (s - 1)) ≤ d * s) 2
    linarith
  have hle : Real.log (4 * (max 1 (d * (s - 1))) ^ 2) ≤ 2 * Real.log (2 * d * s) := by
    have h := Real.log_le_log (by positivity : 0 < 4 * (max 1 (d * (s - 1))) ^ 2) hsq
    rw [Real.log_pow] at h; norm_num at h; exact h
  exact ⟨by linarith, by linarith⟩

/-- Terminal-level union-bound verification: `N * exp (-(c_tail * bN^3 / d)) ≤ 1 / 4`. -/
theorem mul_exp_neg_terminal_le_quarter {C_alg c_tail d : ℝ} {N : ℕ}
    (hc : 0 < c_tail) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (N : ℝ) * Real.exp (-(c_tail * (bootstrapBlockB C_alg c_tail d N) ^ 3 / d)) ≤ 1 / 4 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have htail := tail_exponent_ge_eight_mul_log (C_alg := C_alg) (d := d) hc (by linarith) hlog
  rw [← bootstrapBlockB_def] at htail
  have : Real.log ((2 * (N : ℝ)) ^ 2) ≤ c_tail * (bootstrapBlockB C_alg c_tail d N) ^ 3 / d := by
    rw [Real.log_pow]; norm_num; linarith
  have hexp : Real.exp (-(c_tail * (bootstrapBlockB C_alg c_tail d N) ^ 3 / d)) ≤
      ((2 * (N : ℝ)) ^ 2)⁻¹ :=
    (Real.exp_le_exp.mpr (by linarith : -(c_tail * (bootstrapBlockB C_alg c_tail d N) ^ 3 / d) ≤
      -Real.log ((2 * (N : ℝ)) ^ 2))).trans_eq (by rw [Real.exp_neg, Real.exp_log (by positivity)])
  exact (mul_le_mul_of_nonneg_left hexp hN_pos.le).trans
    ((by field_simp [hN_pos.ne']; norm_num : (N : ℝ) * ((2 * (N : ℝ)) ^ 2)⁻¹ =
      1 / (4 * (N : ℝ))).trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith)))

private theorem mul_log_eight_mul_le_sqrt {d : ℝ} (hd : 1 ≤ d) : Real.log (8 * d) ≤ 3 * √d := by
  have : (1 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have : Real.log (8 * d) = 3 * Real.log 2 + 2 * Real.log (√d) := by
    rw [Real.log_mul (by norm_num) (by linarith), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ d), Real.log_pow]
    push_cast; ring
  have : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < √d)]

private theorem d_mul_rpow_one_third_le_two_sqrt {d x : ℝ}
    (hd : 1 ≤ d) (hx0 : 0 ≤ x) (hx : x ≤ 8 * √d) : (d * x) ^ (1 / 3 : ℝ) ≤ 2 * √d := by
  have : (2 * √d) ^ 3 = 8 * d * √d := by
    rw [mul_pow, show √d ^ 3 = √d ^ 2 * √d by ring, Real.sq_sqrt (by linarith)]; ring
  have hcube : d * x ≤ (2 * √d) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ d); linarith
  exact (Real.rpow_le_rpow (mul_nonneg (by linarith) hx0) hcube (by norm_num)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num)

/-- Logarithm bound `(d * log (2 * d)) ^ (1/3) ≤ 2 * √d` for `1 ≤ d`. -/
theorem d_mul_log_two_mul_rpow_le {d : ℝ} (hd : 1 ≤ d) :
    (d * Real.log (2 * d)) ^ (1 / 3 : ℝ) ≤ 2 * √d := by
  have := Real.log_le_log (by linarith) (by linarith : 2 * d ≤ 8 * d)
  exact d_mul_rpow_one_third_le_two_sqrt hd (Real.log_nonneg (by linarith))
    (by linarith [mul_log_eight_mul_le_sqrt hd, Real.sqrt_nonneg d])

private theorem bootstrapB_le_three_const {C_alg c_tail d s : ℝ}
    (hC : 0 ≤ C_alg) (hd : 1 ≤ d) (hs : 1 ≤ s) : bootstrapB C_alg c_tail d s ≤
      3 * bootstrapConst C_alg c_tail * (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by
  have hK0 : 0 ≤ bootstrapConst C_alg c_tail := hC.trans (le_max_left _ _)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hlog2s : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have : (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ) ≤
      (d * Real.log d) ^ (1 / 3 : ℝ) + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ) := by
    rw [show 2 * d * s = d * (2 * s) by ring, Real.log_mul (by linarith) (by linarith), mul_add]
    exact rpow_one_third_add_le (mul_nonneg (by linarith) hlogd) (mul_nonneg (by linarith) hlog2s)
  have : (d * Real.log d) ^ (1 / 3 : ℝ) ≤ 2 * √d := (Real.rpow_le_rpow (mul_nonneg (by linarith)
    hlogd) (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith))
    (by norm_num)).trans (d_mul_log_two_mul_rpow_le hd)
  have := Real.sqrt_nonneg d; have : 0 ≤ (d * Real.log (2 * s)) ^ (1 / 3 : ℝ) := by positivity
  rw [bootstrapB_def]
  exact (mul_le_mul_of_nonneg_left (by linarith : √d + (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ) ≤
    3 * (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ))) hK0).trans_eq (by ring)

private theorem bootstrapBlockB_le_three_const {C_alg c_tail d x₀ y : ℝ} {M : ℕ}
    (hC : 0 ≤ C_alg) (hd : 1 ≤ d) (hM : 1 ≤ M) (hx0 : 0 ≤ x₀) (hx_sqrt : x₀ ≤ 8 * √d)
    (hy : 0 ≤ y) (hlog_le : Real.log (2 * (M : ℝ)) ≤ x₀ + 2 * y) :
    bootstrapBlockB C_alg c_tail d M ≤
      3 * bootstrapConst C_alg c_tail * (√d + (d * y) ^ (1 / 3 : ℝ)) := by
  have hK0 : 0 ≤ bootstrapConst C_alg c_tail := hC.trans (le_max_left _ _)
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2_rpow : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 2 ^ 3) (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  have h1 : (d * Real.log (2 * (M : ℝ))) ^ (1 / 3 : ℝ) ≤ (d * x₀ + 2 * (d * y)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
      ((mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans_eq (by ring)) (by norm_num)
  have := rpow_one_third_add_le (x := d * x₀) (y := 2 * (d * y))
    (mul_nonneg (by linarith) hx0) (by positivity)
  have := d_mul_rpow_one_third_le_two_sqrt hd hx0 hx_sqrt
  have : (2 * (d * y)) ^ (1 / 3 : ℝ) ≤ 2 * (d * y) ^ (1 / 3 : ℝ) :=
    (Real.mul_rpow (by norm_num) (mul_nonneg (by linarith) hy)).trans_le
      (mul_le_mul_of_nonneg_right h2_rpow (by positivity))
  have := Real.sqrt_nonneg d; have : 0 ≤ (d * y) ^ (1 / 3 : ℝ) := by positivity
  rw [bootstrapBlockB_def]
  exact (mul_le_mul_of_nonneg_left (by linarith : √d + (d * Real.log (2 * (M : ℝ))) ^ (1 / 3 : ℝ) ≤
    3 * (√d + (d * y) ^ (1 / 3 : ℝ))) hK0).trans_eq (by ring)

/-- Iterated-logarithm bound on `log (2 * max 1 N_k)` after `k` levels of recursion. -/
theorem log_two_mul_max_bootstrapRecSize_le (d s : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.log (2 * max 1 (bootstrapRecSize (bootstrapA d s) n k : ℝ)) ≤
      2 * Real.log (2 * bootstrapA d s) + iterLog (k + 1) (n : ℝ) := by
  set a := bootstrapA d s; have ha : 8 ≤ a := le_max_left _ _
  have : 1 ≤ iterLog k (n : ℝ) := one_le_iterLog (by exact_mod_cast hn)
  have := max_le (by nlinarith : (1 : ℝ) ≤ a ^ 2 * iterLog k (n : ℝ))
    (bootstrapRecSize_le ha n hn k)
  have hpos : 0 < 2 * max (1 : ℝ) (bootstrapRecSize a n k : ℝ) :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine (Real.log_le_log hpos (show 2 * max (1 : ℝ) (bootstrapRecSize a n k : ℝ) ≤
    (2 * a) ^ 2 * iterLog k (n : ℝ) by nlinarith)).trans ?_
  rw [Real.log_mul (pow_ne_zero 2 (by linarith)) (by linarith), Real.log_pow, Nat.cast_ofNat]
  exact add_le_add le_rfl (log_iterLog_le_iterLog_succ (Nat.cast_nonneg n))

/-- Explicit constant `C_k` for the fixed-depth bootstrapping bound (`eq:fixed`). -/
noncomputable def bootstrapFixedConst (C_alg c_tail : ℝ) (k : ℕ) : ℝ :=
  3 * C_alg * ((k : ℝ) + 1) * bootstrapConst C_alg c_tail

/-- Definitional formula for `bootstrapFixedConst`. -/
theorem bootstrapFixedConst_def (C_alg c_tail : ℝ) (k : ℕ) : bootstrapFixedConst C_alg c_tail k =
    3 * C_alg * ((k : ℝ) + 1) * bootstrapConst C_alg c_tail := by rfl

/-- Positivity of `bootstrapFixedConst` when `0 < C_alg`. -/
theorem bootstrapFixedConst_pos {C_alg c_tail : ℝ} (hC : 0 < C_alg) (k : ℕ) :
    0 < bootstrapFixedConst C_alg c_tail k := by
  rw [bootstrapFixedConst_def]; have := bootstrapConst_pos (c_tail := c_tail) hC; positivity

/-- Fixed-depth bootstrapping discrepancy bound (`eq:fixed`) at depth `k`. -/
theorem fixed_depth_error_le {C_alg c_tail d s : ℝ}
    (hC : 0 ≤ C_alg) (hd : 1 ≤ d) (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    C_alg * (k : ℝ) * bootstrapB C_alg c_tail d s +
        C_alg * bootstrapBlockB C_alg c_tail d (max 1 (bootstrapRecSize (bootstrapA d s) n k)) ≤
      bootstrapFixedConst C_alg c_tail k *
        (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
  set a := bootstrapA d s; set Nk := bootstrapRecSize a n k
  have hlog2s : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have hiter : 0 ≤ iterLog (k + 1) (n : ℝ) := iterLog_nonneg (Nat.cast_nonneg n)
  have := log_two_mul_max_bootstrapRecSize_le d s hn k
  have : Real.log (2 * a) = Real.log (8 * d) + Real.log (2 * s) := by
    rw [show a = 8 * d * s from max_eq_right (by nlinarith),
      show 2 * (8 * d * s) = (8 * d) * (2 * s) by ring, Real.log_mul (by linarith) (by linarith)]
  have hlog_max : Real.log (2 * ((max 1 Nk : ℕ) : ℝ)) ≤
      2 * Real.log (8 * d) + 2 * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ)) := by
    push_cast [Nat.cast_max]; linarith
  have hBlk := bootstrapBlockB_le_three_const (C_alg := C_alg) (c_tail := c_tail) hC hd
    (le_max_left 1 Nk) (by linarith [Real.log_nonneg (by linarith : 1 ≤ 8 * d)])
    (by linarith [mul_log_eight_mul_le_sqrt hd, Real.sqrt_nonneg d])
    (add_nonneg hlog2s hiter) hlog_max
  have hB := (bootstrapB_le_three_const (C_alg := C_alg) (c_tail := c_tail) hC hd hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow
      (mul_nonneg (by linarith) hlog2s) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hiter) (by linarith)) (by norm_num)))
      (mul_nonneg (by norm_num) (hC.trans (le_max_left _ _))))
  rw [bootstrapFixedConst_def]
  exact (add_le_add (mul_le_mul_of_nonneg_left hB (mul_nonneg hC (Nat.cast_nonneg k)))
    (mul_le_mul_of_nonneg_left hBlk hC)).trans_eq (by ring)

/-- Terminal logarithm bound at depth `iterLogStar n`. -/
theorem log_two_mul_max_bootstrapRecSize_iterLogStar_le (d s : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * max 1 (bootstrapRecSize (bootstrapA d s) n (iterLogStar n) : ℝ)) ≤
      2 * Real.log (2 * bootstrapA d s) + 1 := by
  set a := bootstrapA d s; have ha : 8 ≤ a := le_max_left _ _
  have := max_le (by nlinarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ a ^ 2 * Real.exp 1)
    (bootstrapRecSize_iterLogStar_le ha n hn)
  have hpos : 0 < 2 * max (1 : ℝ) (bootstrapRecSize a n (iterLogStar n) : ℝ) :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine (Real.log_le_log hpos (show 2 * max (1 : ℝ) (bootstrapRecSize a n (iterLogStar n) : ℝ) ≤
    (2 * a) ^ 2 * Real.exp 1 by nlinarith [Real.exp_pos 1])).trans_eq ?_
  rw [Real.log_mul (pow_ne_zero 2 (by linarith)) (Real.exp_pos 1).ne', Real.log_pow, Real.log_exp]
  norm_num

/-- Explicit universal constant `C_uni` for the uniform-depth bound (`eq:uniform`). -/
noncomputable def bootstrapUniformConst (C_alg c_tail : ℝ) : ℝ :=
  3 * C_alg * bootstrapConst C_alg c_tail

/-- Definitional formula for `bootstrapUniformConst`. -/
theorem bootstrapUniformConst_def (C_alg c_tail : ℝ) :
    bootstrapUniformConst C_alg c_tail = 3 * C_alg * bootstrapConst C_alg c_tail := by rfl

/-- Positivity of `bootstrapUniformConst` when `0 < C_alg`. -/
theorem bootstrapUniformConst_pos {C_alg c_tail : ℝ} (hC : 0 < C_alg) :
    0 < bootstrapUniformConst C_alg c_tail := by
  rw [bootstrapUniformConst_def]; exact mul_pos (mul_pos (by norm_num) hC) (bootstrapConst_pos hC)

/-- Uniform-depth bootstrapping discrepancy bound (`eq:uniform`) at depth `r = iterLogStar n`. -/
theorem uniform_depth_error_le {C_alg c_tail d s : ℝ}
    (hC : 0 ≤ C_alg) (hd : 1 ≤ d) (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    C_alg * (iterLogStar n : ℝ) * bootstrapB C_alg c_tail d s +
        C_alg * bootstrapBlockB C_alg c_tail d
          (max 1 (bootstrapRecSize (bootstrapA d s) n (iterLogStar n))) ≤
      bootstrapUniformConst C_alg c_tail *
        (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) := by
  set a := bootstrapA d s; set Nr := bootstrapRecSize a n (iterLogStar n)
  have hlog2s : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have := log_two_mul_max_bootstrapRecSize_iterLogStar_le d s hn
  have : Real.log (2 * a) = Real.log (8 * d) + Real.log (2 * s) := by
    rw [show a = 8 * d * s from max_eq_right (by nlinarith),
      show 2 * (8 * d * s) = (8 * d) * (2 * s) by ring, Real.log_mul (by linarith) (by linarith)]
  have hlog_max : Real.log (2 * ((max 1 Nr : ℕ) : ℝ)) ≤
      (2 * Real.log (8 * d) + 1) + 2 * Real.log (2 * s) := by push_cast [Nat.cast_max]; linarith
  have : (1 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hBlk := bootstrapBlockB_le_three_const (C_alg := C_alg) (c_tail := c_tail) hC hd
    (le_max_left 1 Nr) (by linarith [Real.log_nonneg (by linarith : 1 ≤ 8 * d)])
    (by linarith [mul_log_eight_mul_le_sqrt hd]) hlog2s hlog_max
  have hB := bootstrapB_le_three_const (C_alg := C_alg) (c_tail := c_tail) hC hd hs
  rw [bootstrapUniformConst_def]
  have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hC (Nat.cast_nonneg (iterLogStar n)))
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left hBlk hC)).trans_eq (by ring)

end BootstrappingAlgebra

end Papers.arxiv_2609_19714
