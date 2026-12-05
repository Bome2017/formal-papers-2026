module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Wendy Di, "Stochastic Multilevel
   Sampling for Inverse Problems via Coarse-Space Identifiability", arXiv:2611.12667 (v1),
   https://arxiv.org/abs/2611.12667v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12667.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Projected Armijo Line Search and Complete Stochastic Multilevel Algorithm

Properties of Euclidean convex projection along search paths, positive-rescaling invariance of
the correction-batch step scale and candidate grid, exact and sampled line-search identities,
conditional unbiasedness of the projected line-search estimators, Proposition
`prop:projected-candidate-decrease`, and the complete Algorithm 1 (`alg:amls`) with feasibility
invariance, sampled descent, and a non-vacuity witness.

## Main declarations

* `euclidProj_mem`, `euclidProj_eq_self_of_mem`, `euclidProj_lipschitz`, `projPath_mem`,
  `projPath_zero_of_mem`, `projDisp_zero_of_mem`: Euclidean convex projection properties.
* `batchStepScale_nonneg`, `batchStepScale_zero_dir`, `batchStepScale_smul_pos`,
  `projPath_smul_pos_candidate`, `candidateGrid_image_smul_pos`: positive-rescaling invariance.
* `lsqObj_sub_eq`, `lsqObj_projPath_sub`, `sampled_lsqObj_sub_eq`,
  `sampledGrad_dot_eq_neg_sampledLinearDecrease`, `armijoAccepted_iff_sampled_lsqObj`:
  exact and sampled least-squares line-search identities.
* `integral_sampledLinearDecrease`, `integral_sampledQuadTerm`: conditional unbiasedness.
* `projected_candidate_decrease_pointwise`, `projected_candidate_decrease`:
  sufficient decrease for a projected candidate under simultaneous one-sided bounds.
* `LocalSolver`, `lsqrSteps`, `localCoarseStep`, `localDirection`, `projectedArmijoStep`,
  `amlsLevelStep`, `amlsSweep`, `amlsRun`: complete stochastic multilevel algorithm with
  feasibility invariance, sampled Armijo descent, and `amlsRun_nontrivial_witness`.

## Source correspondence

* `stochastic_multilevel_sisc.tex` (`arXiv:2611.12667v1`):
  Sections 3.3, 3.4 (`alg:amls`), and 4.3 (`prop:projected-candidate-decrease`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12667

open Matrix MeasureTheory

section ProjectionProperties

open PaperLib

/-- The Euclidean projection `euclidProj C x` onto a nonempty closed convex set `C` lies in
`C`. -/
theorem euclidProj_mem {ι : Type*} [Fintype ι] {C : Set (EuclideanSpace ℝ ι)}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) (x : ι → ℝ) :
    WithLp.toLp 2 (euclidProj C x) ∈ C := by
  rw [euclidProj_def]
  exact Optimization.convexProj_mem hCne hCcl hC (WithLp.toLp 2 x)

/-- Every point already in a convex set `C` is fixed by `euclidProj C`. -/
theorem euclidProj_eq_self_of_mem {ι : Type*} [Fintype ι] {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C) :
    euclidProj C x = x := by
  rw [euclidProj_def, Optimization.convexProj_eq_self_of_mem hC hx]

/-- `euclidProj C` is `1`-Lipschitz on `EuclideanSpace ℝ ι` for nonempty closed convex `C`. -/
theorem euclidProj_lipschitz {ι : Type*} [Fintype ι] {C : Set (EuclideanSpace ℝ ι)}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (euclidProj C x.ofLp)) := by
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (euclidProj C x.ofLp)) =
      Optimization.convexProj C := by
    ext x i
    rw [euclidProj_def]
  rw [hfun]
  exact Optimization.lipschitzWith_one_convexProj hCne hCcl hC

/-- Every point on the projected search path `projPath C x d β` belongs to `C`. -/
theorem projPath_mem {ι : Type*} [Fintype ι] {C : Set (EuclideanSpace ℝ ι)}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) (x d : ι → ℝ) (β : ℝ) :
    WithLp.toLp 2 (projPath C x d β) ∈ C := by
  rw [projPath_def]
  exact euclidProj_mem hCne hCcl hC (x + β • d)

/-- At step `β = 0`, `projPath C x d 0 = x` whenever `x ∈ C` and `C` is convex. -/
theorem projPath_zero_of_mem {ι : Type*} [Fintype ι] {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C) (d : ι → ℝ) :
    projPath C x d 0 = x := by
  rw [projPath_def, zero_smul, add_zero]
  exact euclidProj_eq_self_of_mem hC hx

/-- At step `β = 0`, `projDisp C x d 0 = 0` whenever `x ∈ C` and `C` is convex. -/
theorem projDisp_zero_of_mem {ι : Type*} [Fintype ι] {C : Set (EuclideanSpace ℝ ι)}
    (hC : Convex ℝ C) {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C) (d : ι → ℝ) :
    projDisp C x d 0 = 0 := by
  rw [projDisp_def, projPath_zero_of_mem hC hx d, sub_self]

end ProjectionProperties

section BatchScaleInvariance

/-- The correction-batch step scale `batchStepScale` is always nonnegative. -/
theorem batchStepScale_nonneg {ι μ : Type*} [Fintype ι] [Fintype μ] (A_S : Matrix μ ι ℝ)
    (r_S : μ → ℝ) (d : ι → ℝ) :
    0 ≤ batchStepScale A_S r_S d := by
  rw [batchStepScale_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- For the zero direction `d = 0`, `batchStepScale` vanishes. -/
@[simp]
theorem batchStepScale_zero_dir {ι μ : Type*} [Fintype ι] [Fintype μ] (A_S : Matrix μ ι ℝ)
    (r_S : μ → ℝ) :
    batchStepScale A_S r_S 0 = 0 := by
  rw [batchStepScale_def]
  simp

/-- Positive rescaling `d ↦ t • d` (`t > 0`) scales `batchStepScale` by `t⁻¹`. -/
theorem batchStepScale_smul_pos {ι μ : Type*} [Fintype ι] [Fintype μ] (A_S : Matrix μ ι ℝ)
    (r_S : μ → ℝ) (d : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    batchStepScale A_S r_S (t • d) = t⁻¹ * batchStepScale A_S r_S d := by
  rw [batchStepScale_def, batchStepScale_def]
  dsimp only
  rw [Matrix.mulVec_smul]
  set v : μ → ℝ := A_S *ᵥ d
  have hdot : (t • v) ⬝ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ v) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  rw [hdot]
  by_cases hv : v ⬝ᵥ v = 0
  · simp [hv]
  · have htv : t ^ 2 * (v ⬝ᵥ v) ≠ 0 := mul_ne_zero ht2 hv
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htv),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
      mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le), mul_zero]
    congr 1
    rw [dotProduct_smul, smul_eq_mul]
    field_simp [ht.ne', hv]

/-- Each candidate on `projPath` along `t • d` (`t > 0`) equals the corresponding candidate
along `d`. -/
theorem projPath_smul_pos_candidate {ι μ : Type*} [Fintype ι] [Fintype μ]
    (C : Set (EuclideanSpace ℝ ι)) (A_S : Matrix μ ι ℝ) (r_S : μ → ℝ) (x d : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    projPath C x (t • d) (batchStepScale A_S r_S (t • d) / (2 : ℝ) ^ k) =
      projPath C x d (batchStepScale A_S r_S d / (2 : ℝ) ^ k) := by
  rw [projPath_def, projPath_def, batchStepScale_smul_pos A_S r_S d ht, smul_smul]
  congr 2
  have hmul : t⁻¹ * batchStepScale A_S r_S d / (2 : ℝ) ^ k * t =
      batchStepScale A_S r_S d / (2 : ℝ) ^ k := by
    field_simp [ht.ne']
  rw [hmul]

/-- Positive rescaling `d ↦ t • d` (`t > 0`) leaves the image of `candidateGrid` under
`projPath` invariant. -/
theorem candidateGrid_image_smul_pos {ι μ : Type*} [Fintype ι] [Fintype μ]
    (C : Set (EuclideanSpace ℝ ι)) (A_S : Matrix μ ι ℝ) (r_S : μ → ℝ) (x d : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (J : ℕ) :
    (candidateGrid (batchStepScale A_S r_S (t • d)) J).image
        (fun β ↦ projPath C x (t • d) β) =
      (candidateGrid (batchStepScale A_S r_S d) J).image (fun β ↦ projPath C x d β) := by
  rw [candidateGrid_def, candidateGrid_def, Finset.image_insert, Finset.image_insert,
    Finset.image_image, Finset.image_image]
  congr 1
  · rw [projPath_def, projPath_def, zero_smul, zero_smul]
  · refine Finset.image_congr fun k _ ↦ ?_
    exact projPath_smul_pos_candidate C A_S r_S x d ht k

end BatchScaleInvariance

section LineSearchIdentities

private lemma dotProduct_mulVec_comm_aux {ι μ : Type*} [Fintype ι] [Fintype μ]
    (M : Matrix μ ι ℝ) (u : μ → ℝ) (v : ι → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exactLinearDecrease_sampledMatrix_aux {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (x s_β : ι → ℝ) :
    exactLinearDecrease (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x s_β =
      sampledLinearDecrease A b p C_batch x s_β := by
  rw [exactLinearDecrease_def, sampledLinearDecrease_def, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsp : 0 < (s_C : ℝ) * p (C_batch j) := mul_pos (Nat.cast_pos.mpr hs) (hp (C_batch j))
  have hsq : Real.sqrt ((s_C : ℝ) * p (C_batch j)) ^ 2 = (s_C : ℝ) * p (C_batch j) :=
    Real.sq_sqrt hsp.le
  have hmul : ∀ u : ι → ℝ, (sampledMatrix A p C_batch *ᵥ u) j =
      (A (C_batch j) ⬝ᵥ u) / Real.sqrt ((s_C : ℝ) * p (C_batch j)) := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, sampledMatrix_apply, div_eq_mul_inv]
    rw [show (∑ col, A (C_batch j) col * (Real.sqrt ((s_C : ℝ) * p (C_batch j)))⁻¹ * u col) =
        ∑ col, (A (C_batch j) col * u col) * (Real.sqrt ((s_C : ℝ) * p (C_batch j)))⁻¹ from
      Finset.sum_congr rfl fun col _ ↦ by ring, ← Finset.sum_mul]
  rw [Pi.sub_apply, sampledRhs_apply, hmul x, hmul s_β]
  have hs_ne : (s_C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  have hp_ne : p (C_batch j) ≠ 0 := (hp (C_batch j)).ne'
  calc
    (b (C_batch j) / Real.sqrt ((s_C : ℝ) * p (C_batch j)) -
        (A (C_batch j) ⬝ᵥ x) / Real.sqrt ((s_C : ℝ) * p (C_batch j))) *
      ((A (C_batch j) ⬝ᵥ s_β) / Real.sqrt ((s_C : ℝ) * p (C_batch j)))
      = ((b (C_batch j) - A (C_batch j) ⬝ᵥ x) * (A (C_batch j) ⬝ᵥ s_β)) /
          (Real.sqrt ((s_C : ℝ) * p (C_batch j)) ^ 2) := by ring
    _ = (s_C : ℝ)⁻¹ * ((b (C_batch j) - A (C_batch j) ⬝ᵥ x) *
          (A (C_batch j) ⬝ᵥ s_β) / p (C_batch j)) := by rw [hsq]; field_simp [hs_ne, hp_ne]

private lemma exactQuadTerm_sampledMatrix_aux {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (s_β : ι → ℝ) :
    exactQuadTerm (sampledMatrix A p C_batch) s_β = sampledQuadTerm A p C_batch s_β := by
  rw [exactQuadTerm_def, sampledQuadTerm_def, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsp : 0 < (s_C : ℝ) * p (C_batch j) := mul_pos (Nat.cast_pos.mpr hs) (hp (C_batch j))
  have hsq : Real.sqrt ((s_C : ℝ) * p (C_batch j)) ^ 2 = (s_C : ℝ) * p (C_batch j) :=
    Real.sq_sqrt hsp.le
  have hAs : (sampledMatrix A p C_batch *ᵥ s_β) j =
      (A (C_batch j) ⬝ᵥ s_β) / Real.sqrt ((s_C : ℝ) * p (C_batch j)) := by
    simp only [Matrix.mulVec, dotProduct, sampledMatrix_apply, div_eq_mul_inv]
    rw [show (∑ col, A (C_batch j) col * (Real.sqrt ((s_C : ℝ) * p (C_batch j)))⁻¹ * s_β col) =
        ∑ col, (A (C_batch j) col * s_β col) * (Real.sqrt ((s_C : ℝ) * p (C_batch j)))⁻¹ from
      Finset.sum_congr rfl fun col _ ↦ by ring, ← Finset.sum_mul]
  rw [hAs]
  have hs_ne : (s_C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  have hp_ne : p (C_batch j) ≠ 0 := (hp (C_batch j)).ne'
  calc
    (A (C_batch j) ⬝ᵥ s_β) / Real.sqrt ((s_C : ℝ) * p (C_batch j)) *
        ((A (C_batch j) ⬝ᵥ s_β) / Real.sqrt ((s_C : ℝ) * p (C_batch j)))
      = (A (C_batch j) ⬝ᵥ s_β) ^ 2 / (Real.sqrt ((s_C : ℝ) * p (C_batch j)) ^ 2) := by ring
    _ = (s_C : ℝ)⁻¹ * ((A (C_batch j) ⬝ᵥ s_β) ^ 2 / p (C_batch j)) := by
        rw [hsq]; field_simp [hs_ne, hp_ne]

/-- Exact least-squares objective change `F(x + s_β) - F(x) = -q_β + (1 / 2) * h_β`. -/
theorem lsqObj_sub_eq {ι μ : Type*} [Fintype ι] [Fintype μ] (A : Matrix μ ι ℝ) (b : μ → ℝ)
    (x s_β : ι → ℝ) :
    lsqObj A b (x + s_β) - lsqObj A b x =
      -exactLinearDecrease A b x s_β + (1 / 2 : ℝ) * exactQuadTerm A s_β := by
  rw [lsqObj_def, lsqObj_def, exactLinearDecrease_def, exactQuadTerm_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum1 : ∑ i : μ, ((A i ⬝ᵥ (x + s_β) - b i) ^ 2 - (A i ⬝ᵥ x - b i) ^ 2) =
      ∑ i : μ, (-2 * ((b i - A i ⬝ᵥ x) * (A i ⬝ᵥ s_β)) + (A i ⬝ᵥ s_β) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_add]; ring
  rw [hsum1, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have hterm1 : (1 / 2 : ℝ) * (-2 * ∑ i : μ, (b i - A i ⬝ᵥ x) * (A i ⬝ᵥ s_β)) =
      -∑ i : μ, (b i - A i ⬝ᵥ x) * (A i ⬝ᵥ s_β) := by ring
  rw [hterm1]
  simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, sq]

/-- Projected objective change `F(z_β) - F(x) = -q_β + (1 / 2) * h_β` along `projPath`. -/
theorem lsqObj_projPath_sub {ι μ : Type*} [Fintype ι] [Fintype μ] (A : Matrix μ ι ℝ)
    (b : μ → ℝ) (C : Set (EuclideanSpace ℝ ι)) (x d : ι → ℝ) (β : ℝ) :
    lsqObj A b (projPath C x d β) - lsqObj A b x =
      -exactLinearDecrease A b x (projDisp C x d β) +
        (1 / 2 : ℝ) * exactQuadTerm A (projDisp C x d β) := by
  have hadd : x + projDisp C x d β = projPath C x d β := by rw [projDisp_def, add_sub_cancel]
  simpa only [hadd] using lsqObj_sub_eq A b x (projDisp C x d β)

/-- Sampled least-squares objective change
`F̃_{C,p}(x + s_β) - F̃_{C,p}(x) = -q̂_{β,C} + (1 / 2) * ĥ_{β,C}`. -/
theorem sampled_lsqObj_sub_eq {ι μ : Type*} [Fintype ι] {s_C : ℕ} (hs : 0 < s_C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i) (C_batch : Fin s_C → μ)
    (x s_β : ι → ℝ) :
    lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) (x + s_β) -
        lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x =
      -sampledLinearDecrease A b p C_batch x s_β +
        (1 / 2 : ℝ) * sampledQuadTerm A p C_batch s_β := by
  rw [lsqObj_sub_eq, exactLinearDecrease_sampledMatrix_aux hs A b p hp C_batch x s_β,
    exactQuadTerm_sampledMatrix_aux hs A p hp C_batch s_β]

/-- Directional derivative identity `∇ F̃_{C,p}(x) ⬝ᵥ s_β = -q̂_{β,C}`. -/
theorem sampledGrad_dot_eq_neg_sampledLinearDecrease {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (x s_β : ι → ℝ) :
    ((sampledMatrix A p C_batch)ᵀ *ᵥ
        (sampledMatrix A p C_batch *ᵥ x - sampledRhs b p C_batch)) ⬝ᵥ s_β =
      -sampledLinearDecrease A b p C_batch x s_β := by
  rw [dotProduct_mulVec_comm_aux,
    ← exactLinearDecrease_sampledMatrix_aux hs A b p hp C_batch x s_β,
    exactLinearDecrease_def, ← neg_sub, neg_dotProduct]

/-- Equivalence between `armijoAccepted` on `(q̂, ĥ)` and the sampled gradient / objective
Armijo inequalities for `F̃_{C,p}`. -/
theorem armijoAccepted_iff_sampled_lsqObj {ι μ : Type*} [Fintype ι] {s_C : ℕ} (hs : 0 < s_C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i) (C_batch : Fin s_C → μ)
    (c_armijo : ℝ) (x s_β : ι → ℝ) :
    armijoAccepted c_armijo (sampledLinearDecrease A b p C_batch x s_β)
        (sampledQuadTerm A p C_batch s_β) ↔
      ((sampledMatrix A p C_batch)ᵀ *ᵥ
          (sampledMatrix A p C_batch *ᵥ x - sampledRhs b p C_batch)) ⬝ᵥ s_β < 0 ∧
        lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) (x + s_β) -
            lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x ≤
          c_armijo * (((sampledMatrix A p C_batch)ᵀ *ᵥ
            (sampledMatrix A p C_batch *ᵥ x - sampledRhs b p C_batch)) ⬝ᵥ s_β) := by
  rw [armijoAccepted_iff, sampledGrad_dot_eq_neg_sampledLinearDecrease hs A b p hp C_batch x s_β,
    sampled_lsqObj_sub_eq hs A b p hp C_batch x s_β]
  constructor
  · rintro ⟨hq, harm⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hg, harm⟩; exact ⟨by linarith, by linarith⟩

private lemma comp_eq_sum_indicator_aux {μ Ω : Type*} [Fintype μ] (g : μ → ℝ) (X : Ω → μ) :
    (fun ω ↦ g (X ω)) = fun ω ↦ ∑ i : μ, ({ω' | X ω' = i}).indicator (fun _ ↦ g i) ω := by
  ext ω
  rw [Finset.sum_eq_single (X ω)]
  · exact (Set.indicator_of_mem (show ω ∈ {ω' | X ω' = X ω} from rfl) (fun _ ↦ g (X ω))).symm
  · intro i _ hi; exact Set.indicator_of_notMem (Ne.symm hi) _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma integrable_comp_fintype_aux {μ Ω : Type*} [Finite μ] [MeasurableSpace μ]
    [MeasurableSingletonClass μ] [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsFiniteMeasure μ_prob] (g : μ → ℝ) {X : Ω → μ} (hX : Measurable X) :
    Integrable (fun ω ↦ g (X ω)) μ_prob := by
  have := Fintype.ofFinite μ
  rw [comp_eq_sum_indicator_aux g X]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    Integrable.indicator (integrable_const (g i)) (hX (MeasurableSet.singleton i))

private lemma integral_comp_fintype_aux {μ Ω : Type*} [Fintype μ] [MeasurableSpace μ]
    [MeasurableSingletonClass μ] [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsFiniteMeasure μ_prob] (g : μ → ℝ) {X : Ω → μ} (hX : Measurable X) :
    ∫ ω, g (X ω) ∂μ_prob = ∑ i : μ, μ_prob.real {ω | X ω = i} * g i := by
  rw [comp_eq_sum_indicator_aux g X, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSi : MeasurableSet {ω' | X ω' = i} := hX (MeasurableSet.singleton i)
    rw [integral_indicator_const (g i) hSi, smul_eq_mul]
  · intro i _
    exact Integrable.indicator (integrable_const (g i)) (hX (MeasurableSet.singleton i))

/-- Conditional unbiasedness of `sampledLinearDecrease` under i.i.d. sampling from `p`. -/
theorem integral_sampledLinearDecrease {ι μ Ω : Type*} [Fintype ι] [Fintype μ]
    [MeasurableSpace μ] [MeasurableSingletonClass μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {s_C : ℕ} (hs : 0 < s_C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i : μ, 0 < p i)
    (C_batch : Fin s_C → Ω → μ) (hC_meas : ∀ j : Fin s_C, Measurable (C_batch j))
    (hC_law : ∀ (j : Fin s_C) (i : μ), μ_prob.real {ω | C_batch j ω = i} = p i)
    (x s_β : ι → ℝ) :
    ∫ ω, sampledLinearDecrease A b p (fun j ↦ C_batch j ω) x s_β ∂μ_prob =
      exactLinearDecrease A b x s_β := by
  let g : μ → ℝ := fun i ↦ (b i - A i ⬝ᵥ x) * (A i ⬝ᵥ s_β) / p i
  have hfun : (fun ω ↦ sampledLinearDecrease A b p (fun j ↦ C_batch j ω) x s_β) =
      fun ω ↦ (s_C : ℝ)⁻¹ * ∑ j : Fin s_C, g (C_batch j ω) := by
    ext ω; rw [sampledLinearDecrease_def]
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun j _ ↦
    integrable_comp_fintype_aux g (hC_meas j))]
  have hsum : ∑ j : Fin s_C, ∫ ω, g (C_batch j ω) ∂μ_prob =
      ∑ _j : Fin s_C, exactLinearDecrease A b x s_β := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_comp_fintype_aux g (hC_meas j), exactLinearDecrease_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hC_law j i]; dsimp only [g]
    have hp_ne : p i ≠ 0 := (hp i).ne'; field_simp [hp_ne]; rfl
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hs_ne : (s_C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'; field_simp [hs_ne]

/-- Conditional unbiasedness of `sampledQuadTerm` under i.i.d. sampling from `p`. -/
theorem integral_sampledQuadTerm {ι μ Ω : Type*} [Fintype ι] [Fintype μ]
    [MeasurableSpace μ] [MeasurableSingletonClass μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {s_C : ℕ} (hs : 0 < s_C)
    (A : Matrix μ ι ℝ) (p : μ → ℝ) (hp : ∀ i : μ, 0 < p i)
    (C_batch : Fin s_C → Ω → μ) (hC_meas : ∀ j : Fin s_C, Measurable (C_batch j))
    (hC_law : ∀ (j : Fin s_C) (i : μ), μ_prob.real {ω | C_batch j ω = i} = p i)
    (s_β : ι → ℝ) :
    ∫ ω, sampledQuadTerm A p (fun j ↦ C_batch j ω) s_β ∂μ_prob =
      exactQuadTerm A s_β := by
  let g : μ → ℝ := fun i ↦ (A i ⬝ᵥ s_β) ^ 2 / p i
  have hfun : (fun ω ↦ sampledQuadTerm A p (fun j ↦ C_batch j ω) s_β) =
      fun ω ↦ (s_C : ℝ)⁻¹ * ∑ j : Fin s_C, g (C_batch j ω) := by
    ext ω; rw [sampledQuadTerm_def]
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun j _ ↦
    integrable_comp_fintype_aux g (hC_meas j))]
  have hsum : ∑ j : Fin s_C, ∫ ω, g (C_batch j ω) ∂μ_prob =
      ∑ _j : Fin s_C, exactQuadTerm A s_β := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_comp_fintype_aux g (hC_meas j), exactQuadTerm_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hC_law j i]; dsimp only [g]
    have hp_ne : p i ≠ 0 := (hp i).ne'; field_simp [hp_ne]; rfl
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hs_ne : (s_C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'; field_simp [hs_ne]

end LineSearchIdentities

section ProjectedCandidateDecrease

/-- Pointwise form of Proposition `prop:projected-candidate-decrease`: simultaneous one-sided
bounds and the confidence test imply strict decrease of the full objective. -/
theorem projected_candidate_decrease_pointwise {ι μ : Type*} [Fintype ι] [Fintype μ]
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (C : Set (EuclideanSpace ℝ ι)) (x d : ι → ℝ)
    (B_S : Finset ℝ) (q_hat ε_q h_hat ε_h : ℝ → ℝ)
    (hbounds : ∀ β ∈ B_S,
      exactLinearDecrease A b x (projDisp C x d β) ≥ q_hat β - ε_q β ∧
        exactQuadTerm A (projDisp C x d β) ≤ h_hat β + ε_h β)
    {β : ℝ} (hβ : β ∈ B_S)
    (htest : -q_hat β + ε_q β + (1 / 2 : ℝ) * (h_hat β + ε_h β) < 0) :
    lsqObj A b (projPath C x d β) < lsqObj A b x := by
  have ⟨hq, hh⟩ := hbounds β hβ
  have hsub := lsqObj_projPath_sub A b C x d β
  linarith

/-- Proposition `prop:projected-candidate-decrease`: if the simultaneous one-sided bounds hold
with conditional probability at least `1 - ρ`, then any candidate passing the confidence test
strictly decreases the full objective with the same conditional probability. -/
theorem projected_candidate_decrease {ι μ Ω : Type*} [Fintype ι] [Fintype μ]
    [MeasurableSpace Ω] {μ_cond : Measure Ω} [IsProbabilityMeasure μ_cond]
    (A : Matrix μ ι ℝ) (b : μ → ℝ) (C : Set (EuclideanSpace ℝ ι)) (x d : ι → ℝ)
    (B_S : Finset ℝ) (q_hat h_hat : Ω → ℝ → ℝ) (ε_q ε_h : ℝ → ℝ) (ρ : ℝ)
    (hprob : 1 - ρ ≤ μ_cond.real {ω | ∀ β ∈ B_S,
      exactLinearDecrease A b x (projDisp C x d β) ≥ q_hat ω β - ε_q β ∧
        exactQuadTerm A (projDisp C x d β) ≤ h_hat ω β + ε_h β}) :
    1 - ρ ≤ μ_cond.real {ω | ∀ β ∈ B_S,
      -q_hat ω β + ε_q β + (1 / 2 : ℝ) * (h_hat ω β + ε_h β) < 0 →
        lsqObj A b (projPath C x d β) < lsqObj A b x} := by
  refine hprob.trans (measureReal_mono ?_ (measure_ne_top μ_cond _))
  intro ω hω β hβ htest
  exact projected_candidate_decrease_pointwise A b C x d B_S (q_hat ω) ε_q (h_hat ω) ε_h
    hω hβ htest

end ProjectedCandidateDecrease

section Algorithm1

/-- Local subproblem solver choice at each level in Algorithm 1 (`alg:amls`): one gradient step
or `t` steps of zero-start LSQR. -/
inductive LocalSolver where
  | grad
  | lsqr (t : ℕ)
  deriving DecidableEq, Repr

private noncomputable def vecNorm {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ u)

private structure LsqrState (κ μ : Type*) where
  z : κ → ℝ
  u : μ → ℝ
  v : κ → ℝ
  w : κ → ℝ
  alpha : ℝ
  phiBar : ℝ
  rhoBar : ℝ

private noncomputable def lsqrInit {κ μ : Type*} [Fintype κ] [Fintype μ]
    (G : Matrix μ κ ℝ) (r : μ → ℝ) : LsqrState κ μ :=
  let beta1 := vecNorm r
  let u1 := if beta1 = 0 then 0 else beta1⁻¹ • r
  let gTu1 := Gᵀ *ᵥ u1
  let alpha1 := vecNorm gTu1
  let v1 := if alpha1 = 0 then 0 else alpha1⁻¹ • gTu1
  ⟨0, u1, v1, v1, alpha1, beta1, alpha1⟩

private noncomputable def lsqrNext {κ μ : Type*} [Fintype κ] [Fintype μ]
    (G : Matrix μ κ ℝ) (st : LsqrState κ μ) : LsqrState κ μ :=
  let uTilde := G *ᵥ st.v - st.alpha • st.u
  let betaNext := vecNorm uTilde
  let uNext := if betaNext = 0 then 0 else betaNext⁻¹ • uTilde
  let vTilde := Gᵀ *ᵥ uNext - betaNext • st.v
  let alphaNext := vecNorm vTilde
  let vNext := if alphaNext = 0 then 0 else alphaNext⁻¹ • vTilde
  let rho := Real.sqrt (st.rhoBar ^ 2 + betaNext ^ 2)
  let c := if rho = 0 then 1 else st.rhoBar / rho
  let s := if rho = 0 then 0 else betaNext / rho
  let thetaNext := s * alphaNext
  let rhoBarNext := -c * alphaNext
  let phi := c * st.phiBar
  let phiBarNext := s * st.phiBar
  let zNext := if rho = 0 then st.z else st.z + (phi / rho) • st.w
  let wNext := if rho = 0 then vNext else vNext - (thetaNext / rho) • st.w
  ⟨zNext, uNext, vNext, wNext, alphaNext, phiBarNext, rhoBarNext⟩

private noncomputable def lsqrLoop {κ μ : Type*} [Fintype κ] [Fintype μ]
    (G : Matrix μ κ ℝ) : ℕ → LsqrState κ μ → LsqrState κ μ
  | 0, st => st
  | t + 1, st => lsqrLoop G t (lsqrNext G st)

/-- `t`-step zero-start Golub–Kahan / LSQR approximation (Paige–Saunders 1982) for
`min_z ‖G z - r‖₂`. -/
noncomputable def lsqrSteps {κ μ : Type*} [Fintype κ] [Fintype μ] (G : Matrix μ κ ℝ)
    (r : μ → ℝ) (t : ℕ) : κ → ℝ :=
  (lsqrLoop G t (lsqrInit G r)).z

/-- Zero-start property of `lsqrSteps`: `0` steps yields `0`. -/
@[simp]
theorem lsqrSteps_zero {κ μ : Type*} [Fintype κ] [Fintype μ] (G : Matrix μ κ ℝ)
    (r : μ → ℝ) : lsqrSteps G r 0 = 0 := by rfl

/-- Local coarse-space correction vector `e` computed by `LocalSolver`. -/
noncomputable def localCoarseStep {κ μ : Type*} [Fintype κ] [Fintype μ]
    (solver : LocalSolver) (G : Matrix μ κ ℝ) (r : μ → ℝ) : κ → ℝ :=
  match solver with
  | .grad => Gᵀ *ᵥ r
  | .lsqr t => lsqrSteps G r t

theorem localCoarseStep_grad {κ μ : Type*} [Fintype κ] [Fintype μ] (G : Matrix μ κ ℝ)
    (r : μ → ℝ) : localCoarseStep .grad G r = Gᵀ *ᵥ r := by rfl

theorem localCoarseStep_lsqr {κ μ : Type*} [Fintype κ] [Fintype μ] (t : ℕ)
    (G : Matrix μ κ ℝ) (r : μ → ℝ) : localCoarseStep (.lsqr t) G r = lsqrSteps G r t := by rfl

/-- Fine-space prolongation direction `d = P *ᵥ e` produced by the local solver on correction
batch `(A_S, b_S)`. -/
noncomputable def localDirection {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (solver : LocalSolver) (A_S : Matrix μ ι ℝ) (P : Matrix ι κ ℝ) (b_S : μ → ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  P *ᵥ localCoarseStep solver (A_S * P) (b_S - A_S *ᵥ x)

theorem localDirection_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (solver : LocalSolver) (A_S : Matrix μ ι ℝ) (P : Matrix ι κ ℝ) (b_S : μ → ℝ)
    (x : ι → ℝ) :
    localDirection solver A_S P b_S x =
      P *ᵥ localCoarseStep solver (A_S * P) (b_S - A_S *ᵥ x) := by rfl

theorem localDirection_eq_range {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (solver : LocalSolver) (A_S : Matrix μ ι ℝ) (P : Matrix ι κ ℝ) (b_S : μ → ℝ)
    (x : ι → ℝ) :
    ∃ e : κ → ℝ, localDirection solver A_S P b_S x = P *ᵥ e :=
  ⟨localCoarseStep solver (A_S * P) (b_S - A_S *ᵥ x), localDirection_def solver A_S P b_S x⟩

private noncomputable def projectedArmijoFrom {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ)
    (c_armijo : ℝ) (x d : ι → ℝ) (alpha : ℝ) : ℕ → ℕ → ι → ℝ
  | _, 0 => x
  | kStart, rem + 1 =>
    let β := alpha / (2 : ℝ) ^ kStart
    let s := projDisp C x d β
    let cond := armijoAccepted c_armijo (sampledLinearDecrease A b p C_batch x s)
      (sampledQuadTerm A p C_batch s)
    @ite (ι → ℝ) cond (Classical.propDecidable cond) (projPath C x d β)
      (projectedArmijoFrom C A b p C_batch c_armijo x d alpha (kStart + 1) rem)

/-- Projected Armijo backtracking step testing `β = ᾱ / 2 ^ k` for `k = 0, ..., J` in order
and returning the first accepted `projPath C x d β`, or `x` if none passes. -/
noncomputable def projectedArmijoStep {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ)
    (c_armijo : ℝ) (x d : ι → ℝ) (alpha : ℝ) (J : ℕ) : ι → ℝ :=
  projectedArmijoFrom C A b p C_batch c_armijo x d alpha 0 (J + 1)

private lemma projectedArmijoStep_eq_aux {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ)
    (c_armijo : ℝ) (x d : ι → ℝ) (alpha : ℝ) (J : ℕ) :
    projectedArmijoStep C A b p C_batch c_armijo x d alpha J =
      projectedArmijoFrom C A b p C_batch c_armijo x d alpha 0 (J + 1) := by rfl

/-- Single level update of Algorithm 1 (`alg:amls`) at prolongation `P`, correction batch
`S_batch`, and line-search batch `C_batch`. -/
noncomputable def amlsLevelStep {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    {s_S s_C : ℕ} (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ)
    (P : Matrix ι κ ℝ) (S_batch : Fin s_S → μ) (C_batch : Fin s_C → μ)
    (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) (x : ι → ℝ) : ι → ℝ :=
  let A_S := sampledMatrix A p S_batch
  let b_S := sampledRhs b p S_batch
  let d := localDirection solver A_S P b_S x
  let r_S := b_S - A_S *ᵥ x
  projectedArmijoStep C A b p C_batch c_armijo x d (batchStepScale A_S r_S d) J

theorem amlsLevelStep_def {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    {s_S s_C : ℕ} (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ)
    (P : Matrix ι κ ℝ) (S_batch : Fin s_S → μ) (C_batch : Fin s_C → μ)
    (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) (x : ι → ℝ) :
    amlsLevelStep C A b p P S_batch C_batch solver c_armijo J x =
      let A_S := sampledMatrix A p S_batch
      let b_S := sampledRhs b p S_batch
      let d := localDirection solver A_S P b_S x
      let r_S := b_S - A_S *ᵥ x
      projectedArmijoStep C A b p C_batch c_armijo x d (batchStepScale A_S r_S d) J := by rfl

private noncomputable def amlsSweepAux {ι μ : Type*} [Fintype ι]
    {L s_S s_C : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ)
    (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ) (S_batches : Fin L → Fin s_S → μ)
    (C_batches : Fin L → Fin s_C → μ) (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) :
    ∀ n : ℕ, n ≤ L → (ι → ℝ) → (ι → ℝ)
  | 0, _, x => x
  | n + 1, hn, x =>
    let ℓ : Fin L := ⟨n, hn⟩
    let x' := amlsLevelStep C A b p (P ℓ) (S_batches ℓ) (C_batches ℓ) solver c_armijo J x
    amlsSweepAux C A b p P S_batches C_batches solver c_armijo J n (Nat.le_of_succ_le hn) x'

/-- One coarse-to-fine sweep visiting levels `L - 1, ..., 0` (`L, ..., 1` in 1-based
indexing). -/
noncomputable def amlsSweep {ι μ : Type*} [Fintype ι]
    {L s_S s_C : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ)
    (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ) (S_batches : Fin L → Fin s_S → μ)
    (C_batches : Fin L → Fin s_C → μ) (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ)
    (x : ι → ℝ) : ι → ℝ :=
  amlsSweepAux C A b p P S_batches C_batches solver c_armijo J L le_rfl x

private noncomputable def amlsRunAux {ι μ : Type*} [Fintype ι]
    {L s_S s_C K : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ)
    (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ) (S_batches : Fin K → Fin L → Fin s_S → μ)
    (C_batches : Fin K → Fin L → Fin s_C → μ) (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) :
    ∀ k : ℕ, k ≤ K → (ι → ℝ) → (ι → ℝ)
  | 0, _, x => x
  | k + 1, hk, x =>
    let xPrev := amlsRunAux C A b p P S_batches C_batches solver c_armijo J k
      (Nat.le_of_succ_le hk) x
    let kIdx : Fin K := ⟨k, hk⟩
    amlsSweep C A b p P (S_batches kIdx) (C_batches kIdx) solver c_armijo J xPrev

/-- Complete Algorithm 1 (`alg:amls`): projects `x0` onto `C` and executes `K` coarse-to-fine
sweeps. -/
noncomputable def amlsRun {ι μ : Type*} [Fintype ι]
    {L s_S s_C K : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    (C : Set (EuclideanSpace ℝ ι)) (A : Matrix μ ι ℝ) (b p : μ → ℝ)
    (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ) (S_batches : Fin K → Fin L → Fin s_S → μ)
    (C_batches : Fin K → Fin L → Fin s_C → μ) (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ)
    (x0 : ι → ℝ) : ι → ℝ :=
  amlsRunAux C A b p P S_batches C_batches solver c_armijo J K le_rfl (euclidProj C x0)

private lemma projectedArmijoFrom_mem {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ) (c_armijo : ℝ)
    {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C) (d : ι → ℝ) (alpha : ℝ) (kStart rem : ℕ) :
    WithLp.toLp 2
      (projectedArmijoFrom C A b p C_batch c_armijo x d alpha kStart rem) ∈ C := by
  induction rem generalizing kStart with
  | zero => exact hx
  | succ rem ih =>
    rw [projectedArmijoFrom]
    split_ifs
    · exact projPath_mem hCne hCcl hC x d (alpha / (2 : ℝ) ^ kStart)
    · exact ih (kStart + 1)

/-- Feasibility invariance of `projectedArmijoStep` in nonempty closed convex `C`. -/
theorem projectedArmijoStep_mem {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ) (c_armijo : ℝ)
    {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C) (d : ι → ℝ) (alpha : ℝ) (J : ℕ) :
    WithLp.toLp 2 (projectedArmijoStep C A b p C_batch c_armijo x d alpha J) ∈ C := by
  rw [projectedArmijoStep_eq_aux]
  exact projectedArmijoFrom_mem hCne hCcl hC A b p C_batch c_armijo hx d alpha 0 (J + 1)

/-- Feasibility invariance of `amlsLevelStep` in nonempty closed convex `C`. -/
theorem amlsLevelStep_mem {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    {s_S s_C : ℕ} {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hC : Convex ℝ C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (P : Matrix ι κ ℝ)
    (S_batch : Fin s_S → μ) (C_batch : Fin s_C → μ) (solver : LocalSolver) (c_armijo : ℝ)
    (J : ℕ) {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C) :
    WithLp.toLp 2 (amlsLevelStep C A b p P S_batch C_batch solver c_armijo J x) ∈ C := by
  rw [amlsLevelStep_def]
  exact projectedArmijoStep_mem hCne hCcl hC A b p C_batch c_armijo hx _ _ J

private lemma amlsSweepAux_mem {ι μ : Type*} [Fintype ι]
    {L s_S s_C : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ)
    (S_batches : Fin L → Fin s_S → μ) (C_batches : Fin L → Fin s_C → μ)
    (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) :
    ∀ (n : ℕ) (hn : n ≤ L) {x : ι → ℝ}, WithLp.toLp 2 x ∈ C →
      WithLp.toLp 2
        (amlsSweepAux C A b p P S_batches C_batches solver c_armijo J n hn x) ∈ C
  | 0, _, _, hx => hx
  | n + 1, hn, x, hx => by
    rw [amlsSweepAux]
    exact amlsSweepAux_mem hCne hCcl hC A b p P S_batches C_batches solver c_armijo J n
      (Nat.le_of_succ_le hn)
      (amlsLevelStep_mem hCne hCcl hC A b p (P ⟨n, hn⟩) (S_batches ⟨n, hn⟩)
        (C_batches ⟨n, hn⟩) solver c_armijo J hx)

/-- Feasibility invariance of `amlsSweep` in nonempty closed convex `C`. -/
theorem amlsSweep_mem {ι μ : Type*} [Fintype ι]
    {L s_S s_C : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ)
    (S_batches : Fin L → Fin s_S → μ) (C_batches : Fin L → Fin s_C → μ)
    (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) {x : ι → ℝ}
    (hx : WithLp.toLp 2 x ∈ C) :
    WithLp.toLp 2 (amlsSweep C A b p P S_batches C_batches solver c_armijo J x) ∈ C :=
  amlsSweepAux_mem hCne hCcl hC A b p P S_batches C_batches solver c_armijo J L le_rfl hx

private lemma amlsRunAux_mem {ι μ : Type*} [Fintype ι]
    {L s_S s_C K : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ)
    (S_batches : Fin K → Fin L → Fin s_S → μ) (C_batches : Fin K → Fin L → Fin s_C → μ)
    (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ K) {x : ι → ℝ}, WithLp.toLp 2 x ∈ C →
      WithLp.toLp 2
        (amlsRunAux C A b p P S_batches C_batches solver c_armijo J k hk x) ∈ C
  | 0, _, _, hx => hx
  | k + 1, hk, x, hx => by
    rw [amlsRunAux]
    exact amlsSweep_mem hCne hCcl hC A b p P (S_batches ⟨k, hk⟩) (C_batches ⟨k, hk⟩) solver
      c_armijo J (amlsRunAux_mem hCne hCcl hC A b p P S_batches C_batches solver c_armijo J k
        (Nat.le_of_succ_le hk) hx)

/-- Feasibility invariance of `amlsRun`: for any initial point `x0` and nonempty closed convex
`C`, the output of `amlsRun` lies in `C`. -/
theorem amlsRun_mem {ι μ : Type*} [Fintype ι]
    {L s_S s_C K : ℕ} {κ : Fin L → Type*} [∀ ℓ, Fintype (κ ℓ)]
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (P : ∀ ℓ : Fin L, Matrix ι (κ ℓ) ℝ)
    (S_batches : Fin K → Fin L → Fin s_S → μ) (C_batches : Fin K → Fin L → Fin s_C → μ)
    (solver : LocalSolver) (c_armijo : ℝ) (J : ℕ) (x0 : ι → ℝ) :
    WithLp.toLp 2 (amlsRun C A b p P S_batches C_batches solver c_armijo J x0) ∈ C :=
  amlsRunAux_mem hCne hCcl hC A b p P S_batches C_batches solver c_armijo J K le_rfl
    (euclidProj_mem hCne hCcl hC x0)

private lemma armijoAccepted_lsqObj_lt {ι μ : Type*} [Fintype ι] {s_C : ℕ} (hs : 0 < s_C)
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i) (C_batch : Fin s_C → μ)
    (C : Set (EuclideanSpace ℝ ι)) {c_armijo : ℝ} (hc_pos : 0 < c_armijo)
    (x d : ι → ℝ) (β : ℝ)
    (hacc : armijoAccepted c_armijo
      (sampledLinearDecrease A b p C_batch x (projDisp C x d β))
      (sampledQuadTerm A p C_batch (projDisp C x d β))) :
    lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) (projPath C x d β) <
      lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x := by
  have hiff := (armijoAccepted_iff_sampled_lsqObj hs A b p hp C_batch c_armijo x
    (projDisp C x d β)).mp hacc
  have hadd : x + projDisp C x d β = projPath C x d β := by rw [projDisp_def, add_sub_cancel]
  rw [hadd] at hiff
  have hmul := mul_neg_of_pos_of_neg hc_pos hiff.1
  linarith [hiff.2]

private lemma projectedArmijoFrom_sampled_descent {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (C : Set (EuclideanSpace ℝ ι)) {c_armijo : ℝ}
    (hc_pos : 0 < c_armijo) (x d : ι → ℝ) (alpha : ℝ) (kStart rem : ℕ) :
    lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch)
        (projectedArmijoFrom C A b p C_batch c_armijo x d alpha kStart rem) ≤
      lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x := by
  induction rem generalizing kStart with
  | zero => exact le_rfl
  | succ rem ih =>
    rw [projectedArmijoFrom]; split_ifs with hacc
    · exact (armijoAccepted_lsqObj_lt hs A b p hp C_batch C hc_pos x d
        (alpha / (2 : ℝ) ^ kStart) hacc).le
    · exact ih (kStart + 1)

private lemma projectedArmijoFrom_sampled_strict_descent {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (C : Set (EuclideanSpace ℝ ι)) {c_armijo : ℝ}
    (hc_pos : 0 < c_armijo) (x d : ι → ℝ) (alpha : ℝ) (kStart rem : ℕ)
    (hex : ∃ k, kStart ≤ k ∧ k < kStart + rem ∧ armijoAccepted c_armijo
      (sampledLinearDecrease A b p C_batch x (projDisp C x d (alpha / (2 : ℝ) ^ k)))
      (sampledQuadTerm A p C_batch (projDisp C x d (alpha / (2 : ℝ) ^ k)))) :
    lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch)
        (projectedArmijoFrom C A b p C_batch c_armijo x d alpha kStart rem) <
      lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x := by
  induction rem generalizing kStart with
  | zero => rcases hex with ⟨k, hk1, hk2, _⟩; omega
  | succ rem ih =>
    rw [projectedArmijoFrom]; split_ifs with hacc
    · exact armijoAccepted_lsqObj_lt hs A b p hp C_batch C hc_pos x d
        (alpha / (2 : ℝ) ^ kStart) hacc
    · apply ih (kStart + 1)
      rcases hex with ⟨k, hk1, hk2, hkacc⟩
      have hk_ne : k ≠ kStart := fun heq ↦ hacc (heq ▸ hkacc)
      exact ⟨k, by omega, by omega, hkacc⟩

/-- Monotone descent of the line-search sampled objective under `projectedArmijoStep`. -/
theorem projectedArmijoStep_sampled_descent {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (C : Set (EuclideanSpace ℝ ι)) {c_armijo : ℝ}
    (hc : c_armijo ∈ Set.Ioo 0 1) (x d : ι → ℝ) (alpha : ℝ) (J : ℕ) :
    lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch)
        (projectedArmijoStep C A b p C_batch c_armijo x d alpha J) ≤
      lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x := by
  rw [projectedArmijoStep_eq_aux]
  exact projectedArmijoFrom_sampled_descent hs A b p hp C_batch C hc.1 x d alpha 0 (J + 1)

/-- Strict descent of the line-search sampled objective whenever at least one candidate `k ≤ J`
satisfies `armijoAccepted`. -/
theorem projectedArmijoStep_sampled_strict_descent {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (hs : 0 < s_C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (hp : ∀ i, 0 < p i)
    (C_batch : Fin s_C → μ) (C : Set (EuclideanSpace ℝ ι)) {c_armijo : ℝ}
    (hc : c_armijo ∈ Set.Ioo 0 1) (x d : ι → ℝ) (alpha : ℝ) (J : ℕ)
    (hex : ∃ k ≤ J, armijoAccepted c_armijo
      (sampledLinearDecrease A b p C_batch x (projDisp C x d (alpha / (2 : ℝ) ^ k)))
      (sampledQuadTerm A p C_batch (projDisp C x d (alpha / (2 : ℝ) ^ k)))) :
    lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch)
        (projectedArmijoStep C A b p C_batch c_armijo x d alpha J) <
      lsqObj (sampledMatrix A p C_batch) (sampledRhs b p C_batch) x := by
  rw [projectedArmijoStep_eq_aux]
  rcases hex with ⟨k, hk, hkacc⟩
  exact projectedArmijoFrom_sampled_strict_descent hs A b p hp C_batch C hc.1 x d alpha 0 (J + 1)
    ⟨k, Nat.zero_le k, by omega, hkacc⟩

private lemma projectedArmijoFrom_eq_self_of_alpha_zero {ι μ : Type*} [Fintype ι] {s_C : ℕ}
    (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ) (c_armijo : ℝ)
    {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C) {x : ι → ℝ} (hx : WithLp.toLp 2 x ∈ C)
    (d : ι → ℝ) (kStart rem : ℕ) :
    projectedArmijoFrom C A b p C_batch c_armijo x d 0 kStart rem = x := by
  induction rem generalizing kStart with
  | zero => rfl
  | succ rem ih =>
    rw [projectedArmijoFrom]
    rw [zero_div, projDisp_zero_of_mem hC hx d]
    have hq : sampledLinearDecrease A b p C_batch x 0 = 0 := by
      rw [sampledLinearDecrease_def]; simp
    simp only [hq, armijoAccepted_iff]
    split_ifs with h
    · exact absurd h.1 (lt_irrefl 0)
    · exact ih (kStart + 1)

/-- Degenerate directions (`d = 0` or `A_S *ᵥ d = 0`) leave the iterate unchanged under
`projectedArmijoStep` with `ᾱ_S = batchStepScale A_S r_S d`. -/
theorem projectedArmijoStep_eq_self_of_degenerate {ι μ : Type*} [Fintype ι] [Fintype μ]
    {s_C : ℕ} {C : Set (EuclideanSpace ℝ ι)} (hC : Convex ℝ C) {x : ι → ℝ}
    (hx : WithLp.toLp 2 x ∈ C) (A : Matrix μ ι ℝ) (b p : μ → ℝ) (C_batch : Fin s_C → μ)
    (c_armijo : ℝ) (A_S : Matrix μ ι ℝ) (r_S : μ → ℝ) (d : ι → ℝ) (J : ℕ)
    (hdeg : d = 0 ∨ A_S *ᵥ d = 0) :
    projectedArmijoStep C A b p C_batch c_armijo x d (batchStepScale A_S r_S d) J = x := by
  have halpha : batchStepScale A_S r_S d = 0 := by
    rcases hdeg with rfl | hAd
    · exact batchStepScale_zero_dir A_S r_S
    · rw [batchStepScale_def]; simp [hAd]
  rw [projectedArmijoStep_eq_aux, halpha]
  exact projectedArmijoFrom_eq_self_of_alpha_zero A b p C_batch c_armijo hC hx d 0 (J + 1)

/-- Non-vacuity witness for `amlsRun` on `Fin 2` with nonnegative orthant constraint
`C = {x | ∀ i, 0 ≤ x i}`, establishing nontrivial update (`x_out ≠ x_in`), feasibility in `C`,
and strict decrease of `lsqObj`. -/
theorem amlsRun_nontrivial_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, 0 ≤ x i}
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let P : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let S_batches : Fin 1 → Fin 1 → Fin 2 → Fin 2 := fun _ _ j ↦ j
    let C_batches : Fin 1 → Fin 1 → Fin 2 → Fin 2 := fun _ _ j ↦ j
    let x0 : Fin 2 → ℝ := fun _ ↦ 0
    let xOut := amlsRun C A b p P S_batches C_batches .grad (1 / 2) 1 x0
    xOut ≠ x0 ∧ WithLp.toLp 2 xOut ∈ C ∧ lsqObj A b xOut < lsqObj A b x0 := by
  intro C A b p P S_batches C_batches x0 xOut
  have hx0_mem : WithLp.toLp 2 x0 ∈ C := fun _ ↦ le_rfl
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hproj0 : euclidProj C x0 = x0 := euclidProj_eq_self_of_mem hC_conv hx0_mem
  have hA_samp : sampledMatrix A p (fun j : Fin 2 ↦ j) = 1 := by
    ext j col; rw [sampledMatrix_apply]
    have hsp : ((2 : ℕ) : ℝ) * p j = 1 := by simp [p]
    rw [hsp, Real.sqrt_one, div_one]
  have hb_samp : sampledRhs b p (fun j : Fin 2 ↦ j) = b := by
    ext j; rw [sampledRhs_apply]
    have hsp : ((2 : ℕ) : ℝ) * p j = 1 := by simp [p]
    rw [hsp, Real.sqrt_one, div_one]
  have hd : localDirection .grad (sampledMatrix A p (fun j : Fin 2 ↦ j))
      (P 0) (sampledRhs b p (fun j : Fin 2 ↦ j)) x0 = b := by
    rw [localDirection_def, localCoarseStep_grad, hA_samp, hb_samp]
    ext i; simp [P, x0, b]
  have hr : sampledRhs b p (fun j : Fin 2 ↦ j) -
      sampledMatrix A p (fun j : Fin 2 ↦ j) *ᵥ x0 = b := by
    rw [hA_samp, hb_samp]; ext i; simp [x0, b]
  have halpha : batchStepScale (sampledMatrix A p (fun j : Fin 2 ↦ j))
      (sampledRhs b p (fun j : Fin 2 ↦ j) -
        sampledMatrix A p (fun j : Fin 2 ↦ j) *ᵥ x0) b = 1 := by
    rw [hr, hA_samp, batchStepScale_def]; dsimp only
    have hv : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b = b := Matrix.one_mulVec b
    have hbb : b ⬝ᵥ b = (2 : ℝ) := by simp [b, dotProduct]
    rw [hv, hbb]; norm_num
  have hb_mem : WithLp.toLp 2 b ∈ C := fun _ ↦ zero_le_one
  have hz1 : projPath C x0 b (1 / (2 : ℝ) ^ 0) = b := by
    rw [projPath_def, pow_zero, div_one, one_smul]
    rw [show x0 + b = b from funext fun _ ↦ by simp [x0, b]]
    exact euclidProj_eq_self_of_mem hC_conv hb_mem
  have hs1 : projDisp C x0 b (1 / (2 : ℝ) ^ 0) = b := by
    rw [projDisp_def, hz1]; ext i; simp [x0, b]
  have hq : sampledLinearDecrease A b p (fun j : Fin 2 ↦ j) x0 b = 2 := by
    rw [sampledLinearDecrease_def]; simp [A, b, p, x0, dotProduct, Fin.sum_univ_two]; norm_num
  have hh : sampledQuadTerm A p (fun j : Fin 2 ↦ j) b = 2 := by
    rw [sampledQuadTerm_def]; simp [A, b, p, dotProduct, Fin.sum_univ_two]; norm_num
  have hacc : armijoAccepted (1 / 2)
      (sampledLinearDecrease A b p (fun j : Fin 2 ↦ j) x0 (projDisp C x0 b (1 / (2 : ℝ) ^ 0)))
      (sampledQuadTerm A p (fun j : Fin 2 ↦ j) (projDisp C x0 b (1 / (2 : ℝ) ^ 0))) := by
    rw [hs1, hq, hh, armijoAccepted_iff]; norm_num
  have hxOut : xOut = b := by
    dsimp only [xOut]
    rw [amlsRun, amlsRunAux, amlsRunAux, hproj0, amlsSweep, amlsSweepAux, amlsSweepAux,
      amlsLevelStep_def]
    dsimp only [S_batches, C_batches]
    rw [hd, halpha, projectedArmijoStep_eq_aux, projectedArmijoFrom.eq_2]
    split_ifs with h
    · exact hz1
    · exact absurd hacc h
  rw [hxOut]
  refine ⟨fun heq ↦ ?_, hb_mem, ?_⟩
  · have h0 := congr_fun heq 0; simp [b, x0] at h0
  · rw [lsqObj_def, lsqObj_def]; simp [A, b, x0, dotProduct, Fin.sum_univ_two]

end Algorithm1

end Papers.arxiv_2611_12667
