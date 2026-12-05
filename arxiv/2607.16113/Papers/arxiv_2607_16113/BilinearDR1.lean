module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16113.Defs
public import Papers.arxiv_2607_16113.PlancherelChangeOfVars
public import Papers.arxiv_2607_16113.Whitney

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bilinear Restriction Estimates for the (D) + (R₁) Cases

Formalization of Section 4 (`\label{DR1}`, Proposition `\label{bilinearDR1}`) of Jennifer Duncan
and Ana Vargas, *Sharp $L^4$ restriction estimates for surfaces of codimension two in
$\mathbb{R}^5$* (`arXiv:2607.16113v1`).

## Main declarations

* `Papers.«arxiv-2607.16113».quadExtensionOp_eq_of_support_subset`: shrinking `quadExtensionOp`
  integration domains to the support.
* `Papers.«arxiv-2607.16113».dyadicBox_eq_split_zero`,
  `Papers.«arxiv-2607.16113».dyadicBox_eq_split_two`,
  `Papers.«arxiv-2607.16113».isBounded_dyadicBox`: splitting a 3D dyadic box along coordinate `0`
  or `2`.
* `Papers.«arxiv-2607.16113».hasFDerivAt_quadForm`,
  `Papers.«arxiv-2607.16113».fderiv_quadForm_apply`,
  `Papers.«arxiv-2607.16113».fderiv_quadForm_single`,
  `Papers.«arxiv-2607.16113».fderiv_quadForm_sub_single`: Fréchet derivative of `quadForm A` for
  symmetric `A`.
* `Papers.«arxiv-2607.16113».bilinearDR1_part1`: `L²` bilinear restriction estimate with exponent
  `(j + k + ℓ) / 4` for `(ξ₁ ξ₂, ξ₁² ± ξ₃²)`.
* `Papers.«arxiv-2607.16113».bilinearDR1_part2`: `L²` bilinear restriction estimate with exponent
  `(j + k + ℓ) / 3` for `(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)`.

## Source correspondence

From `L4-estimates_archiv_submission.tex`:
* Proposition `\ref{bilinearDR1}` (1) (L829–832): `Papers.«arxiv-2607.16113».bilinearDR1_part1`.
* Proposition `\ref{bilinearDR1}` (2) (L833–836): `Papers.«arxiv-2607.16113».bilinearDR1_part2`.

## Formalization notes

* **L846–848 (`bilinearDR1_part2`, freezing `η₃`)**: The text notes that `Φ_{3, η₃}` is only
  injective away from `Z₃ = {(ξ; η₁, η₂) : (ξ₁ - η₁)(ξ₃ - η₃) = 2|ξ₂ - η₂|²}`, then freezes `η₃`
  only when `2k + 100 < j + ℓ`. On that regime, dyadic separation forces
  `2(ξ₂ - η₂)² - (ξ₁ - η₁)(ξ₃ - η₃) ≥ 2^{-2k} > 0` everywhere on `τ × I₁ × I₂`, so `τ × I₁ × I₂`
  is disjoint from `Z₃` and `Φ_{3, η₃}` is globally injective there without excision.
-/

@[expose] public section

open Complex Matrix MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_16113

noncomputable section

section Helpers

private lemma quadExtensionOp_eq_oscExtOp' (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K f x = oscExtOp (quadForm A) (quadForm B) K f x := by
  rw [quadExtensionOp_def, oscExtOp_def]
  congr 1 with ξ
  rw [inner_quadSurfaceMap]

/-- Shrinking the domain of `quadExtensionOp A B` when `Function.support f ⊆ K ⊆ K'`. -/
theorem quadExtensionOp_eq_of_support_subset (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {K K' : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hKK' : K ⊆ K') (hsupp : Function.support f ⊆ K) (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K' f x = quadExtensionOp A B K f x := by
  have h0 {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : K ⊆ S) :
      quadExtensionOp A B S f x =
        ∫ ξ, Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ)) * f ξ := by
    rw [quadExtensionOp_def]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      simp [Function.notMem_support.1 fun h ↦ hξ (hS (hsupp h))]
  rw [h0 hKK', h0 Subset.rfl]

/-- Every 3D dyadic box is bounded. -/
theorem isBounded_dyadicBox (j k ℓ m₁ m₂ m₃ : ℕ) :
    Bornology.IsBounded (dyadicBox j k ℓ m₁ m₂ m₃) := by
  let B : ℝ := ((m₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j +
    ((m₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k + ((m₃ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ ℓ
  have hBdef : B = ((m₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j +
      ((m₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k + ((m₃ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ ℓ := rfl
  refine isBounded_iff_forall_norm_le.2 ⟨2 * B, fun ξ hξ ↦ ?_⟩
  rw [mem_dyadicBox, mem_dyadicIco, mem_dyadicIco, mem_dyadicIco] at hξ
  have ha : 0 ≤ ((m₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j := by positivity
  have hb : 0 ≤ ((m₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by positivity
  have hc : 0 ≤ ((m₃ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ ℓ := by positivity
  have h0 : 0 ≤ ξ 0 ∧ ξ 0 ≤ B := ⟨le_trans (by positivity) hξ.1.1, by linarith [hξ.1.2]⟩
  have h1 : 0 ≤ ξ 1 ∧ ξ 1 ≤ B := ⟨le_trans (by positivity) hξ.2.1.1, by linarith [hξ.2.1.2]⟩
  have h2 : 0 ≤ ξ 2 ∧ ξ 2 ≤ B := ⟨le_trans (by positivity) hξ.2.2.1, by linarith [hξ.2.2.2]⟩
  have hB : 0 ≤ B := le_trans h0.1 h0.2
  rw [← sq_le_sq₀ (norm_nonneg ξ) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Splitting `dyadicBox j k ℓ n₁ n₂ n₃` along coordinate `0`. -/
theorem dyadicBox_eq_split_zero (j k ℓ n₁ n₂ n₃ : ℕ) :
    dyadicBox j k ℓ n₁ n₂ n₃ =
      {η : EuclideanSpace ℝ (Fin 3) | η 0 ∈ dyadicIco j n₁ ∧
        dropCoord 0 η ∈ {y : EuclideanSpace ℝ (Fin 2) |
          y 0 ∈ dyadicIco k n₂ ∧ y 1 ∈ dyadicIco ℓ n₃}} := by
  ext η
  simp only [mem_dyadicBox, mem_ofPred_eq, dropCoord_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Splitting `dyadicBox j k ℓ n₁ n₂ n₃` along coordinate `2`. -/
theorem dyadicBox_eq_split_two (j k ℓ n₁ n₂ n₃ : ℕ) :
    dyadicBox j k ℓ n₁ n₂ n₃ =
      {η : EuclideanSpace ℝ (Fin 3) | η 2 ∈ dyadicIco ℓ n₃ ∧
        dropCoord 2 η ∈ {y : EuclideanSpace ℝ (Fin 2) |
          y 0 ∈ dyadicIco j n₁ ∧ y 1 ∈ dyadicIco k n₂}} := by
  ext η
  simp only [mem_dyadicBox, mem_ofPred_eq, dropCoord_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

private lemma measurableSet_dyadicRect2 (a b m₁ m₂ : ℕ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco a m₁ ∧ y 1 ∈ dyadicIco b m₂} :=
  ((measurableSet_dyadicIco a m₁).preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    ((measurableSet_dyadicIco b m₂).preimage (EuclideanSpace.proj 1).continuous.measurable)

private lemma isBounded_dyadicRect2 (a b m₁ m₂ : ℕ) :
    Bornology.IsBounded
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco a m₁ ∧ y 1 ∈ dyadicIco b m₂} := by
  let B : ℝ := ((m₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ a + ((m₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ b
  have hBdef : B = ((m₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ a + ((m₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ b := rfl
  refine isBounded_iff_forall_norm_le.2 ⟨2 * B, fun y hy ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_dyadicIco] at hy
  have ha : 0 ≤ ((m₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ a := by positivity
  have hb : 0 ≤ ((m₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ b := by positivity
  have h0 : 0 ≤ y 0 ∧ y 0 ≤ B := ⟨le_trans (by positivity) hy.1.1, by linarith [hy.1.2]⟩
  have h1 : 0 ≤ y 1 ∧ y 1 ≤ B := ⟨le_trans (by positivity) hy.2.1, by linarith [hy.2.2]⟩
  have hB : 0 ≤ B := le_trans h0.1 h0.2
  rw [← sq_le_sq₀ (norm_nonneg y) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Fréchet derivative of `quadForm A` for a symmetric `3 × 3` real matrix `A`. -/
theorem hasFDerivAt_quadForm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (quadForm A) ((2 : ℝ) • innerSL ℝ (WithLp.toLp 2 (A *ᵥ ξ.ofLp))) ξ := by
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
        map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hfun : quadForm A = fun x ↦ ⟪x, T x⟫ := by
    ext x
    rw [quadForm_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, T, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp]
    exact dotProduct_comm _ _
  rw [hfun]
  refine ((hasFDerivAt_id ξ).inner ℝ T.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, id_eq, innerSL_apply_apply]
  have hsym : ⟪ξ, T v⟫ = ⟪v, T ξ⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, T,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_comm _ ξ.ofLp, hA.dotProduct_mulVec_comm]
    exact dotProduct_comm _ _
  rw [hsym]
  change ⟪v, T ξ⟫ + ⟪v, T ξ⟫ = 2 * ⟪T ξ, v⟫
  rw [real_inner_comm v (T ξ)]
  ring

/-- Evaluation of `fderiv ℝ (quadForm A) ξ v` for symmetric `A`. -/
theorem fderiv_quadForm_apply {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (quadForm A) ξ v = 2 * dotProduct v.ofLp (A *ᵥ ξ.ofLp) := by
  rw [(hasFDerivAt_quadForm hA ξ).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Partial derivative `fderiv ℝ (quadForm A) ξ (EuclideanSpace.single i 1)` for symmetric `A`. -/
theorem fderiv_quadForm_single {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm A) ξ (EuclideanSpace.single i 1) = 2 * (A *ᵥ ξ.ofLp) i := by
  rw [fderiv_quadForm_apply hA]
  simp [dotProduct, PiLp.single_apply]

/-- Difference of partial derivatives of `quadForm A` at `ξ` and `η` for symmetric `A` along
coordinate vector `i`. -/
theorem fderiv_quadForm_sub_single {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ η : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm A) ξ (EuclideanSpace.single i 1) -
        fderiv ℝ (quadForm A) η (EuclideanSpace.single i 1) =
      2 * (A *ᵥ (ξ.ofLp - η.ofLp)) i := by
  rw [fderiv_quadForm_single hA, fderiv_quadForm_single hA, Matrix.mulVec_sub, Pi.sub_apply]
  ring

private lemma insertCoord_mem_split {coord : Fin 3}
    {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))}
    (hτ' : τ' = {η | η coord ∈ I_m ∧ dropCoord coord η ∈ I_hat})
    {t : ℝ} (ht : t ∈ I_m) {z : EuclideanSpace ℝ (Fin 5)} (hz : z ∈ joinFiveSet τ I_hat) :
    (splitFive z).1 ∈ τ ∧ insertCoord coord t (splitFive z).2 ∈ τ' := by
  rw [mem_joinFiveSet_iff] at hz
  refine ⟨hz.1, ?_⟩
  rw [hτ']
  exact ⟨by simpa only [insertCoord_apply_self] using ht,
    by simpa only [dropCoord_insertCoord] using hz.2⟩

private lemma eq_of_splitFive_coords {z₁ z₂ : EuclideanSpace ℝ (Fin 5)}
    (h0 : (splitFive z₁).1 0 = (splitFive z₂).1 0)
    (h1 : (splitFive z₁).1 1 = (splitFive z₂).1 1)
    (h2 : (splitFive z₁).1 2 = (splitFive z₂).1 2)
    (h3 : (splitFive z₁).2 0 = (splitFive z₂).2 0)
    (h4 : (splitFive z₁).2 1 = (splitFive z₂).2 1) : z₁ = z₂ := by
  have hξ : (splitFive z₁).1 = (splitFive z₂).1 := by ext i; fin_cases i <;> assumption
  have hy : (splitFive z₁).2 = (splitFive z₂).2 := by ext i; fin_cases i <;> assumption
  calc z₁ = joinFive (splitFive z₁) := (joinFive_splitFive z₁).symm
    _ = joinFive (splitFive z₂) := by rw [Prod.ext hξ hy]
    _ = z₂ := joinFive_splitFive z₂

private lemma frozenDiffPhaseMap_eq_split_zero {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {t : ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin 5)}
    (hΦ : frozenDiffPhaseMap Q₁ Q₂ 0 t z₁ = frozenDiffPhaseMap Q₁ Q₂ 0 t z₂) :
    let ξ₁ := (splitFive z₁).1; let y₁ := (splitFive z₁).2
    let ξ₂ := (splitFive z₂).1; let y₂ := (splitFive z₂).2
    (ξ₁ 0 - t = ξ₂ 0 - t) ∧ (ξ₁ 1 - y₁ 0 = ξ₂ 1 - y₂ 0) ∧ (ξ₁ 2 - y₁ 1 = ξ₂ 2 - y₂ 1) ∧
      (Q₁ ξ₁ - Q₁ (WithLp.toLp 2 ![t, y₁ 0, y₁ 1]) =
        Q₁ ξ₂ - Q₁ (WithLp.toLp 2 ![t, y₂ 0, y₂ 1])) ∧
      (Q₂ ξ₁ - Q₂ (WithLp.toLp 2 ![t, y₁ 0, y₁ 1]) =
        Q₂ ξ₂ - Q₂ (WithLp.toLp 2 ![t, y₂ 0, y₂ 1])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun v ↦ v (Fin.castAdd 2 0)) hΦ
    simpa only [Fin.castAdd_zero, frozenDiffPhaseMap_apply_castAdd, insertCoord_zero,
      PiLp.toLp_apply, Matrix.cons_val_zero] using h
  · have h := congrArg (fun v ↦ v (Fin.castAdd 2 1)) hΦ
    simpa only [frozenDiffPhaseMap_apply_castAdd, insertCoord_zero, PiLp.toLp_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] using h
  · have h := congrArg (fun v ↦ v (Fin.castAdd 2 2)) hΦ
    simpa only [frozenDiffPhaseMap_apply_castAdd, insertCoord_zero, PiLp.toLp_apply,
      Matrix.cons_val] using h
  · have h := congrArg (fun v ↦ v 3) hΦ
    simpa only [frozenDiffPhaseMap_apply_three, insertCoord_zero] using h
  · have h := congrArg (fun v ↦ v 4) hΦ
    simpa only [frozenDiffPhaseMap_apply_four, insertCoord_zero] using h

private lemma frozenDiffPhaseMap_eq_split_two {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {t : ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin 5)}
    (hΦ : frozenDiffPhaseMap Q₁ Q₂ 2 t z₁ = frozenDiffPhaseMap Q₁ Q₂ 2 t z₂) :
    let ξ₁ := (splitFive z₁).1; let y₁ := (splitFive z₁).2
    let ξ₂ := (splitFive z₂).1; let y₂ := (splitFive z₂).2
    (ξ₁ 0 - y₁ 0 = ξ₂ 0 - y₂ 0) ∧ (ξ₁ 1 - y₁ 1 = ξ₂ 1 - y₂ 1) ∧ (ξ₁ 2 - t = ξ₂ 2 - t) ∧
      (Q₁ ξ₁ - Q₁ (WithLp.toLp 2 ![y₁ 0, y₁ 1, t]) =
        Q₁ ξ₂ - Q₁ (WithLp.toLp 2 ![y₂ 0, y₂ 1, t])) ∧
      (Q₂ ξ₁ - Q₂ (WithLp.toLp 2 ![y₁ 0, y₁ 1, t]) =
        Q₂ ξ₂ - Q₂ (WithLp.toLp 2 ![y₂ 0, y₂ 1, t])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun v ↦ v (Fin.castAdd 2 0)) hΦ
    simpa only [Fin.castAdd_zero, frozenDiffPhaseMap_apply_castAdd, insertCoord_two,
      PiLp.toLp_apply, Matrix.cons_val_zero] using h
  · have h := congrArg (fun v ↦ v (Fin.castAdd 2 1)) hΦ
    simpa only [frozenDiffPhaseMap_apply_castAdd, insertCoord_two, PiLp.toLp_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] using h
  · have h := congrArg (fun v ↦ v (Fin.castAdd 2 2)) hΦ
    simpa only [frozenDiffPhaseMap_apply_castAdd, insertCoord_two, PiLp.toLp_apply,
      Matrix.cons_val] using h
  · have h := congrArg (fun v ↦ v 3) hΦ
    simpa only [frozenDiffPhaseMap_apply_three, insertCoord_two] using h
  · have h := congrArg (fun v ↦ v 4) hΦ
    simpa only [frozenDiffPhaseMap_apply_four, insertCoord_two] using h

private lemma dr1_const_le {a b m : ℕ} {d logK E : ℝ} (hd : 0 < d)
    (hd1 : d ^ (-(1 / 2 : ℝ)) ≤ 1) (hexp : (b : ℝ) / 2 - (a : ℝ) / 2 ≤ logK + E) :
    (2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real (dyadicIco a m)).sqrt *
        (d * (2 : ℝ)⁻¹ ^ b) ^ (-(1 / 2 : ℝ)) ≤
      (2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ logK * (2 : ℝ) ^ E := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2le : (1 : ℝ) ≤ 2 := by norm_num
  have hvol : (volume.real (dyadicIco a m)).sqrt = (2 : ℝ) ^ (-(a : ℝ) / 2) := by
    rw [volume_real_dyadicIco, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg h2pos.le, ← Real.rpow_mul h2pos.le]
    ring_nf
  have hpow : ((2 : ℝ)⁻¹ ^ b) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ ((b : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pos.le, ← Real.rpow_mul h2pos.le]
    congr 1; ring_nf
  rw [hvol, Real.mul_rpow hd.le (by positivity), hpow]
  calc (2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) / 2) *
        (d ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((b : ℝ) / 2))
      = (2 * Real.pi) ^ (5 / 2 : ℝ) * d ^ (-(1 / 2 : ℝ)) *
          ((2 : ℝ) ^ ((b : ℝ) / 2) * (2 : ℝ) ^ (-(a : ℝ) / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (5 / 2 : ℝ) * 1 * (2 : ℝ) ^ ((b : ℝ) / 2 - (a : ℝ) / 2) := by
        rw [← Real.rpow_add h2pos,
          show (b : ℝ) / 2 + -(a : ℝ) / 2 = (b : ℝ) / 2 - (a : ℝ) / 2 by ring]
        gcongr
    _ ≤ (2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (logK + E) := by
        rw [mul_one]
        gcongr
    _ = (2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ logK * (2 : ℝ) ^ E := by
        rw [Real.rpow_add h2pos]; ring

private lemma eLpNorm_quadExtensionOp_mul_le_of_osc {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {j k ℓ : ℕ} {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)}
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2)
    {R C : ℝ} (hRC : R ≤ C)
    (hosc : eLpNorm (fun x ↦
        oscExtOp (quadForm A) (quadForm B) (dyadicBox j k ℓ m.1 m.2.1 m.2.2) f x *
        oscExtOp (quadForm A) (quadForm B) (dyadicBox j k ℓ n.1 n.2.1 n.2.2) g x) 2 volume ≤
      ENNReal.ofReal R * eLpNorm f 2 (volume.restrict (dyadicBox j k ℓ m.1 m.2.1 m.2.2)) *
        eLpNorm g 2 (volume.restrict (dyadicBox j k ℓ n.1 n.2.1 n.2.2))) :
    eLpNorm (fun x ↦ quadExtensionOp A B unitCube f x *
        quadExtensionOp A B unitCube g x) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have heq : (fun x ↦ quadExtensionOp A B unitCube f x * quadExtensionOp A B unitCube g x) =
      fun x ↦ oscExtOp (quadForm A) (quadForm B) (dyadicBox j k ℓ m.1 m.2.1 m.2.2) f x *
        oscExtOp (quadForm A) (quadForm B) (dyadicBox j k ℓ n.1 n.2.1 n.2.2) g x := by
    ext x
    rw [quadExtensionOp_eq_of_support_subset A B
        (dyadicBox_subset_unitCube m.1.isLt m.2.1.isLt m.2.2.isLt) hfsupp,
      quadExtensionOp_eq_of_support_subset A B
        (dyadicBox_subset_unitCube n.1.isLt n.2.1.isLt n.2.2.isLt) hgsupp,
      quadExtensionOp_eq_oscExtOp', quadExtensionOp_eq_oscExtOp']
  rw [heq]
  refine hosc.trans ?_
  have hf_le : eLpNorm f 2 (volume.restrict (dyadicBox j k ℓ m.1 m.2.1 m.2.2)) ≤
      eLpNorm f 2 volume := eLpNorm_mono_measure f Measure.restrict_le_self
  have hg_le : eLpNorm g 2 (volume.restrict (dyadicBox j k ℓ n.1 n.2.1 n.2.2)) ≤
      eLpNorm g 2 volume := eLpNorm_mono_measure g Measure.restrict_le_self
  have hR_le : ENNReal.ofReal R ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hRC
  gcongr

private lemma dr1DiagMatA_eq :
    dr1DiagMatA = Matrix.of ![![0, 1 / 2, 0], ![1 / 2, 0, 0], ![0, 0, 0]] := by
  refine eq_of_isSymm_of_quadForm_eq dr1DiagMatA_isSymm
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun ξ ↦ ?_
  rw [quadForm_dr1DiagMatA, quadForm_eq_coords]; norm_num

private lemma dr1DiagMatB_eq (s : ℝ) : dr1DiagMatB s = Matrix.diagonal ![1, 0, s] := by
  refine eq_of_isSymm_of_quadForm_eq (dr1DiagMatB_isSymm s) (Matrix.isSymm_diagonal _) fun ξ ↦ ?_
  rw [quadForm_dr1DiagMatB, quadForm_eq_coords]; simp

private lemma dr1CubicMatA_eq_diag : dr1CubicMatA = dr1DiagMatA := by
  refine eq_of_isSymm_of_quadForm_eq dr1CubicMatA_isSymm dr1DiagMatA_isSymm fun ξ ↦ ?_
  rw [quadForm_dr1CubicMatA, quadForm_dr1DiagMatA]

private lemma dr1CubicMatB_eq :
    dr1CubicMatB = Matrix.of ![![0, 0, 1 / 2], ![0, 1, 0], ![1 / 2, 0, 0]] := by
  refine eq_of_isSymm_of_quadForm_eq dr1CubicMatB_isSymm
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun ξ ↦ ?_
  rw [quadForm_dr1CubicMatB, quadForm_eq_coords]; norm_num; ring

private lemma two_mul_dr1DiagMatA_mulVec (v : Fin 3 → ℝ) :
    2 * (dr1DiagMatA *ᵥ v) 0 = v 1 ∧ 2 * (dr1DiagMatA *ᵥ v) 1 = v 0 ∧
      2 * (dr1DiagMatA *ᵥ v) 2 = 0 := by
  rw [dr1DiagMatA_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma two_mul_dr1DiagMatB_mulVec (s : ℝ) (v : Fin 3 → ℝ) :
    2 * (dr1DiagMatB s *ᵥ v) 0 = 2 * v 0 ∧ 2 * (dr1DiagMatB s *ᵥ v) 1 = 0 ∧
      2 * (dr1DiagMatB s *ᵥ v) 2 = 2 * s * v 2 := by
  rw [dr1DiagMatB_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma two_mul_dr1CubicMatB_mulVec (v : Fin 3 → ℝ) :
    2 * (dr1CubicMatB *ᵥ v) 0 = v 2 ∧ 2 * (dr1CubicMatB *ᵥ v) 1 = 2 * v 1 ∧
      2 * (dr1CubicMatB *ᵥ v) 2 = v 0 := by
  rw [dr1CubicMatB_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Helpers

section BilinearDR1Part1

private lemma dr1Diag_inj_two (s : ℝ) {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    {t : ℝ} (ht : t ∈ dyadicIco ℓ n.2.2) :
    InjOn (frozenDiffPhaseMap (quadForm dr1DiagMatA) (quadForm (dr1DiagMatB s)) 2 t)
      (joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco j n.1 ∧ y 1 ∈ dyadicIco k n.2.1}) := by
  intro z₁ hz₁ z₂ hz₂ hΦ
  have hsplit := dyadicBox_eq_split_two j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ₁, hη₁⟩ := insertCoord_mem_split hsplit ht hz₁
  obtain ⟨e0, e1, e2, e3, e4⟩ := frozenDiffPhaseMap_eq_split_two hΦ
  simp only [quadForm_dr1DiagMatA, quadForm_dr1DiagMatB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e3 e4
  set ξ₁ := (splitFive z₁).1; set y₁ := (splitFive z₁).2
  set ξ₂ := (splitFive z₂).1; set y₂ := (splitFive z₂).2
  have hsep := (whitneyPair3D_sep hmn).1 ξ₁ hξ₁ (insertCoord 2 t y₁) hη₁
  have hne0 : ξ₁ 0 - y₁ 0 ≠ 0 := by
    have hlo : (2 : ℝ)⁻¹ ^ j ≤ |ξ₁ 0 - y₁ 0| := by
      simpa only [insertCoord_two, PiLp.toLp_apply, Matrix.cons_val_zero] using hsep.1.1
    exact abs_pos.1 ((by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j).trans_le hlo)
  have hξ2 : ξ₁ 2 = ξ₂ 2 := by linarith
  have hsum : (ξ₁ 0 - y₁ 0) * ((ξ₁ 0 + y₁ 0) - (ξ₂ 0 + y₂ 0)) = 0 := by
    linear_combination e4 - s * (ξ₁ 2 + ξ₂ 2) * hξ2 - (ξ₂ 0 + y₂ 0) * e0
  have hsum0 : ξ₁ 0 + y₁ 0 = ξ₂ 0 + y₂ 0 := sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left hne0)
  have hξ0 : ξ₁ 0 = ξ₂ 0 := by linarith
  have hy0 : y₁ 0 = y₂ 0 := by linarith
  have h1fac : (ξ₁ 0 - y₁ 0) * (ξ₁ 1 - ξ₂ 1) = 0 := by
    rw [hξ0, hy0] at e3 ⊢
    linear_combination e3 - y₂ 0 * e1
  have hξ1 : ξ₁ 1 = ξ₂ 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1fac).resolve_left hne0)
  exact eq_of_splitFive_coords hξ0 hξ1 hξ2 hy0 (by linarith)

private lemma dr1Diag_det_two (s : ℝ) {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    {t : ℝ} (ht : t ∈ dyadicIco ℓ n.2.2) {z : EuclideanSpace ℝ (Fin 5)}
    (hz : z ∈ joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco j n.1 ∧ y 1 ∈ dyadicIco k n.2.1}) :
    2 * (2 : ℝ)⁻¹ ^ (2 * j) ≤
      |(fderiv ℝ (frozenDiffPhaseMap (quadForm dr1DiagMatA)
        (quadForm (dr1DiagMatB s)) 2 t) z).det| := by
  have hsplit := dyadicBox_eq_split_two j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ, hη⟩ := insertCoord_mem_split hsplit ht hz
  set ξ := (splitFive z).1; set η := insertCoord 2 t (splitFive z).2
  rw [abs_det_fderiv_frozenDiffPhaseMap_two (differentiable_quadForm _) (differentiable_quadForm _),
    fderiv_quadForm_sub_single dr1DiagMatA_isSymm, fderiv_quadForm_sub_single dr1DiagMatA_isSymm,
    fderiv_quadForm_sub_single (dr1DiagMatB_isSymm s),
    fderiv_quadForm_sub_single (dr1DiagMatB_isSymm s)]
  obtain ⟨hA0, hA1, _⟩ := two_mul_dr1DiagMatA_mulVec (ξ.ofLp - η.ofLp)
  obtain ⟨hB0, hB1, _⟩ := two_mul_dr1DiagMatB_mulVec s (ξ.ofLp - η.ofLp)
  rw [hA0, hA1, hB0, hB1]
  simp only [Pi.sub_apply, mul_zero, zero_sub]
  rw [show -((ξ.ofLp 0 - η.ofLp 0) * (2 * (ξ.ofLp 0 - η.ofLp 0))) =
      -(2 * (ξ 0 - η 0) ^ 2) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (sq_nonneg _)]
  have hsep := (whitneyPair3D_sep hmn).1 ξ hξ η hη
  have hsq : ((2 : ℝ)⁻¹ ^ j) ^ 2 ≤ (ξ 0 - η 0) ^ 2 := by
    rw [← sq_abs (ξ 0 - η 0)]
    exact pow_le_pow_left₀ (by positivity) hsep.1.1 2
  rw [← pow_mul, mul_comm j 2] at hsq
  linarith

private lemma dr1Diag_inj_zero {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    {t : ℝ} (ht : t ∈ dyadicIco j n.1) :
    InjOn (frozenDiffPhaseMap (quadForm dr1DiagMatA) (quadForm (dr1DiagMatB s)) 0 t)
      (joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco k n.2.1 ∧ y 1 ∈ dyadicIco ℓ n.2.2}) := by
  intro z₁ hz₁ z₂ hz₂ hΦ
  have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsplit := dyadicBox_eq_split_zero j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ₁, hη₁⟩ := insertCoord_mem_split hsplit ht hz₁
  obtain ⟨e0, e1, e2, e3, e4⟩ := frozenDiffPhaseMap_eq_split_zero hΦ
  simp only [quadForm_dr1DiagMatA, quadForm_dr1DiagMatB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e3 e4
  set ξ₁ := (splitFive z₁).1; set y₁ := (splitFive z₁).2
  set ξ₂ := (splitFive z₂).1; set y₂ := (splitFive z₂).2
  have hsep := (whitneyPair3D_sep hmn).1 ξ₁ hξ₁ (insertCoord 0 t y₁) hη₁
  have hne0 : ξ₁ 0 - t ≠ 0 := by
    have hlo : (2 : ℝ)⁻¹ ^ j ≤ |ξ₁ 0 - t| := by
      simpa only [insertCoord_zero, PiLp.toLp_apply, Matrix.cons_val_zero] using hsep.1.1
    exact abs_pos.1 ((by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j).trans_le hlo)
  have hne2 : ξ₁ 2 - y₁ 1 ≠ 0 := by
    have hlo : (2 : ℝ)⁻¹ ^ ℓ ≤ |ξ₁ 2 - y₁ 1| := by
      simpa only [insertCoord_zero, PiLp.toLp_apply, Matrix.cons_val] using hsep.2.2.1
    exact abs_pos.1 ((by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ).trans_le hlo)
  have hξ0 : ξ₁ 0 = ξ₂ 0 := by linarith
  have h1fac : (ξ₁ 0 - t) * (ξ₁ 1 - ξ₂ 1) = 0 := by
    rw [hξ0] at e3 ⊢
    linear_combination e3 - t * e1
  have hξ1 : ξ₁ 1 = ξ₂ 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1fac).resolve_left hne0)
  have h2fac : s * ((ξ₁ 2 - y₁ 1) * ((ξ₁ 2 + y₁ 1) - (ξ₂ 2 + y₂ 1))) = 0 := by
    rw [hξ0] at e4
    linear_combination e4 - s * (ξ₂ 2 + y₂ 1) * e2
  have hsum2 : ξ₁ 2 + y₁ 1 = ξ₂ 2 + y₂ 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h2fac).resolve_left hsne)).resolve_left hne2)
  have hξ2 : ξ₁ 2 = ξ₂ 2 := by linarith
  exact eq_of_splitFive_coords hξ0 hξ1 hξ2 (by linarith) (by linarith)

private lemma dr1Diag_det_zero {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    {t : ℝ} (ht : t ∈ dyadicIco j n.1) {z : EuclideanSpace ℝ (Fin 5)}
    (hz : z ∈ joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco k n.2.1 ∧ y 1 ∈ dyadicIco ℓ n.2.2}) :
    2 * (2 : ℝ)⁻¹ ^ (j + ℓ) ≤
      |(fderiv ℝ (frozenDiffPhaseMap (quadForm dr1DiagMatA)
        (quadForm (dr1DiagMatB s)) 0 t) z).det| := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsplit := dyadicBox_eq_split_zero j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ, hη⟩ := insertCoord_mem_split hsplit ht hz
  set ξ := (splitFive z).1; set η := insertCoord 0 t (splitFive z).2
  rw [abs_det_fderiv_frozenDiffPhaseMap_zero (differentiable_quadForm _)
      (differentiable_quadForm _),
    fderiv_quadForm_sub_single dr1DiagMatA_isSymm, fderiv_quadForm_sub_single dr1DiagMatA_isSymm,
    fderiv_quadForm_sub_single (dr1DiagMatB_isSymm s),
    fderiv_quadForm_sub_single (dr1DiagMatB_isSymm s)]
  obtain ⟨_, hA1, hA2⟩ := two_mul_dr1DiagMatA_mulVec (ξ.ofLp - η.ofLp)
  obtain ⟨_, hB1, hB2⟩ := two_mul_dr1DiagMatB_mulVec s (ξ.ofLp - η.ofLp)
  rw [hA1, hA2, hB1, hB2]
  simp only [Pi.sub_apply, zero_mul, sub_zero]
  rw [show (ξ.ofLp 0 - η.ofLp 0) * (2 * s * (ξ.ofLp 2 - η.ofLp 2)) =
      (2 * s) * ((ξ 0 - η 0) * (ξ 2 - η 2)) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hs_abs, mul_one]
  have hsep := (whitneyPair3D_sep hmn).1 ξ hξ η hη
  calc 2 * (2 : ℝ)⁻¹ ^ (j + ℓ) = 2 * ((2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ ℓ) := by rw [pow_add]
    _ ≤ 2 * (|ξ 0 - η 0| * |ξ 2 - η 2|) := by gcongr; exacts [hsep.1.1, hsep.2.2.1]

/-- Bilinear `L²` restriction estimate on `[0, 1]³` for `s ∈ {-1, 1}` and any 3D Whitney pair
for the `(D) + (R₁)` diagonal normal form `(ξ₁ ξ₂, ξ₁² ± ξ₃²)` with exponent
`(j + k + ℓ) / 4`. -/
theorem bilinearDR1_part1 {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
        WhitneyPair3D j k ℓ m n →
        ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
          MemLp f 2 volume → MemLp g 2 volume →
          Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
          Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
          eLpNorm (fun x ↦
              quadExtensionOp dr1DiagMatA (dr1DiagMatB s) unitCube f x *
              quadExtensionOp dr1DiagMatA (dr1DiagMatB s) unitCube g x) 2 volume ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 4)) *
              eLpNorm f 2 volume * eLpNorm g 2 volume := by
  refine ⟨(2 * Real.pi) ^ (5 / 2 : ℝ), by positivity, fun j k ℓ m n hmn f g hf hg hfs hgs ↦ ?_⟩
  let τ := dyadicBox j k ℓ m.1 m.2.1 m.2.2
  let τ' := dyadicBox j k ℓ n.1 n.2.1 n.2.2
  have hd1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  rcases le_total j ℓ with hjℓ | hℓj
  · have hosc := eLpNorm_oscExtOp_mul_le_of_frozen_jacobian
      (contDiff_quadForm dr1DiagMatA) (contDiff_quadForm (dr1DiagMatB s)) 2
      (isBounded_dyadicBox j k ℓ m.1 m.2.1 m.2.2) (measurableSet_dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      (measurableSet_dyadicIco ℓ n.2.2)
      (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top)
      (isBounded_dyadicRect2 j k n.1 n.2.1) (measurableSet_dyadicRect2 j k n.1 n.2.1)
      (dyadicBox_eq_split_two j k ℓ n.1 n.2.1 n.2.2) (by positivity : 0 < 2 * (2 : ℝ)⁻¹ ^ (2 * j))
      (fun t ht ↦ dr1Diag_inj_two s hmn ht) (fun t ht z hz ↦ dr1Diag_det_two s hmn ht hz)
      (hf.restrict τ) (hg.restrict τ')
    have hexp : ((2 * j : ℕ) : ℝ) / 2 - (ℓ : ℝ) / 2 ≤ 0 + ((j + k + ℓ : ℕ) : ℝ) / 4 := by
      push_cast
      have : (j : ℝ) ≤ ℓ := by exact_mod_cast hjℓ
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    have hconst := dr1_const_le (by norm_num : (0 : ℝ) < 2) hd1 hexp (m := n.2.2)
    rw [Real.rpow_zero, mul_one] at hconst
    exact eLpNorm_quadExtensionOp_mul_le_of_osc hfs hgs hconst hosc
  · have hosc := eLpNorm_oscExtOp_mul_le_of_frozen_jacobian
      (contDiff_quadForm dr1DiagMatA) (contDiff_quadForm (dr1DiagMatB s)) 0
      (isBounded_dyadicBox j k ℓ m.1 m.2.1 m.2.2) (measurableSet_dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      (measurableSet_dyadicIco j n.1)
      (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top)
      (isBounded_dyadicRect2 k ℓ n.2.1 n.2.2) (measurableSet_dyadicRect2 k ℓ n.2.1 n.2.2)
      (dyadicBox_eq_split_zero j k ℓ n.1 n.2.1 n.2.2)
      (by positivity : 0 < 2 * (2 : ℝ)⁻¹ ^ (j + ℓ))
      (fun t ht ↦ dr1Diag_inj_zero hs hmn ht) (fun t ht z hz ↦ dr1Diag_det_zero hs hmn ht hz)
      (hf.restrict τ) (hg.restrict τ')
    have hexp : ((j + ℓ : ℕ) : ℝ) / 2 - (j : ℝ) / 2 ≤ 0 + ((j + k + ℓ : ℕ) : ℝ) / 4 := by
      push_cast
      have : (ℓ : ℝ) ≤ j := by exact_mod_cast hℓj
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    have hconst := dr1_const_le (by norm_num : (0 : ℝ) < 2) hd1 hexp (m := n.1)
    rw [Real.rpow_zero, mul_one] at hconst
    exact eLpNorm_quadExtensionOp_mul_le_of_osc hfs hgs hconst hosc

end BilinearDR1Part1

section BilinearDR1Part2

private lemma dr1Cubic_inj_zero {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    {t : ℝ} (ht : t ∈ dyadicIco j n.1) :
    InjOn (frozenDiffPhaseMap (quadForm dr1CubicMatA) (quadForm dr1CubicMatB) 0 t)
      (joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco k n.2.1 ∧ y 1 ∈ dyadicIco ℓ n.2.2}) := by
  intro z₁ hz₁ z₂ hz₂ hΦ
  have hsplit := dyadicBox_eq_split_zero j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ₁, hη₁⟩ := insertCoord_mem_split hsplit ht hz₁
  obtain ⟨e0, e1, e2, e3, e4⟩ := frozenDiffPhaseMap_eq_split_zero hΦ
  simp only [quadForm_dr1CubicMatA, quadForm_dr1CubicMatB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e3 e4
  set ξ₁ := (splitFive z₁).1; set y₁ := (splitFive z₁).2
  set ξ₂ := (splitFive z₂).1; set y₂ := (splitFive z₂).2
  have hsep := (whitneyPair3D_sep hmn).1 ξ₁ hξ₁ (insertCoord 0 t y₁) hη₁
  have hne0 : ξ₁ 0 - t ≠ 0 := by
    have hlo : (2 : ℝ)⁻¹ ^ j ≤ |ξ₁ 0 - t| := by
      simpa only [insertCoord_zero, PiLp.toLp_apply, Matrix.cons_val_zero] using hsep.1.1
    exact abs_pos.1 ((by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j).trans_le hlo)
  have hξ0 : ξ₁ 0 = ξ₂ 0 := by linarith
  have h1fac : (ξ₁ 0 - t) * (ξ₁ 1 - ξ₂ 1) = 0 := by
    rw [hξ0] at e3 ⊢
    linear_combination e3 - t * e1
  have hξ1 : ξ₁ 1 = ξ₂ 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1fac).resolve_left hne0)
  have hy0 : y₁ 0 = y₂ 0 := by linarith
  have h2fac : (ξ₁ 0 - t) * (ξ₁ 2 - ξ₂ 2) = 0 := by
    rw [hξ0, hξ1, hy0] at e4
    rw [hξ0]
    linear_combination e4 - t * e2
  have hξ2 : ξ₁ 2 = ξ₂ 2 := sub_eq_zero.1 ((mul_eq_zero.1 h2fac).resolve_left hne0)
  exact eq_of_splitFive_coords hξ0 hξ1 hξ2 hy0 (by linarith)

private lemma dr1Cubic_det_zero {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    {t : ℝ} (ht : t ∈ dyadicIco j n.1) {z : EuclideanSpace ℝ (Fin 5)}
    (hz : z ∈ joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco k n.2.1 ∧ y 1 ∈ dyadicIco ℓ n.2.2}) :
    (2 : ℝ)⁻¹ ^ (2 * j) ≤
      |(fderiv ℝ (frozenDiffPhaseMap (quadForm dr1CubicMatA)
        (quadForm dr1CubicMatB) 0 t) z).det| := by
  have hsplit := dyadicBox_eq_split_zero j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ, hη⟩ := insertCoord_mem_split hsplit ht hz
  set ξ := (splitFive z).1; set η := insertCoord 0 t (splitFive z).2
  rw [abs_det_fderiv_frozenDiffPhaseMap_zero (differentiable_quadForm _)
      (differentiable_quadForm _),
    fderiv_quadForm_sub_single dr1CubicMatA_isSymm, fderiv_quadForm_sub_single dr1CubicMatA_isSymm,
    fderiv_quadForm_sub_single dr1CubicMatB_isSymm, fderiv_quadForm_sub_single dr1CubicMatB_isSymm,
    dr1CubicMatA_eq_diag]
  obtain ⟨_, hA1, hA2⟩ := two_mul_dr1DiagMatA_mulVec (ξ.ofLp - η.ofLp)
  obtain ⟨_, hB1, hB2⟩ := two_mul_dr1CubicMatB_mulVec (ξ.ofLp - η.ofLp)
  rw [hA1, hA2, hB1, hB2]
  simp only [Pi.sub_apply, zero_mul, sub_zero]
  rw [show (ξ.ofLp 0 - η.ofLp 0) * (ξ.ofLp 0 - η.ofLp 0) = (ξ 0 - η 0) ^ 2 by ring,
    abs_of_nonneg (sq_nonneg _), ← sq_abs (ξ 0 - η 0)]
  have hsep := (whitneyPair3D_sep hmn).1 ξ hξ η hη
  rw [mul_comm 2 j, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hsep.1.1 2

private lemma dr1Cubic_det_two_pos {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    (hjkℓ : 2 * k + 100 < j + ℓ) {ξ η : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2) (hη : η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2) :
    (2 : ℝ)⁻¹ ^ (2 * k) ≤ 2 * (ξ 1 - η 1) ^ 2 - (ξ 0 - η 0) * (ξ 2 - η 2) := by
  have hsep := (whitneyPair3D_sep hmn).1 ξ hξ η hη
  have hsq1 : 2 * (2 : ℝ)⁻¹ ^ (2 * k) ≤ 2 * (ξ 1 - η 1) ^ 2 := by
    have h : ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤ (ξ 1 - η 1) ^ 2 := by
      rw [← sq_abs (ξ 1 - η 1)]
      exact pow_le_pow_left₀ (by positivity) hsep.2.1.1 2
    rw [← pow_mul, mul_comm k 2] at h
    linarith
  have hprod : (ξ 0 - η 0) * (ξ 2 - η 2) ≤ (2 : ℝ)⁻¹ ^ (2 * k) := by
    have h1 : |(ξ 0 - η 0) * (ξ 2 - η 2)| ≤ 16 * (2 : ℝ)⁻¹ ^ (j + ℓ) := by
      rw [abs_mul, pow_add]
      calc |ξ 0 - η 0| * |ξ 2 - η 2| ≤ (4 * (2 : ℝ)⁻¹ ^ j) * (4 * (2 : ℝ)⁻¹ ^ ℓ) :=
            mul_le_mul hsep.1.2 hsep.2.2.2 (abs_nonneg _) (by positivity)
        _ = 16 * ((2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ ℓ) := by ring
    have h2 : (2 : ℝ)⁻¹ ^ (j + ℓ) ≤ (2 : ℝ)⁻¹ ^ (2 * k + 100) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h3 : (16 : ℝ) * (2 : ℝ)⁻¹ ^ 100 ≤ 1 := by norm_num
    calc (ξ 0 - η 0) * (ξ 2 - η 2) ≤ |(ξ 0 - η 0) * (ξ 2 - η 2)| := le_abs_self _
      _ ≤ 16 * (2 : ℝ)⁻¹ ^ (j + ℓ) := h1
      _ ≤ 16 * (2 : ℝ)⁻¹ ^ (2 * k + 100) := by gcongr
      _ = (16 * (2 : ℝ)⁻¹ ^ 100) * (2 : ℝ)⁻¹ ^ (2 * k) := by rw [pow_add]; ring
      _ ≤ 1 * (2 : ℝ)⁻¹ ^ (2 * k) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (2 * k) := one_mul _
  linarith

private lemma dr1Cubic_inj_two {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    (hjkℓ : 2 * k + 100 < j + ℓ) {t : ℝ} (ht : t ∈ dyadicIco ℓ n.2.2) :
    InjOn (frozenDiffPhaseMap (quadForm dr1CubicMatA) (quadForm dr1CubicMatB) 2 t)
      (joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco j n.1 ∧ y 1 ∈ dyadicIco k n.2.1}) := by
  intro z₁ hz₁ z₂ hz₂ hΦ
  have hsplit := dyadicBox_eq_split_two j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ₁, hη₁⟩ := insertCoord_mem_split hsplit ht hz₁
  obtain ⟨e0, e1, e2, e3, e4⟩ := frozenDiffPhaseMap_eq_split_two hΦ
  simp only [quadForm_dr1CubicMatA, quadForm_dr1CubicMatB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e3 e4
  set ξ₁ := (splitFive z₁).1; set y₁ := (splitFive z₁).2
  set ξ₂ := (splitFive z₂).1; set y₂ := (splitFive z₂).2
  have hξ2 : ξ₁ 2 = ξ₂ 2 := by linarith
  let u₀ : ℝ := ξ₁ 0 - y₁ 0; let u₁ : ℝ := ξ₁ 1 - y₁ 1; let u₂ : ℝ := ξ₁ 2 - t
  have hy10 : y₁ 0 = ξ₁ 0 - u₀ := by dsimp [u₀]; ring
  have hy20 : y₂ 0 = ξ₂ 0 - u₀ := by dsimp [u₀]; linarith
  have hy11 : y₁ 1 = ξ₁ 1 - u₁ := by dsimp [u₁]; ring
  have hy21 : y₂ 1 = ξ₂ 1 - u₁ := by dsimp [u₁]; linarith
  have ht_eq : t = ξ₁ 2 - u₂ := by dsimp [u₂]; ring
  have e3' : u₁ * (ξ₁ 0 - ξ₂ 0) + u₀ * (ξ₁ 1 - ξ₂ 1) = 0 := by
    rw [hy10, hy20, hy11, hy21] at e3; linear_combination e3
  have e4' : u₂ * (ξ₁ 0 - ξ₂ 0) + 2 * u₁ * (ξ₁ 1 - ξ₂ 1) = 0 := by
    rw [hy10, hy20, hy11, hy21, ← hξ2, ht_eq] at e4; linear_combination e4
  have hdet_pos : 0 < 2 * u₁ ^ 2 - u₀ * u₂ := by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * k) := by positivity
    have hle := dr1Cubic_det_two_pos hmn hjkℓ hξ₁ hη₁
    simp only [insertCoord_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hle
    exact hpos.trans_le hle
  have hlin0 : (2 * u₁ ^ 2 - u₀ * u₂) * (ξ₁ 0 - ξ₂ 0) = 0 := by
    linear_combination 2 * u₁ * e3' - u₀ * e4'
  have hlin1 : (2 * u₁ ^ 2 - u₀ * u₂) * (ξ₁ 1 - ξ₂ 1) = 0 := by
    linear_combination u₁ * e4' - u₂ * e3'
  have hξ0 : ξ₁ 0 = ξ₂ 0 := sub_eq_zero.1 ((mul_eq_zero.1 hlin0).resolve_left hdet_pos.ne')
  have hξ1 : ξ₁ 1 = ξ₂ 1 := sub_eq_zero.1 ((mul_eq_zero.1 hlin1).resolve_left hdet_pos.ne')
  exact eq_of_splitFive_coords hξ0 hξ1 hξ2 (by linarith) (by linarith)

private lemma dr1Cubic_det_two {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hmn : WhitneyPair3D j k ℓ m n)
    (hjkℓ : 2 * k + 100 < j + ℓ) {t : ℝ} (ht : t ∈ dyadicIco ℓ n.2.2)
    {z : EuclideanSpace ℝ (Fin 5)}
    (hz : z ∈ joinFiveSet (dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco j n.1 ∧ y 1 ∈ dyadicIco k n.2.1}) :
    (2 : ℝ)⁻¹ ^ (2 * k) ≤
      |(fderiv ℝ (frozenDiffPhaseMap (quadForm dr1CubicMatA)
        (quadForm dr1CubicMatB) 2 t) z).det| := by
  have hsplit := dyadicBox_eq_split_two j k ℓ n.1 n.2.1 n.2.2
  obtain ⟨hξ, hη⟩ := insertCoord_mem_split hsplit ht hz
  set ξ := (splitFive z).1; set η := insertCoord 2 t (splitFive z).2
  rw [abs_det_fderiv_frozenDiffPhaseMap_two (differentiable_quadForm _) (differentiable_quadForm _),
    fderiv_quadForm_sub_single dr1CubicMatA_isSymm, fderiv_quadForm_sub_single dr1CubicMatA_isSymm,
    fderiv_quadForm_sub_single dr1CubicMatB_isSymm, fderiv_quadForm_sub_single dr1CubicMatB_isSymm,
    dr1CubicMatA_eq_diag]
  obtain ⟨hA0, hA1, _⟩ := two_mul_dr1DiagMatA_mulVec (ξ.ofLp - η.ofLp)
  obtain ⟨hB0, hB1, _⟩ := two_mul_dr1CubicMatB_mulVec (ξ.ofLp - η.ofLp)
  rw [hA0, hA1, hB0, hB1]
  simp only [Pi.sub_apply]
  have heq : (ξ.ofLp 1 - η.ofLp 1) * (2 * (ξ.ofLp 1 - η.ofLp 1)) -
      (ξ.ofLp 0 - η.ofLp 0) * (ξ.ofLp 2 - η.ofLp 2) =
      2 * (ξ 1 - η 1) ^ 2 - (ξ 0 - η 0) * (ξ 2 - η 2) := by ring
  rw [heq]
  have hpos := dr1Cubic_det_two_pos hmn hjkℓ hξ hη
  exact (abs_of_nonneg (le_trans (by positivity) hpos)).symm ▸ hpos

/-- Bilinear `L²` restriction estimate on `[0, 1]³` over any 3D Whitney pair for the
`(D) + (R₁)` cubic normal form `(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)` with exponent `(j + k + ℓ) / 3`. -/
theorem bilinearDR1_part2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
        WhitneyPair3D j k ℓ m n →
        ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
          MemLp f 2 volume → MemLp g 2 volume →
          Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
          Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
          eLpNorm (fun x ↦
              quadExtensionOp dr1CubicMatA dr1CubicMatB unitCube f x *
              quadExtensionOp dr1CubicMatA dr1CubicMatB unitCube g x) 2 volume ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 3)) *
              eLpNorm f 2 volume * eLpNorm g 2 volume := by
  refine ⟨(2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (17 : ℝ), by positivity,
    fun j k ℓ m n hmn f g hf hg hfs hgs ↦ ?_⟩
  let τ := dyadicBox j k ℓ m.1 m.2.1 m.2.2
  let τ' := dyadicBox j k ℓ n.1 n.2.1 n.2.2
  have hd1 : (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by norm_num
  by_cases hregime : j + ℓ ≤ 2 * k + 100
  · have hosc := eLpNorm_oscExtOp_mul_le_of_frozen_jacobian
      (contDiff_quadForm dr1CubicMatA) (contDiff_quadForm dr1CubicMatB) 0
      (isBounded_dyadicBox j k ℓ m.1 m.2.1 m.2.2) (measurableSet_dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      (measurableSet_dyadicIco j n.1)
      (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top)
      (isBounded_dyadicRect2 k ℓ n.2.1 n.2.2) (measurableSet_dyadicRect2 k ℓ n.2.1 n.2.2)
      (dyadicBox_eq_split_zero j k ℓ n.1 n.2.1 n.2.2) (by positivity : 0 < (2 : ℝ)⁻¹ ^ (2 * j))
      (fun t ht ↦ dr1Cubic_inj_zero hmn ht) (fun t ht z hz ↦ dr1Cubic_det_zero hmn ht hz)
      (hf.restrict τ) (hg.restrict τ')
    rw [← one_mul ((2 : ℝ)⁻¹ ^ (2 * j))] at hosc
    have hexp : ((2 * j : ℕ) : ℝ) / 2 - (j : ℝ) / 2 ≤ 17 + ((j + k + ℓ : ℕ) : ℝ) / 3 := by
      push_cast
      have h1 : (j : ℝ) + ℓ ≤ 2 * k + 100 := by exact_mod_cast hregime
      have h2 : (0 : ℝ) ≤ ℓ := by positivity
      linarith
    have hconst := dr1_const_le one_pos hd1 hexp (m := n.1)
    exact eLpNorm_quadExtensionOp_mul_le_of_osc hfs hgs hconst hosc
  · have hjkℓ : 2 * k + 100 < j + ℓ := Nat.lt_of_not_ge hregime
    have hosc := eLpNorm_oscExtOp_mul_le_of_frozen_jacobian
      (contDiff_quadForm dr1CubicMatA) (contDiff_quadForm dr1CubicMatB) 2
      (isBounded_dyadicBox j k ℓ m.1 m.2.1 m.2.2) (measurableSet_dyadicBox j k ℓ m.1 m.2.1 m.2.2)
      (measurableSet_dyadicIco ℓ n.2.2)
      (by rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top)
      (isBounded_dyadicRect2 j k n.1 n.2.1) (measurableSet_dyadicRect2 j k n.1 n.2.1)
      (dyadicBox_eq_split_two j k ℓ n.1 n.2.1 n.2.2) (by positivity : 0 < (2 : ℝ)⁻¹ ^ (2 * k))
      (fun t ht ↦ dr1Cubic_inj_two hmn hjkℓ ht)
      (fun t ht z hz ↦ dr1Cubic_det_two hmn hjkℓ ht hz)
      (hf.restrict τ) (hg.restrict τ')
    rw [← one_mul ((2 : ℝ)⁻¹ ^ (2 * k))] at hosc
    have hexp : ((2 * k : ℕ) : ℝ) / 2 - (ℓ : ℝ) / 2 ≤ 17 + ((j + k + ℓ : ℕ) : ℝ) / 3 := by
      push_cast
      have h1 : 2 * (k : ℝ) + 100 < j + ℓ := by exact_mod_cast hjkℓ
      have h2 : (0 : ℝ) ≤ ℓ := by positivity
      linarith
    have hconst := dr1_const_le one_pos hd1 hexp (m := n.2.2)
    exact eLpNorm_quadExtensionOp_mul_le_of_osc hfs hgs hconst hosc

end BilinearDR1Part2

end

end Papers.arxiv_2607_16113
