module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26041.FiniteSection
public import Papers.arxiv_2608_26041.PerturbativeExpansion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Explicit Finite-Section Total-Degree and Dirichlet Truncation Error Bounds

This module formalizes the output-tail domination, input-space rank-one expansion, geometric
total-degree truncation bound, Dirichlet-tail truncation bound, and combined finite-dimensional
error estimate for finite-prime composition operators on the Hardy–Hilbert space $\mathcal{H}^2$ of
Dirichlet series under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.26041».totalDegreeProj`, `finiteSection_error_le_norm_tailOp`: orthogonal
  coordinate projection $Q_N$ onto $\{|\alpha| < N\}$ in $\ell^2(\mathbb{N}_0^d)$ and the
  output-tail domination inequality $0 \le \|C_\varphi\|^2 - \lambda_N(\sigma, \boldsymbol{r}) \le
  \|(T_{\sigma, \boldsymbol{r}}^+)^* (I - Q_N) T_{\sigma, \boldsymbol{r}}^+\|$.
* `Papers.«arxiv-2608.26041».norm_logDirichletVec_sq`, `tailRankOneOp`,
  `summable_norm_tailRankOneOp`, `hasSum_tailGramOp_tailRankOneOp`,
  `tailGramOp_eq_tsum_tailRankOneOp`: exact squared norm of `logDirichletVec`
  ($u_\alpha \in \ell^2(\mathbb{N}^+)$), rank-one operators
  $\boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)$ on $\ell^2(\mathbb{N}^+)$, and absolute
  operator-norm expansion of
  $(T_{\sigma, \boldsymbol{r}}^+)^* (I - Q_N) T_{\sigma, \boldsymbol{r}}^+$.
* `Papers.«arxiv-2608.26041».degreeTruncationError`, `finiteSection_truncation_bound`: explicit
  geometric total-degree truncation error $E_N(\sigma, \boldsymbol{r}, \varepsilon) =
  \zeta(2\sigma - \varepsilon) \frac{(4 R^2 / \varepsilon^2)^N}{1 - 4 R^2 / \varepsilon^2}$ and the
  bound $0 \le \|C_\varphi\|^2 - \lambda_N(\sigma, \boldsymbol{r}) \le E_N$.
* `Papers.«arxiv-2608.26041».dirichletTruncationError`, `dirichlet_truncation_bound`: explicit
  Dirichlet-sum tail error $\eta_{N, M}(\sigma, \boldsymbol{r}, \varepsilon)$ and the bound
  $0 \le \lambda_N(\sigma, \boldsymbol{r}) - \lambda_{N, M}(\sigma, \boldsymbol{r}) \le
  \eta_{N, M}$.
* `Papers.«arxiv-2608.26041».full_finiteSection_error_bound`: combined finite-dimensional matrix
  eigenvalue approximation of $\|C_\varphi\|^2$ with explicit total error
  $E_N(\sigma, \boldsymbol{r}, \varepsilon) + \eta_{N, M}(\sigma, \boldsymbol{r}, \varepsilon)$.

## Source correspondence

In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`, Section 5):
* Lemma 5.3: `totalDegreeProj`, `finiteSection_error_le_norm_tailOp`.
* Lemma 5.4: `logDirichletVec`, `norm_logDirichletVec_sq`, `tailRankOneOp`,
  `summable_norm_tailRankOneOp`, `hasSum_tailGramOp_tailRankOneOp`,
  `tailGramOp_eq_tsum_tailRankOneOp`.
* Theorem 5.5: `degreeTruncationError`, `finiteSection_truncation_bound`.
* Lemma 5.6: `dirichletTruncationError`, `dirichlet_truncation_bound`.
* Theorem 5.7: `full_finiteSection_error_bound`.

## Formalization notes

None.
-/

@[expose] public section

open Complex Filter Finset Matrix
open scoped Topology ENNReal NNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2608_26041

private def pnatSuccEquivNat' : ℕ ≃ ℕ+ :=
  ⟨fun k ↦ ⟨k + 1, k.succ_pos⟩, fun n ↦ (n : ℕ) - 1, fun _ ↦ by simp,
    fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos)⟩

@[simp] private lemma coe_pnatSuccEquivNat' (k : ℕ) : (pnatSuccEquivNat' k : ℕ) = k + 1 := rfl

/-! ### 1. Total-degree tail projection and output-tail domination -/

/-- Orthogonal coordinate projection $Q_N : \ell^2(\mathbb{N}_0^d) \to \ell^2(\mathbb{N}_0^d)$
onto multi-indices of total degree $|\alpha| < N$. -/
noncomputable def totalDegreeProj {d : ℕ} (N : ℕ) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun α ↦ if multiDeg α < N then x α else 0, by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
        refine memℓp_gen <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun α ↦ ?_)
          ((lp.memℓp x).summable h2)
        split_ifs
        · exact le_rfl
        · simp⟩
      map_add' := fun x y ↦ by
        ext α; change (if multiDeg α < N then x α + y α else 0) =
          (if multiDeg α < N then x α else 0) + (if multiDeg α < N then y α else 0)
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext α; change (if multiDeg α < N then c * x α else 0) =
          c * (if multiDeg α < N then x α else 0)
        split_ifs <;> ring }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg x) fun F ↦ ?_
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      refine (Finset.sum_le_sum fun α _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow h2 x F)
      change ‖if multiDeg α < N then x α else 0‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x α‖ ^ (2 : ℝ≥0∞).toReal
      split_ifs
      · exact le_rfl
      · simp)

/-- Coordinatewise formula for `totalDegreeProj`. -/
@[simp, grind =]
theorem totalDegreeProj_apply {d : ℕ} (N : ℕ) (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2)
    (α : Fin d → ℕ) :
    totalDegreeProj N x α = if multiDeg α < N then x α else 0 := rfl

private lemma adjoint_totalDegreeProj {d : ℕ} (N : ℕ) :
    (totalDegreeProj (d := d) N).adjoint = totalDegreeProj N := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  simp only [totalDegreeProj_apply, RCLike.inner_apply]
  split_ifs <;> simp

private lemma idempotent_sub_totalDegreeProj {d : ℕ} (N : ℕ) :
    (1 - totalDegreeProj (d := d) N).comp (1 - totalDegreeProj N) = 1 - totalDegreeProj N := by
  ext x α
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
    lp.coeFn_sub, Pi.sub_apply, totalDegreeProj_apply]
  split_ifs <;> ring

private lemma adjoint_sub_totalDegreeProj {d : ℕ} (N : ℕ) :
    (1 - totalDegreeProj (d := d) N).adjoint = 1 - totalDegreeProj N := by
  rw [map_sub, ContinuousLinearMap.adjoint_one, adjoint_totalDegreeProj]

private lemma norm_sub_totalDegreeProj_sq_add {d : ℕ} (N : ℕ)
    (y : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) :
    ‖totalDegreeProj N y‖ ^ 2 + ‖(1 - totalDegreeProj N) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hP := lp.norm_rpow_eq_tsum h2 (totalDegreeProj N y)
  have hQ := lp.norm_rpow_eq_tsum h2 ((1 - totalDegreeProj N) y)
  have hY := lp.norm_rpow_eq_tsum h2 y
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast] at hP hQ hY
  rw [hP, hQ, hY, ← Summable.tsum_add
    (((lp.memℓp _).summable h2).congr fun _ ↦ by rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num])
    (((lp.memℓp _).summable h2).congr fun _ ↦ by rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num])]
  refine tsum_congr fun α ↦ ?_
  simp only [Real.rpow_natCast, sub_apply, one_apply_eq_self,
    lp.coeFn_sub, Pi.sub_apply, totalDegreeProj_apply]
  split_ifs <;> simp

private lemma norm_totalDegreeProj_posGramOp_eq_finiteSectionMaxEig {d : ℕ} (σ : ℝ)
    (r : Fin d → ℝ) (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2)
    (N : ℕ) :
    ‖(totalDegreeProj N).comp ((posGramOp σ r hσ hr0 hr.le).comp (totalDegreeProj N))‖ =
      finiteSectionMaxEig σ r N := by
  rw [finiteSectionMaxEig_eq_norm_compression σ r hσ hr0 hr N]
  set C1 := (totalDegreeProj N).comp ((posGramOp σ r hσ hr0 hr.le).comp (totalDegreeProj N))
  set C2 := (coordProjNat N).comp ((totalDegreeGramOp σ r hσ hr0 hr).comp (coordProjNat N))
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hQ0 : totalDegreeProj (d := d) 0 = 0 := by ext x α; simp [totalDegreeProj_apply]
    have hP0 : coordProjNat 0 = 0 := by ext x k; simp [coordProjNat_apply]
    simp [C1, C2, hQ0, hP0]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniq : ∀ α : Fin 0 → ℕ, α = 0 := fun α ↦ Subsingleton.elim α 0
    have hQ_one : totalDegreeProj (d := 0) N = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      ext α
      rw [totalDegreeProj_apply, huniq α, multiDeg_zero, ite_eq_left hN_pos]; rfl
    have hC1 : C1 = posGramOp σ r hσ hr0 hr.le := by
      dsimp only [C1]; rw [hQ_one]; ext x α; rfl
    have ha_zero : ∀ k : ℕ, 1 ≤ k → layerCoeffNorm r k = 0 := fun k hk ↦ by
      have hempty : multiDegFinset 0 k = ∅ := by
        ext α; simp only [mem_multiDegFinset_iff, Finset.notMem_empty, iff_false]
        rw [huniq α, multiDeg_zero]; omega
      rw [layerCoeffNorm_def, hempty, Finset.sum_empty, Real.sqrt_zero]
    have hB_eq : C2 = totalDegreeGramOp σ r hσ hr0 hr := by
      ext y k
      simp only [C2, ContinuousLinearMap.comp_apply, coordProjNat_apply]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [hN_pos, ↓reduceIte, totalDegreeGramOp_apply]
        refine tsum_congr fun M ↦ ?_
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · simp [coordProjNat_apply, hN_pos]
        · rw [ha_zero M hM]; simp
      · have h0 : totalDegreeGramOp σ r hσ hr0 hr y k = 0 ∧
            totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N y) k = 0 := by
          constructor <;> · rw [totalDegreeGramOp_apply]; simp [ha_zero k hk]
        rw [h0.1, h0.2]; split_ifs <;> rfl
    let p0 : Fin 0 → ℕ := Fin.elim0
    have hp0 : ∀ j, Nat.Prime (p0 j) := fun j ↦ Fin.elim0 j
    have hp0_inj : Function.Injective p0 := fun j ↦ Fin.elim0 j
    have hmain := norm_finitePrimeCompositionOp_sq_eq_norm_totalDegreeGramOp p0 hp0 hp0_inj
      σ r hσ hr0 hr
    rw [norm_finitePrimeCompositionOp_eq_norm_coeffOp, ← norm_posCoeffOp_eq,
      ← norm_posGramOp_eq_sq] at hmain
    rw [hC1, hB_eq, hmain]
  · set Φ := layerIsometry hd hr0
    let J : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      (Φ.toContinuousLinearMap).adjoint
    have hJ_apply : ∀ (x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (M : ℕ),
        J x M = ⟪layerUnitVec hd r M, x⟫_ℂ := fun x M ↦ by
      have h1 : J x M = ⟪lp.single 2 M (1 : ℂ), J x⟫_ℂ := by
        rw [lp.inner_single_left]; simp [RCLike.inner_apply]
      rw [h1, ContinuousLinearMap.adjoint_inner_right]
      change ⟪Φ (lp.single 2 M 1), x⟫_ℂ = _
      rw [layerIsometry_single]
    have hJ_norm_le : ∀ x, ‖J x‖ ≤ ‖x‖ := fun x ↦ by
      have h := J.le_opNorm x
      have hop : ‖J‖ ≤ 1 := by
        dsimp only [J]
        rw [LinearIsometryEquiv.norm_map]
        exact LinearIsometry.norm_toContinuousLinearMap_le Φ
      linarith [mul_le_mul_of_nonneg_right hop (norm_nonneg x)]
    have hJ_Φ : ∀ c, J (Φ c) = c := fun c ↦ by
      ext M
      rw [hJ_apply, ← layerIsometry_single hd hr0 M, Φ.inner_map_map, lp.inner_single_left]
      simp [RCLike.inner_apply]
    have hJ_proj : ∀ x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2,
        J (totalDegreeProj N x) = coordProjNat N (J x) := fun x ↦ by
      ext M
      rw [hJ_apply, coordProjNat_apply, hJ_apply]
      by_cases hMN : M < N
      · rw [ite_eq_left hMN, lp.inner_eq_tsum, lp.inner_eq_tsum]
        refine tsum_congr fun α ↦ ?_
        by_cases hα : multiDeg α = M
        · rw [totalDegreeProj_apply, ite_eq_left (hα.trans_lt hMN)]
        · rw [layerUnitVec_apply_of_ne hd r hα, inner_zero_left, inner_zero_left]
      · rw [ite_eq_right hMN, lp.inner_eq_tsum]
        refine (tsum_congr fun α ↦ ?_).trans tsum_zero
        by_cases hα : multiDeg α < N
        · have hne : multiDeg α ≠ M := by omega
          rw [layerUnitVec_apply_of_ne hd r hne, inner_zero_left]
        · rw [totalDegreeProj_apply, ite_eq_right hα, inner_zero_right]
    have hC1_eq_Φ_C2_J : ∀ x : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2,
        C1 x = Φ (C2 (J x)) := fun x ↦ by
      ext α
      change totalDegreeProj N (posGramOp σ r hσ hr0 hr.le (totalDegreeProj N x)) α =
        Φ (coordProjNat N (totalDegreeGramOp σ r hσ hr0 hr (coordProjNat N (J x)))) α
      rw [totalDegreeProj_apply, layerIsometry_apply_coord hd hr0, coordProjNat_apply]
      by_cases hαN : multiDeg α < N
      · rw [ite_eq_left hαN, ite_eq_left hαN,
          posGramOp_apply_eq_tsum_layers hd σ r hσ hr0 hr (totalDegreeProj N x) α,
          totalDegreeGramOp_apply]
        set K := multiDeg α
        have hmul_ω := mul_layerUnitVec_apply hd hr0 K α
        simp only [show multiDeg α = K from rfl, ↓reduceIte] at hmul_ω
        have htsum_scale : (layerCoeffNorm r K : ℂ) * ∑' M : ℕ,
            ((zetaLogMoment σ (K + M) * layerCoeffNorm r M : ℝ) : ℂ) *
              (coordProjNat N (J x) M) =
            ∑' M : ℕ, ((zetaLogMoment σ (K + M) * layerCoeffNorm r K *
              layerCoeffNorm r M : ℝ) : ℂ) * coordProjNat N (J x) M := by
          rw [← tsum_mul_left]
          exact tsum_congr fun M ↦ by push_cast; ring
        calc (((multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) * ∑' M : ℕ,
                ((zetaLogMoment σ (K + M) * layerCoeffNorm r M : ℝ) : ℂ) *
                  ⟪layerUnitVec hd r M, totalDegreeProj N x⟫_ℂ
            = ((layerCoeffNorm r K : ℂ) * layerUnitVec hd r K α) * ∑' M : ℕ,
                ((zetaLogMoment σ (K + M) * layerCoeffNorm r M : ℝ) : ℂ) *
                  (coordProjNat N (J x) M) := by
              rw [hmul_ω]; congr 2; ext M; rw [← hJ_apply, hJ_proj]
          _ = ((layerCoeffNorm r K : ℂ) * ∑' M : ℕ,
                ((zetaLogMoment σ (K + M) * layerCoeffNorm r M : ℝ) : ℂ) *
                  (coordProjNat N (J x) M)) * layerUnitVec hd r K α := by ring
          _ = (∑' M : ℕ, ((zetaLogMoment σ (K + M) * layerCoeffNorm r K *
                layerCoeffNorm r M : ℝ) : ℂ) * coordProjNat N (J x) M) *
                layerUnitVec hd r K α := by rw [htsum_scale]
      · rw [ite_eq_right hαN, ite_eq_right hαN, zero_mul]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound C1 (norm_nonneg C2) fun x ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound C2 (norm_nonneg C1) fun c ↦ ?_)
    · rw [hC1_eq_Φ_C2_J x, Φ.norm_map]
      exact (C2.le_opNorm (J x)).trans (mul_le_mul_of_nonneg_left (hJ_norm_le x) (norm_nonneg C2))
    · calc ‖C2 c‖ = ‖Φ (C2 (J (Φ c)))‖ := by rw [hJ_Φ, Φ.norm_map]
        _ = ‖C1 (Φ c)‖ := by rw [hC1_eq_Φ_C2_J]
        _ ≤ ‖C1‖ * ‖Φ c‖ := C1.le_opNorm _
        _ = ‖C1‖ * ‖c‖ := by rw [Φ.norm_map]

/-- Output-tail Gram operator $(T_{\sigma, \boldsymbol{r}}^+)^* (I - Q_N)
T_{\sigma, \boldsymbol{r}}^+$ on $\ell^2(\mathbb{N}^+)$. -/
noncomputable def tailGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (N : ℕ) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  (posCoeffOp σ r hσ hr0 hr).adjoint.comp
    ((1 - totalDegreeProj N).comp (posCoeffOp σ r hσ hr0 hr))

/-- Unfolding lemma for `tailGramOp`. -/
theorem tailGramOp_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (N : ℕ) :
    tailGramOp σ r hσ hr0 hr N =
      (posCoeffOp σ r hσ hr0 hr).adjoint.comp
        ((1 - totalDegreeProj N).comp (posCoeffOp σ r hσ hr0 hr)) := rfl

/-- Total-degree tail domination:
$0 \le \|C_\varphi\|^2 - \lambda_N(\sigma, \boldsymbol{r}) \le
\|(T_{\sigma, \boldsymbol{r}}^+)^* (I - Q_N) T_{\sigma, \boldsymbol{r}}^+\|$. -/
theorem finiteSection_error_le_norm_tailOp {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    0 ≤ ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 -
          finiteSectionMaxEig σ r N ∧
      ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 -
          finiteSectionMaxEig σ r N ≤
        ‖tailGramOp σ r hσ hr0 hr.le N‖ := by
  have hlow :=
    (truncFiniteSectionMaxEig_le_finiteSectionMaxEig_le_norm_sq p hp hp_inj σ r hσ hr0 hr N 0).2.2
  refine ⟨sub_nonneg.mpr hlow, ?_⟩
  rw [norm_finitePrimeCompositionOp_eq_norm_coeffOp, ← norm_posCoeffOp_eq,
    ← norm_totalDegreeProj_posGramOp_eq_finiteSectionMaxEig σ r hσ hr0 hr N]
  set T := posCoeffOp σ r hσ hr0 hr.le
  set QN := totalDegreeProj (d := d) N
  have hcomp_norm : ‖QN.comp ((posGramOp σ r hσ hr0 hr.le).comp QN)‖ = ‖QN.comp T‖ ^ 2 := by
    have hadj : (QN.comp T).adjoint = T.adjoint.comp QN := by
      rw [ContinuousLinearMap.adjoint_comp, adjoint_totalDegreeProj]
    calc ‖QN.comp ((posGramOp σ r hσ hr0 hr.le).comp QN)‖
        = ‖(QN.comp T).comp (QN.comp T).adjoint‖ := by rw [hadj, posGramOp_def]; rfl
      _ = ‖((QN.comp T).adjoint).adjoint.comp (QN.comp T).adjoint‖ := by
          rw [ContinuousLinearMap.adjoint_adjoint]
      _ = ‖(QN.comp T).adjoint‖ * ‖(QN.comp T).adjoint‖ :=
          ContinuousLinearMap.norm_adjoint_comp_self _
      _ = ‖QN.comp T‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
  have htail_norm : ‖tailGramOp σ r hσ hr0 hr.le N‖ = ‖(1 - QN).comp T‖ ^ 2 := by
    have hadj : ((1 - QN).comp T).adjoint = T.adjoint.comp (1 - QN) := by
      rw [ContinuousLinearMap.adjoint_comp, adjoint_sub_totalDegreeProj]
    have heq :
        tailGramOp σ r hσ hr0 hr.le N = ((1 - QN).comp T).adjoint.comp ((1 - QN).comp T) := by
      rw [tailGramOp_def, hadj]
      refine ContinuousLinearMap.ext fun a ↦ ?_
      change T.adjoint ((1 - QN) (T a)) = T.adjoint (((1 - QN).comp (1 - QN)) (T a))
      rw [idempotent_sub_totalDegreeProj]
    rw [heq, ContinuousLinearMap.norm_adjoint_comp_self, sq]
  rw [hcomp_norm, htail_norm, sub_le_iff_le_add']
  have hbound : ‖T‖ ≤ √(‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun a ↦ ?_
    have hpyth := norm_sub_totalDegreeProj_sq_add N (T a)
    have hle : ‖T a‖ ^ 2 ≤ (‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2) * ‖a‖ ^ 2 := by
      rw [← hpyth, add_mul, ← mul_pow, ← mul_pow]
      exact add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) ((QN.comp T).le_opNorm a) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (((1 - QN).comp T).le_opNorm a) 2)
    have hrhs_nn : 0 ≤ √(‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2) * ‖a‖ := by positivity
    have hsq : ‖T a‖ * ‖T a‖ ≤
        (√(‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2) * ‖a‖) *
          (√(‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2) * ‖a‖) := by
      calc ‖T a‖ * ‖T a‖ = ‖T a‖ ^ 2 := (sq _).symm
        _ ≤ (‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2) * ‖a‖ ^ 2 := hle
        _ = (√(‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2)) ^ 2 * ‖a‖ ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
        _ = _ := by ring
    exact nonneg_le_nonneg_of_sq_le_sq hrhs_nn hsq
  calc ‖T‖ ^ 2 ≤ (√(‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg T) hbound 2
    _ = ‖QN.comp T‖ ^ 2 + ‖(1 - QN).comp T‖ ^ 2 := Real.sq_sqrt (by positivity)

/-! ### 2. Output-tail rank-one expansion -/

/-- Exact squared norm identity `‖logDirichletVec σ hσ α‖ ^ 2 =
zetaLogMoment σ (2 * multiDeg α) / (multiFact α) ^ 2`. -/
theorem norm_logDirichletVec_sq {d : ℕ} (σ : ℝ) (hσ : 1 / 2 < σ) (α : Fin d → ℕ) :
    ‖logDirichletVec σ hσ α‖ ^ 2 =
      zetaLogMoment σ (2 * multiDeg α) / (multiFact α : ℝ) ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum h2 (logDirichletVec σ hσ α)
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  rw [h, zetaLogMoment_def, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [Real.rpow_natCast, logDirichletVec_apply, ← mul_div_assoc, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, mul_pow, ← Real.rpow_natCast (((n : ℕ) : ℝ) ^ (-σ)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _), ← pow_mul]
  congr 3 <;> ring

/-- Rank-one operator $\boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha) :
\ell^2(\mathbb{N}^+) \to \ell^2(\mathbb{N}^+)$ acting by
$a \mapsto \boldsymbol{r}^{2\alpha} \langle u_\alpha, a \rangle u_\alpha$. -/
noncomputable def tailRankOneOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ((multiPow r α ^ 2 : ℝ) : ℂ) • rankOneSelf (logDirichletVec σ hσ α)

/-- Unfolding lemma for `tailRankOneOp`. -/
theorem tailRankOneOp_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) :
    tailRankOneOp σ r hσ α =
      ((multiPow r α ^ 2 : ℝ) : ℂ) • rankOneSelf (logDirichletVec σ hσ α) := rfl

/-- Evaluation formula for `tailRankOneOp`. -/
@[simp, grind =]
theorem tailRankOneOp_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) (a : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    tailRankOneOp σ r hσ α a =
      (((multiPow r α ^ 2 : ℝ) : ℂ) * ⟪logDirichletVec σ hσ α, a⟫_ℂ) •
        logDirichletVec σ hσ α := by
  rw [tailRankOneOp_def, smul_apply, rankOneSelf_apply, smul_smul]

/-- Exact operator norm of `tailRankOneOp`:
$\|\boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)\| =
\boldsymbol{r}^{2\alpha} \|u_\alpha\|^2 =
\frac{\boldsymbol{r}^{2\alpha}}{(\alpha!)^2} m_{2 |\alpha|}(\sigma)$. -/
theorem norm_tailRankOneOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) :
    ‖tailRankOneOp σ r hσ α‖ =
      multiPow r α ^ 2 / (multiFact α : ℝ) ^ 2 * zetaLogMoment σ (2 * multiDeg α) := by
  rw [tailRankOneOp_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    norm_rankOneSelf, norm_logDirichletVec_sq]
  ring

private lemma sum_multiDeg_norm_tailRankOneOp_le {d : ℕ} {σ ε : ℝ} {r : Fin d → ℝ}
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hε_pos : 0 < ε) (hε_lt : ε < 2 * σ - 1)
    (m : ℕ) :
    ∑ α ∈ multiDegFinset d m, ‖tailRankOneOp σ r hσ α‖ ≤
      (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re * (4 * (∑ j, r j) ^ 2 / ε ^ 2) ^ m := by
  set R := ∑ j, r j
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  set Z := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re
  have hZ_pos : 0 < Z := zeta_re_pos_of_one_lt (by linarith)
  have hsum_eq : ∑ α ∈ multiDegFinset d m, ‖tailRankOneOp σ r hσ α‖ =
      layerCoeffNorm r m ^ 2 * zetaLogMoment σ (2 * m) := by
    rw [sq_layerCoeffNorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [norm_tailRankOneOp, mem_multiDegFinset_iff.mp hα]
  rw [hsum_eq]
  have hm_bound := zetaLogMoment_le_factorial_mul_zeta hε_pos hε_lt (2 * m)
  have ha_bound : layerCoeffNorm r m ^ 2 ≤ R ^ (2 * m) / ((m.factorial : ℝ) ^ 2) := by
    have h1 := pow_le_pow_left₀ (layerCoeffNorm_nonneg r m)
      (layerCoeffNorm_le_sum_pow_div_fact hr0 m) 2
    rwa [div_pow, ← pow_mul, mul_comm m 2] at h1
  have hbin : ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) ≤ (4 : ℝ) ^ m := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m m)
    rw [Nat.add_sub_cancel_left, ← two_mul, mul_assoc, ← sq] at h1
    have hfm : ((m.factorial : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hceq : ((2 * m).choose m : ℝ) = ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2) := by
      rw [eq_div_iff hfm]; exact_mod_cast h1
    calc ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)
        = ((2 * m).choose m : ℝ) := hceq.symm
      _ ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast Nat.choose_le_two_pow (2 * m) m
      _ = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have hprod := mul_le_mul ha_bound hm_bound (zetaLogMoment_nonneg σ _) (by positivity)
  calc layerCoeffNorm r m ^ 2 * zetaLogMoment σ (2 * m)
      ≤ (R ^ (2 * m) / ((m.factorial : ℝ) ^ 2)) *
          (((2 * m).factorial : ℝ) / ε ^ (2 * m) * Z) := hprod
    _ = Z * (((2 * m).factorial : ℝ) / ((m.factorial : ℝ) ^ 2)) *
          ((R ^ 2 / ε ^ 2) ^ m) := by
        rw [pow_mul R 2 m, pow_mul ε 2 m, div_pow]
        field_simp [hε_pos.ne',
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]
    _ ≤ Z * (4 : ℝ) ^ m * ((R ^ 2 / ε ^ 2) ^ m) := by gcongr
    _ = Z * (4 * R ^ 2 / ε ^ 2) ^ m := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- Absolute operator-norm summability of the tail rank-one series
$\sum_{|\alpha| \ge N} \|\boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)\|$
when $R = \sum_j r_j < \sigma - 1/2$. -/
theorem summable_norm_tailRankOneOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    Summable (fun α : {α : Fin d → ℕ // N ≤ multiDeg α} ↦
      ‖tailRankOneOp σ r hσ α.1‖) := by
  suffices hall : Summable (fun α : Fin d → ℕ ↦ ‖tailRankOneOp σ r hσ α‖) from
    hall.comp_injective Subtype.val_injective
  set R := ∑ j, r j
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  set ε : ℝ := R + (σ - 1 / 2)
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 2 * σ - 1 := by dsimp [ε]; linarith
  have h2R_lt : 2 * R < ε := by dsimp [ε]; linarith
  set q : ℝ := 4 * R ^ 2 / ε ^ 2
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; nlinarith
  set Z : ℝ := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re
  have hZ_pos : 0 < Z := zeta_re_pos_of_one_lt (by linarith)
  have hgeom : Summable (fun m : ℕ ↦ Z * q ^ m) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left Z
  refine summable_of_sum_le (c := Z * ∑' m : ℕ, q ^ m) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
  let K : ℕ := F.sup multiDeg
  let G : Finset (Fin d → ℕ) := (Finset.range (K + 1)).biUnion (multiDegFinset d)
  have hFG : F ⊆ G := fun α hα ↦ by
    rw [Finset.mem_biUnion]
    exact ⟨multiDeg α, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hα)),
      mem_multiDegFinset_iff.mpr rfl⟩
  have hdisj : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint (multiDegFinset d) :=
    fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun α h1 h2 ↦
      hne ((mem_multiDegFinset_iff.mp h1).symm.trans (mem_multiDegFinset_iff.mp h2))
  calc ∑ α ∈ F, ‖tailRankOneOp σ r hσ α‖
      ≤ ∑ α ∈ G, ‖tailRankOneOp σ r hσ α‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hFG fun _ _ _ ↦ norm_nonneg _
    _ = ∑ m ∈ Finset.range (K + 1), ∑ α ∈ multiDegFinset d m, ‖tailRankOneOp σ r hσ α‖ :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.range (K + 1), Z * q ^ m :=
        Finset.sum_le_sum fun m _ ↦ sum_multiDeg_norm_tailRankOneOp_le hσ hr0 hε_pos hε_lt m
    _ ≤ ∑' m : ℕ, Z * q ^ m :=
        hgeom.sum_le_tsum (Finset.range (K + 1)) fun m _ ↦ by positivity
    _ = Z * ∑' m : ℕ, q ^ m := tsum_mul_left

private lemma posCoeffOp_apply_eq_inner_logDirichletVec {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (α : Fin d → ℕ) :
    (posCoeffOp σ r hσ hr0 hr a) α = (multiPow r α : ℂ) * ⟪logDirichletVec σ hσ α, a⟫_ℂ := by
  rw [posCoeffOp_apply, lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hn_nn : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  have hcpow : (n : ℂ) ^ (-(σ : ℂ)) = ((((n : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hn_nn]; simp
  simp only [RCLike.inner_apply, logDirichletVec_apply, conj_ofReal, hcpow]
  push_cast; ring

/-- Operator-norm `HasSum` expansion:
$(T_{\sigma, \boldsymbol{r}}^+)^* (I - Q_N) T_{\sigma, \boldsymbol{r}}^+ =
\sum_{|\alpha| \ge N} \boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)$. -/
theorem hasSum_tailGramOp_tailRankOneOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    HasSum (fun α : {α : Fin d → ℕ // N ≤ multiDeg α} ↦ tailRankOneOp σ r hσ α.1)
      (tailGramOp σ r hσ hr0 hr.le N) := by
  have hsum_op : Summable (fun α : {α : Fin d → ℕ // N ≤ multiDeg α} ↦
      tailRankOneOp σ r hσ α.1) :=
    (summable_norm_tailRankOneOp σ r hσ hr0 hr N).of_norm
  set S := ∑' α : {α : Fin d → ℕ // N ≤ multiDeg α}, tailRankOneOp σ r hσ α.1
  suffices hEq : S = tailGramOp σ r hσ hr0 hr.le N from hEq ▸ hsum_op.hasSum
  refine ContinuousLinearMap.ext fun a ↦ ext_inner_left ℂ fun c ↦ ?_
  let eval_a : (lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ c).comp (ContinuousLinearMap.apply ℂ (lp (fun _ : ℕ+ ↦ ℂ) 2) a)
  have h1 : HasSum (fun α : {α : Fin d → ℕ // N ≤ multiDeg α} ↦ ⟪c, tailRankOneOp σ r hσ α.1 a⟫_ℂ)
      ⟪c, S a⟫_ℂ := hsum_op.hasSum.mapL eval_a
  set T := posCoeffOp σ r hσ hr0 hr.le
  set QN := totalDegreeProj (d := d) N
  have hgram_inner : ⟪c, tailGramOp σ r hσ hr0 hr.le N a⟫_ℂ = ⟪T c, (1 - QN) (T a)⟫_ℂ := by
    rw [tailGramOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  let term : (Fin d → ℕ) → ℂ := fun α ↦ ⟪(T c) α, ((1 - QN) (T a)) α⟫_ℂ
  let tailSet : Set (Fin d → ℕ) := {α | N ≤ multiDeg α}
  have h2 : HasSum term ⟪c, tailGramOp σ r hσ hr0 hr.le N a⟫_ℂ := by
    rw [hgram_inner, lp.inner_eq_tsum]
    exact (lp.summable_inner (𝕜 := ℂ) (T c) ((1 - QN) (T a))).hasSum
  have h2_ind : HasSum (tailSet.indicator term) ⟪c, tailGramOp σ r hσ hr0 hr.le N a⟫_ℂ := by
    refine h2.congr_fun fun α ↦ ?_
    by_cases hα : N ≤ multiDeg α
    · have hmem : α ∈ tailSet := hα
      exact Set.indicator_of_mem hmem term
    · have hlt : multiDeg α < N := by omega
      have hnotmem : α ∉ tailSet := hα
      rw [Set.indicator_of_notMem hnotmem]
      simp [term, QN, totalDegreeProj_apply, hlt]
  have h2_sub : HasSum (fun α : tailSet ↦ term α.1) ⟪c, tailGramOp σ r hσ hr0 hr.le N a⟫_ℂ :=
    (hasSum_subtype_iff_indicator (s := tailSet)).mpr h2_ind
  refine h1.unique (h2_sub.congr_fun fun ⟨α, hα⟩ ↦ ?_)
  have hα_le : N ≤ multiDeg α := hα
  dsimp only [term]
  have hnot_lt : ¬ multiDeg α < N := by omega
  have hTa : ((1 - QN) (T a)) α = (T a) α := by simp [QN, totalDegreeProj_apply, hnot_lt]
  rw [hTa, posCoeffOp_apply_eq_inner_logDirichletVec, posCoeffOp_apply_eq_inner_logDirichletVec,
    tailRankOneOp_apply, inner_smul_right]
  rw [RCLike.inner_apply, map_mul, conj_ofReal, inner_conj_symm]
  push_cast; ring

/-- Operator-norm `tsum` identity for the output-tail Gram operator:
$(T_{\sigma, \boldsymbol{r}}^+)^* (I - Q_N) T_{\sigma, \boldsymbol{r}}^+ =
\sum_{|\alpha| \ge N} \boldsymbol{r}^{2\alpha} (u_\alpha \otimes u_\alpha)$. -/
theorem tailGramOp_eq_tsum_tailRankOneOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2) (N : ℕ) :
    tailGramOp σ r hσ hr0 hr.le N =
      ∑' α : {α : Fin d → ℕ // N ≤ multiDeg α}, tailRankOneOp σ r hσ α.1 :=
  (hasSum_tailGramOp_tailRankOneOp σ r hσ hr0 hr N).tsum_eq.symm

/-! ### 3. Geometric total-degree truncation bound -/

/-- Explicit geometric total-degree truncation error bound
$E_N(\sigma, \boldsymbol{r}, \varepsilon) = \mathrm{Re}\,\zeta(2\sigma - \varepsilon)
\frac{(4 R^2 / \varepsilon^2)^N}{1 - 4 R^2 / \varepsilon^2}$. -/
noncomputable def degreeTruncationError {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (ε : ℝ) (N : ℕ) : ℝ :=
  (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re *
    ((4 * (∑ j, r j) ^ 2 / ε ^ 2) ^ N / (1 - 4 * (∑ j, r j) ^ 2 / ε ^ 2))

/-- Unfolding lemma for `degreeTruncationError`. -/
theorem degreeTruncationError_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (ε : ℝ) (N : ℕ) :
    degreeTruncationError σ r ε N =
      (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re *
        ((4 * (∑ j, r j) ^ 2 / ε ^ 2) ^ N / (1 - 4 * (∑ j, r j) ^ 2 / ε ^ 2)) := rfl

/-- Explicit finite-section total-degree truncation bound: if $2 R < \varepsilon < 2\sigma - 1$,
then $0 \le \|C_\varphi\|^2 - \lambda_N(\sigma, \boldsymbol{r}) \le
E_N(\sigma, \boldsymbol{r}, \varepsilon)$. -/
theorem finiteSection_truncation_bound {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2)
    {ε : ℝ} (hε_low : 2 * ∑ j, r j < ε) (hε_high : ε < 2 * σ - 1) (N : ℕ) :
    0 ≤ ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 -
          finiteSectionMaxEig σ r N ∧
      ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 -
          finiteSectionMaxEig σ r N ≤
        degreeTruncationError σ r ε N := by
  obtain ⟨hlow, hdom⟩ := finiteSection_error_le_norm_tailOp p hp hp_inj σ r hσ hr0 hr N
  refine ⟨hlow, hdom.trans ?_⟩
  rw [tailGramOp_eq_tsum_tailRankOneOp σ r hσ hr0 hr N]
  have hsum_norm := summable_norm_tailRankOneOp σ r hσ hr0 hr N
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  set R := ∑ j, r j
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ hr0 j
  have hε_pos : 0 < ε := by linarith
  set q : ℝ := 4 * R ^ 2 / ε ^ 2
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; nlinarith
  set Z : ℝ := (riemannZeta ((2 * σ - ε : ℝ) : ℂ)).re
  have hZ_pos : 0 < Z := zeta_re_pos_of_one_lt (by linarith)
  have hgeom_tail : HasSum (fun k : ℕ ↦ Z * q ^ (N + k))
      (Z * (q ^ N / (1 - q))) := by
    have hg := (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left (Z * q ^ N)
    rw [show Z * q ^ N * (1 - q)⁻¹ = Z * (q ^ N / (1 - q)) by ring] at hg
    exact hg.congr_fun fun k ↦ by rw [pow_add]; ring
  rw [degreeTruncationError_def]
  change (∑' α : {α : Fin d → ℕ // N ≤ multiDeg α}, ‖tailRankOneOp σ r hσ α.1‖) ≤
    Z * (q ^ N / (1 - q))
  refine hsum_norm.tsum_le_of_sum_le fun F ↦ ?_
  let K : ℕ := F.sup fun α ↦ multiDeg α.1
  let I : Finset ℕ := Finset.Ico N (max N (K + 1))
  let G : Finset (Fin d → ℕ) := I.biUnion (multiDegFinset d)
  have hdisj : (I : Set ℕ).PairwiseDisjoint (multiDegFinset d) :=
    fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun α h1 h2 ↦
      hne ((mem_multiDegFinset_iff.mp h1).symm.trans (mem_multiDegFinset_iff.mp h2))
  have hFG : F.image Subtype.val ⊆ G := fun α hα ↦ by
    rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
    rw [Finset.mem_biUnion]
    have hle : multiDeg β.1 ≤ K :=
      Finset.le_sup (f := fun γ : {α // N ≤ multiDeg α} ↦ multiDeg γ.1) hβ
    exact ⟨multiDeg β.1, Finset.mem_Ico.mpr ⟨β.2, by omega⟩, mem_multiDegFinset_iff.mpr rfl⟩
  let J : Finset ℕ := Finset.range (max N (K + 1) - N)
  have hIJ : ∑ m ∈ I, Z * q ^ m = ∑ k ∈ J, Z * q ^ (N + k) := by
    refine Finset.sum_bij (fun m _ ↦ m - N) (fun m hm ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun k hk ↦ ?_) (fun m hm ↦ ?_)
    · rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_range] at hk
      exact ⟨N + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hm
      congr 2; omega
  calc ∑ α ∈ F, ‖tailRankOneOp σ r hσ α.1‖
      = ∑ α ∈ F.image Subtype.val, ‖tailRankOneOp σ r hσ α‖ :=
        (Finset.sum_image (f := fun α : Fin d → ℕ ↦ ‖tailRankOneOp σ r hσ α‖)
          fun _ _ _ _ h ↦ Subtype.ext h).symm
    _ ≤ ∑ α ∈ G, ‖tailRankOneOp σ r hσ α‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hFG fun _ _ _ ↦ norm_nonneg _
    _ = ∑ m ∈ I, ∑ α ∈ multiDegFinset d m, ‖tailRankOneOp σ r hσ α‖ :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ I, Z * q ^ m :=
        Finset.sum_le_sum fun m _ ↦ sum_multiDeg_norm_tailRankOneOp_le hσ hr0 hε_pos hε_high m
    _ = ∑ k ∈ J, Z * q ^ (N + k) := hIJ
    _ ≤ ∑' k : ℕ, Z * q ^ (N + k) :=
        hgeom_tail.summable.sum_le_tsum J fun _ _ ↦ by positivity
    _ = Z * (q ^ N / (1 - q)) := hgeom_tail.tsum_eq

/-! ### 4. Dirichlet-sum truncation bound and full finite-section error estimate -/

private lemma rpow_tail_tsum_le {s : ℝ} (hs : 1 < s) {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-s)) ≤ (M : ℝ) ^ (-(s - 1)) / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  let F : ℝ → ℝ := fun x ↦ - (x ^ (-(s - 1)) / (s - 1))
  have hstep : ∀ n : ℕ, M ≤ n →
      ((n + 1 : ℕ) : ℝ) ^ (-s) ≤ F (n + 1 : ℝ) - F (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hM.trans hn))
    have hderiv : ∀ x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
        HasDerivAt F (x ^ (-s)) x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have hd := (Real.hasDerivAt_rpow_const (p := -(s - 1)) (Or.inl hx_pos.ne')).div_const (s - 1)
      refine hd.neg.congr_deriv ?_
      rw [show -(s - 1) - 1 = -s by ring]
      field_simp [hs1.ne']
    have hcont : ContinuousOn F (Set.Icc (n : ℝ) (n + 1 : ℝ)) :=
      fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (Set.Ioo (n : ℝ) (n + 1 : ℝ)) :=
      fun x hx ↦ (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope F (by linarith : (n : ℝ) < n + 1) hcont hdiff
    have hc_deriv : deriv F c = c ^ (-s) :=
      (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
    rw [hc_deriv, add_sub_cancel_left, div_one] at hc_eq
    rw [← hc_eq, Nat.cast_add, Nat.cast_one]
    have hc_pos : 0 < c := lt_trans hn_pos hc.1
    exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hsum_tail : Summable (fun k : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) ^ (-s)) := by
    have hz := (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).summable
    have hshift := (summable_nat_add_iff (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-s)) M).mpr hz
    exact hshift.congr fun k ↦ by push_cast; ring_nf
  refine hsum_tail.tsum_le_of_sum_le fun S ↦ ?_
  let K : ℕ := S.sup id + 1
  have hSK : S ⊆ Finset.range K := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc ∑ k ∈ S, ((M + 1 + k : ℕ) : ℝ) ^ (-s)
      ≤ ∑ k ∈ Finset.range K, ((M + 1 + k : ℕ) : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSK fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range K, (F ((M + k : ℕ) + 1 : ℝ) - F ((M + k : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h := hstep (M + k) (Nat.le_add_right M k)
        rwa [show M + 1 + k = M + k + 1 by omega]
    _ = F ((M + K : ℕ) : ℝ) - F (M : ℝ) := by
        have htel := Finset.sum_range_sub (fun k : ℕ ↦ F ((M + k : ℕ) : ℝ)) K
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans htel
        congr 2; push_cast; ring
    _ ≤ - F (M : ℝ) := by
        have hFMK_le : F ((M + K : ℕ) : ℝ) ≤ 0 := by
          dsimp only [F]
          have : 0 ≤ (((M + K : ℕ) : ℝ) ^ (-(s - 1))) / (s - 1) := by positivity
          linarith
        linarith
    _ = (M : ℝ) ^ (-(s - 1)) / (s - 1) := by dsimp [F]; ring

/-- Explicit Dirichlet-sum truncation error bound
$\eta_{N, M}(\sigma, \boldsymbol{r}, \varepsilon) = \left(\sum_{j=0}^{N-1}
\frac{(2j)!}{\varepsilon^{2j}} a_j(\boldsymbol{r})^2\right)
\frac{M^{-(2\sigma - \varepsilon - 1)}}{2\sigma - \varepsilon - 1}$. -/
noncomputable def dirichletTruncationError {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (ε : ℝ)
    (N M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, ((2 * j).factorial : ℝ) / ε ^ (2 * j) * layerCoeffNorm r j ^ 2) *
    ((M : ℝ) ^ (-(2 * σ - ε - 1)) / (2 * σ - ε - 1))

/-- Unfolding lemma for `dirichletTruncationError`. -/
theorem dirichletTruncationError_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (ε : ℝ) (N M : ℕ) :
    dirichletTruncationError σ r ε N M =
      (∑ j ∈ Finset.range N, ((2 * j).factorial : ℝ) / ε ^ (2 * j) * layerCoeffNorm r j ^ 2) *
        ((M : ℝ) ^ (-(2 * σ - ε - 1)) / (2 * σ - ε - 1)) := rfl

private lemma exp_bound_log_pow' {ε : ℝ} (hε : 0 < ε) (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ (k.factorial : ℝ) / ε ^ k * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hterm : (ε * Real.log x) ^ k / (k.factorial : ℝ) ≤ Real.exp (ε * Real.log x) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hε.le hlog) (k + 1)
    have hsingle : (ε * Real.log x) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (ε * Real.log x) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hε.le hlog) i)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  rw [mul_comm ε, ← Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x), mul_pow] at hterm
  have hfk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hεk : 0 < ε ^ k := pow_pos hε k
  rw [div_le_iff₀ hfk] at hterm
  rw [div_mul_eq_mul_div, le_div_iff₀ hεk]
  linarith

/-- Explicit Dirichlet-sum truncation bound: for $N \in \mathbb{N}_0$, $M \ge 1$, and
$2 R < \varepsilon < 2\sigma - 1$,
$0 \le \lambda_N(\sigma, \boldsymbol{r}) - \lambda_{N, M}(\sigma, \boldsymbol{r}) \le
\eta_{N, M}(\sigma, \boldsymbol{r}, \varepsilon)$. -/
theorem dirichlet_truncation_bound {d : ℕ} (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j)
    {ε : ℝ} (hε_low : 2 * ∑ j, r j < ε) (hε_high : ε < 2 * σ - 1)
    {N M : ℕ} (hM : 1 ≤ M) :
    0 ≤ finiteSectionMaxEig σ r N - truncFiniteSectionMaxEig σ r N M ∧
      finiteSectionMaxEig σ r N - truncFiniteSectionMaxEig σ r N M ≤
        dirichletTruncationError σ r ε N M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [dirichletTruncationError]
  have hN : 1 ≤ N := hN_pos
  have hR_nn : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ ↦ hr0 j
  have hε_pos : 0 < ε := by linarith
  have hN_herm := isHermitian_finiteSectionMatrix σ r N
  have hNM_herm := isHermitian_truncFiniteSectionMatrix σ r N M
  obtain ⟨⟨uN, huN_norm, huN_quad⟩, hN_max⟩ := maxEig_hermitian_characterization hN hN_herm
  obtain ⟨⟨uNM, huNM_norm, huNM_quad⟩, hNM_max⟩ := maxEig_hermitian_characterization hN hNM_herm
  have huN_quad' : dotProduct uN.ofLp (finiteSectionMatrix σ r N *ᵥ uN.ofLp) =
      finiteSectionMaxEig σ r N := huN_quad.trans (finiteSectionMaxEig_def σ r hN).symm
  have hN_max' : ∀ v : EuclideanSpace ℝ (Fin N),
      dotProduct v.ofLp (finiteSectionMatrix σ r N *ᵥ v.ofLp) ≤
        finiteSectionMaxEig σ r N * ‖v‖ ^ 2 := fun v ↦ by
    rw [finiteSectionMaxEig_def σ r hN]; exact hN_max v
  have huNM_quad' : dotProduct uNM.ofLp (truncFiniteSectionMatrix σ r N M *ᵥ uNM.ofLp) =
      truncFiniteSectionMaxEig σ r N M :=
    huNM_quad.trans (truncFiniteSectionMaxEig_def σ r hN M).symm
  have hNM_max' : ∀ v : EuclideanSpace ℝ (Fin N),
      dotProduct v.ofLp (truncFiniteSectionMatrix σ r N M *ᵥ v.ofLp) ≤
        truncFiniteSectionMaxEig σ r N M * ‖v‖ ^ 2 := fun v ↦ by
    rw [truncFiniteSectionMaxEig_def σ r hN M]; exact hNM_max v
  have htail_quad : ∀ x : Fin N → ℝ,
      dotProduct x (finiteSectionMatrix σ r N *ᵥ x) -
        dotProduct x (truncFiniteSectionMatrix σ r N M *ᵥ x) =
      ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log (M + 1 + k : ℕ)) ^ p.1) ^ 2 :=
    fun x ↦ by
      rw [finiteSectionMatrix_quadForm hσ, truncFiniteSectionMatrix_quadForm]
      let g : ℕ+ → ℝ := fun n ↦ ((n : ℕ) : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log (n : ℕ)) ^ p.1) ^ 2
      have hg_sum : Summable g := by
        have hexp : g = fun n : ℕ+ ↦ ∑ p : Fin N, ∑ q : Fin N,
            x p * x q * layerCoeffNorm r p.1 * layerCoeffNorm r q.1 *
              (((n : ℕ) : ℝ) ^ (-2 * σ) * (Real.log (n : ℕ)) ^ (p.1 + q.1)) := by
          ext n; dsimp only [g]
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add]; ring
        rw [hexp]
        exact summable_sum fun p _ ↦ summable_sum fun q _ ↦
          (summable_zetaLogMoment_term hσ (p.1 + q.1)).mul_left _
      have hg_nat : Summable (fun m : ℕ ↦ g (pnatSuccEquivNat' m)) :=
        pnatSuccEquivNat'.summable_iff.mpr hg_sum
      have htsum_eq : (∑' n : ℕ+, g n) = ∑' m : ℕ, g (pnatSuccEquivNat' m) :=
        (pnatSuccEquivNat'.tsum_eq g).symm
      change (∑' n : ℕ+, g n) - _ = _
      rw [htsum_eq, ← hg_nat.sum_add_tsum_nat_add M]
      have hhead : ∑ m ∈ Finset.range M, g (pnatSuccEquivNat' m) =
          ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-2 * σ) *
            (∑ p : Fin N, x p * layerCoeffNorm r p.1 * (Real.log n) ^ p.1) ^ 2 := by
        refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun a _ b _ h ↦ by omega)
          (fun n hn ↦ ?_) (fun m _ ↦ ?_)
        · rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Finset.mem_Icc] at hn
          exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · dsimp only [g]; simp
      rw [hhead, add_sub_cancel_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]
      have hk : (pnatSuccEquivNat' (k + M) : ℕ) = M + 1 + k := by simp; omega
      rw [hk]
  have hnonneg : 0 ≤ finiteSectionMaxEig σ r N - truncFiniteSectionMaxEig σ r N M := by
    have h1 := htail_quad uNM.ofLp
    have hnn : 0 ≤ ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, uNM.ofLp p * layerCoeffNorm r p.1 *
          (Real.log (M + 1 + k : ℕ)) ^ p.1) ^ 2 :=
      tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have h2 := hN_max' uNM
    rw [huNM_norm, one_pow, mul_one] at h2
    linarith [huNM_quad']
  refine ⟨hnonneg, ?_⟩
  have hdiff_le : finiteSectionMaxEig σ r N - truncFiniteSectionMaxEig σ r N M ≤
      dotProduct uN.ofLp (finiteSectionMatrix σ r N *ᵥ uN.ofLp) -
        dotProduct uN.ofLp (truncFiniteSectionMatrix σ r N M *ᵥ uN.ofLp) := by
    have h2 := hNM_max' uN
    rw [huN_norm, one_pow, mul_one] at h2
    linarith [huN_quad']
  refine hdiff_le.trans ?_
  rw [htail_quad uN.ofLp]
  have huN_sq : ∑ p : Fin N, (uN p) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, huN_norm, one_pow]
  have hcs_n : ∀ n : ℕ, 1 ≤ n →
      (∑ p : Fin N, uN.ofLp p * layerCoeffNorm r p.1 * (Real.log n) ^ p.1) ^ 2 ≤
        (∑ j ∈ Finset.range N, ((2 * j).factorial : ℝ) / ε ^ (2 * j) * layerCoeffNorm r j ^ 2) *
          (n : ℝ) ^ ε := fun n hn ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin N ↦ uN p) (fun p : Fin N ↦ layerCoeffNorm r p.1 * (Real.log n) ^ p.1)
    have hrew : ∑ p : Fin N, uN.ofLp p * layerCoeffNorm r p.1 * (Real.log n) ^ p.1 =
        ∑ p : Fin N, uN p * (layerCoeffNorm r p.1 * (Real.log n) ^ p.1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hrew, huN_sq, one_mul] at hcs
    refine hcs.trans ?_
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hexp := exp_bound_log_pow' hε_pos (2 * p.1) n (by exact_mod_cast hn)
    calc (layerCoeffNorm r p.1 * (Real.log n) ^ p.1) ^ 2
        = layerCoeffNorm r p.1 ^ 2 * (Real.log n) ^ (2 * p.1) := by
          rw [mul_pow, ← pow_mul, mul_comm p.1 2]
      _ ≤ layerCoeffNorm r p.1 ^ 2 *
            (((2 * p.1).factorial : ℝ) / ε ^ (2 * p.1) * (n : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = ((2 * p.1).factorial : ℝ) / ε ^ (2 * p.1) * layerCoeffNorm r p.1 ^ 2 * (n : ℝ) ^ ε := by
          ring
  set C := ∑ j ∈ Finset.range N, ((2 * j).factorial : ℝ) / ε ^ (2 * j) * layerCoeffNorm r j ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  have hs_gt : 1 < 2 * σ - ε := by linarith
  have htail_rpow_sum : Summable (fun k : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) ^ (-(2 * σ - ε))) := by
    have hz := (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs_gt).summable
    have hshift := (summable_nat_add_iff
      (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(2 * σ - ε))) M).mpr hz
    exact hshift.congr fun k ↦ by push_cast; ring_nf
  have hpt : ∀ k : ℕ,
      ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) *
        (∑ p : Fin N, uN.ofLp p * layerCoeffNorm r p.1 * (Real.log (M + 1 + k : ℕ)) ^ p.1) ^ 2 ≤
      C * ((M + 1 + k : ℕ) : ℝ) ^ (-(2 * σ - ε)) := fun k ↦ by
    have hn1 : 1 ≤ M + 1 + k := by omega
    have hn_pos : (0 : ℝ) < (M + 1 + k : ℕ) := by positivity
    calc ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) *
            (∑ p : Fin N, uN.ofLp p * layerCoeffNorm r p.1 *
              (Real.log (M + 1 + k : ℕ)) ^ p.1) ^ 2
        ≤ ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) * (C * ((M + 1 + k : ℕ) : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left (hcs_n (M + 1 + k) hn1) (by positivity)
      _ = C * (((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) * ((M + 1 + k : ℕ) : ℝ) ^ ε) := by ring
      _ = C * ((M + 1 + k : ℕ) : ℝ) ^ (-(2 * σ - ε)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hlhs_sum : Summable (fun k : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) *
      (∑ p : Fin N, uN.ofLp p * layerCoeffNorm r p.1 *
        (Real.log (M + 1 + k : ℕ)) ^ p.1) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
      hpt (htail_rpow_sum.mul_left C)
  rw [dirichletTruncationError_def]
  calc ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-2 * σ) *
          (∑ p : Fin N, uN.ofLp p * layerCoeffNorm r p.1 *
            (Real.log (M + 1 + k : ℕ)) ^ p.1) ^ 2
      ≤ ∑' k : ℕ, C * ((M + 1 + k : ℕ) : ℝ) ^ (-(2 * σ - ε)) :=
        hlhs_sum.tsum_le_tsum hpt (htail_rpow_sum.mul_left C)
    _ = C * ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-(2 * σ - ε)) := tsum_mul_left
    _ ≤ C * ((M : ℝ) ^ (-(2 * σ - ε - 1)) / (2 * σ - ε - 1)) :=
        mul_le_mul_of_nonneg_left (rpow_tail_tsum_le hs_gt hM) hC_nn

/-- Full finite-dimensional error estimate for finite-prime composition operators: for $N \in
\mathbb{N}_0$, $M \ge 1$, and $2 R < \varepsilon < 2\sigma - 1$,
$0 \le \|C_\varphi\|^2 - \lambda_{N, M}(\sigma, \boldsymbol{r}) \le
E_N(\sigma, \boldsymbol{r}, \varepsilon) + \eta_{N, M}(\sigma, \boldsymbol{r}, \varepsilon)$. -/
theorem full_finiteSection_error_bound {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j < σ - 1 / 2)
    {ε : ℝ} (hε_low : 2 * ∑ j, r j < ε) (hε_high : ε < 2 * σ - 1)
    (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 -
          truncFiniteSectionMaxEig σ r N M ∧
      ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr.le‖ ^ 2 -
          truncFiniteSectionMaxEig σ r N M ≤
        degreeTruncationError σ r ε N + dirichletTruncationError σ r ε N M := by
  obtain ⟨hE0, hE⟩ := finiteSection_truncation_bound p hp hp_inj σ r hσ hr0 hr hε_low hε_high N
  obtain ⟨hη0, hη⟩ := dirichlet_truncation_bound σ r hσ hr0 hε_low hε_high hM (N := N)
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2608_26041
