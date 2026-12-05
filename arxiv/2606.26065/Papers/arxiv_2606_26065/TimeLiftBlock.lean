module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.SecondChaosClosure
public import Papers.arxiv_2606_26065.TimeLiftPaths
public import Papers.arxiv_2606_26065.TimeLiftSetup
public import Papers.arxiv_2606_26065.TimeLiftStateBounds

import Papers.arxiv_2606_26065.FourFlatteningExtension
import Papers.arxiv_2606_26065.TimeChaining
import Papers.arxiv_2606_26065.WickChaosExtension

/-!
# Uniform Dyadic Block `L^p` Bounds and Maximal Control (`thm:block`)

Formalizes Theorem `thm:block` (`\eqref{eq:block-bound}`, finite-state `sup_Λ` maximal control,
and pointwise second Wiener chaos membership) of `arXiv:2606.26065` for both decoupled
second-chaos blocks and completely Wick-centered same-family blocks.

## Main declarations

* `Papers.arxiv_2606_26065.exists_decoupledBlock_pair_eLpNorm_le`,
  `Papers.arxiv_2606_26065.exists_wickBlock_pair_eLpNorm_le`: uniform `L^p` block estimates
  over decoupled `(Λ₁, Λ₂)` cutoff states.
* `Papers.arxiv_2606_26065.exists_decoupledBlock_eLpNorm_le`,
  `Papers.arxiv_2606_26065.exists_wickBlock_eLpNorm_le`,
  `Papers.arxiv_2606_26065.exists_decoupledBlock_iSup_eLpNorm_le`,
  `Papers.arxiv_2606_26065.exists_wickBlock_iSup_eLpNorm_le`: Theorem `thm:block`
  (`\eqref{eq:block-bound}`) and `sup_Λ` maximal bound inside `L^p`.
* `Papers.arxiv_2606_26065.decoupledBlockPath_eval_mem_secondChaos`,
  `Papers.arxiv_2606_26065.wickBlockPath_eval_mem_secondChaos`: pointwise scalar-pairing
  membership in the closed centered second Wiener chaos subspaces.

## Source correspondence

Formalizes Section 3.1 (`\label{thm:block}`, `\eqref{eq:block-bound}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.OperatorIdealFamily
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local instance instSeparableL2FreqTB (d : ℕ) : SeparableSpace (L2Freq d) :=
  separableSpace_L2Freq d

/-! ### 1. Dyadic Scale Absorption Algebra -/

private lemma dyadic_r_flat_absorb_le (d : ℕ) (adm : DyadicAdmissibility)
    {eps θ₁ θ p0 C_abs : ℝ} (heps : 0 < eps) (_hθ_pos : 0 < θ) (hθ_le : θ ≤ θ₁)
    (hp0 : 2 ≤ p0) (_hC_abs : 0 ≤ C_abs) {jN jQ jM : ℕ}
    (hadm : IsAdmissibleTriad adm jN jQ jM) {Θ : ℝ} (hΘ_nn : 0 ≤ Θ)
    (hΘ_abs : (1 + Θ) ^ θ₁ ≤ C_abs * (dyadicScale jN) ^ (eps / 4)) :
    let r := max p0 (Real.log (dyadicScale jN * dyadicScale jQ * dyadicScale jM))
    r * (1 + Θ) ^ θ * dyadicFlatScale d r jN jQ jM ≤
      ((p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) * max 1 C_abs *
        (Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2)))) *
        ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) := by
  intro r
  have h1N := one_le_dyadicScale jN
  have h1Q := one_le_dyadicScale jQ
  have h1M := one_le_dyadicScale jM
  have hdN := dyadicScale_pos jN
  have hdQ := dyadicScale_pos jQ
  have hdM := dyadicScale_pos jM
  have hNQM_nn : 0 ≤ dyadicScale jN * dyadicScale jQ * dyadicScale jM :=
    mul_nonneg (mul_nonneg hdN.le hdQ.le) hdM.le
  have h1NQM : 1 ≤ dyadicScale jN * dyadicScale jQ * dyadicScale jM :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1N h1Q) h1M
  have hNQM_pow_ge1 : 1 ≤ (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) :=
    Real.one_le_rpow h1NQM (by linarith)
  have hNQM_pow_nn : 0 ≤ (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) :=
    Real.rpow_nonneg hNQM_nn _
  have hlog : Real.log (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ≤
      (eps / 4)⁻¹ * (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) :=
    log_le_inv_mul_rpow h1NQM (by linarith)
  have heps4_pos : 0 < eps / 4 := by linarith
  have hr_le1 : r ≤ (p0 + (eps / 4)⁻¹) *
      (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) := by
    refine max_le ?_ ?_
    · calc p0 = p0 * 1 := (mul_one p0).symm
        _ ≤ p0 * (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) :=
            mul_le_mul_of_nonneg_left hNQM_pow_ge1 (by linarith)
        _ ≤ (p0 + (eps / 4)⁻¹) *
              (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr heps4_pos.le))
              hNQM_pow_nn
    · calc Real.log (dyadicScale jN * dyadicScale jQ * dyadicScale jM)
          ≤ (eps / 4)⁻¹ *
              (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) := hlog
        _ ≤ (p0 + (eps / 4)⁻¹) *
              (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) hNQM_pow_nn
  have hcOut1 : 1 ≤ adm.cOut := adm.hcOut_ge_one
  have hcOut_nn : 0 ≤ adm.cOut := zero_le_one.trans hcOut1
  have hQ_adm : dyadicScale jQ ≤ adm.cOut * dyadicScale jN :=
    (isAdmissibleTriad_iff adm jN jQ jM).mp hadm |>.1.trans
      (mul_le_mul_of_nonneg_right (adm.hcAp_lt_one.le.trans hcOut1) hdN.le)
  have hM_adm : dyadicScale jM ≤ adm.cOut * dyadicScale jN :=
    ((isAdmissibleTriad_iff adm jN jQ jM).mp hadm).2
  have hNQM_adm : dyadicScale jN * dyadicScale jQ * dyadicScale jM ≤
      adm.cOut ^ 2 * (dyadicScale jN) ^ 3 := by
    calc dyadicScale jN * dyadicScale jQ * dyadicScale jM
        ≤ dyadicScale jN * (adm.cOut * dyadicScale jN) * (adm.cOut * dyadicScale jN) := by
          gcongr
      _ = adm.cOut ^ 2 * (dyadicScale jN) ^ 3 := by ring
  have hNQM_rpow : (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ^ (eps / 4) ≤
      adm.cOut ^ (eps / 2) * (dyadicScale jN) ^ (3 * eps / 4) := by
    refine (Real.rpow_le_rpow hNQM_nn hNQM_adm heps4_pos.le).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg _) (pow_nonneg hdN.le 3), ← Real.rpow_natCast adm.cOut 2,
      ← Real.rpow_natCast (dyadicScale jN) 3, ← Real.rpow_mul hcOut_nn,
      ← Real.rpow_mul hdN.le]
    ring_nf
  have hpre_nn : 0 ≤ p0 + (eps / 4)⁻¹ := add_nonneg (by linarith) (inv_nonneg.mpr heps4_pos.le)
  have hr_le : r ≤ (p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) *
      (dyadicScale jN) ^ (3 * eps / 4) :=
    hr_le1.trans ((mul_le_mul_of_nonneg_left hNQM_rpow hpre_nn).trans_eq (by ring))
  have hΘ_le : (1 + Θ) ^ θ ≤ max 1 C_abs * (dyadicScale jN) ^ (eps / 4) := by
    have h1Θ : 1 ≤ 1 + Θ := by linarith
    calc (1 + Θ) ^ θ ≤ (1 + Θ) ^ θ₁ := Real.rpow_le_rpow_of_exponent_le h1Θ hθ_le
      _ ≤ C_abs * (dyadicScale jN) ^ (eps / 4) := hΘ_abs
      _ ≤ max 1 C_abs * (dyadicScale jN) ^ (eps / 4) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C_abs) (Real.rpow_nonneg hdN.le _)
  have hflat : dyadicFlatScale d r jN jQ jM ≤
      Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2)) *
        (dyadicScale jN) ^ ((d : ℝ) / 2) *
        ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2)) :=
    baseKernel_bounded_dyadicFlatScale_le adm r jN jQ jM hadm (le_max_right _ _)
      (hp0.trans (le_max_left _ _))
  have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := by
    rw [dyadicFlatScale_apply]; positivity
  have hr_nn : 0 ≤ r := (by linarith : (0 : ℝ) ≤ p0).trans (le_max_left _ _)
  have hΘ_nn' : 0 ≤ (1 + Θ) ^ θ := Real.rpow_nonneg (by linarith) θ
  have hN_add : (dyadicScale jN) ^ (3 * eps / 4) * (dyadicScale jN) ^ (eps / 4) *
      (dyadicScale jN) ^ ((d : ℝ) / 2) = (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) := by
    rw [← Real.rpow_add hdN, ← Real.rpow_add hdN]
    congr 1; ring
  have hQ_le : (dyadicScale jQ) ^ ((d : ℝ) / 2) ≤ (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) :=
    Real.rpow_le_rpow_of_exponent_le h1Q (by linarith)
  have hM_le : (dyadicScale jM) ^ ((d : ℝ) / 2) ≤ (dyadicScale jM) ^ ((d : ℝ) / 2 + eps) :=
    Real.rpow_le_rpow_of_exponent_le h1M (by linarith)
  have hr_rhs_nn : 0 ≤ (p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) *
      (dyadicScale jN) ^ (3 * eps / 4) :=
    mul_nonneg (mul_nonneg hpre_nn (Real.rpow_nonneg hcOut_nn _)) (Real.rpow_nonneg hdN.le _)
  have hΘ_rhs_nn : 0 ≤ max 1 C_abs * (dyadicScale jN) ^ (eps / 4) :=
    mul_nonneg (le_max_of_le_left zero_le_one) (Real.rpow_nonneg hdN.le _)
  have hC_alg_nn : 0 ≤ (p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) * max 1 C_abs *
      (Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2))) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hpre_nn (Real.rpow_nonneg hcOut_nn _))
        (le_max_of_le_left zero_le_one))
      (mul_nonneg (Real.exp_pos d).le (add_nonneg zero_le_one (Real.rpow_nonneg hcOut_nn _)))
  calc r * (1 + Θ) ^ θ * dyadicFlatScale d r jN jQ jM
      ≤ ((p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) * (dyadicScale jN) ^ (3 * eps / 4)) *
          (max 1 C_abs * (dyadicScale jN) ^ (eps / 4)) *
          (Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2)) * (dyadicScale jN) ^ ((d : ℝ) / 2) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2))) :=
        mul_le_mul (mul_le_mul hr_le hΘ_le hΘ_nn' hr_rhs_nn) hflat hflat_nn
          (mul_nonneg hr_rhs_nn hΘ_rhs_nn)
    _ = ((p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) * max 1 C_abs *
          (Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2)))) *
          (((dyadicScale jN) ^ (3 * eps / 4) * (dyadicScale jN) ^ (eps / 4) *
            (dyadicScale jN) ^ ((d : ℝ) / 2)) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2))) := by ring
    _ ≤ ((p0 + (eps / 4)⁻¹) * adm.cOut ^ (eps / 2) * max 1 C_abs *
          (Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2)))) *
          ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) +
              (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) := by
        rw [hN_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hQ_le hM_le) (Real.rpow_nonneg hdN.le _))
          hC_alg_nn

/-! ### 2. Uniform Pair-State and Single-Cutoff `L^p` Block Bounds (`\eqref{eq:block-bound}`) -/

private lemma canon_pair_eLpNorm_le_of_bounds {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps) (κ : ℝ) (hκ : 0 < κ)
    (Y_canon : ∀ (jN jQ jM : ℕ) (_st : CutoffBlockState M jN jQ jM),
      Ω → C(↥(TimeSimplex T),
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))))
    (X : ∀ (jN jQ jM : ℕ) (_st : CutoffBlockState M jN jQ jM),
      (ℝ × ℝ) → Ω → ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (hYc_meas : ∀ jN jQ jM st, AEStronglyMeasurable (Y_canon jN jQ jM st) P)
    (hYc_pt : ∀ jN jQ jM st u (hu : u ∈ TimeSimplex T),
      ∀ᵐ ω ∂P, Y_canon jN jQ jM st ω ⟨u, hu⟩ = X jN jQ jM st u ω)
    (hXb : ∀ {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ} {θ p0 r : ℝ},
      0 < θ → θ ≤ ass.theta0 → 2 ≤ p0 → p0 ≤ r →
      (∀ u ∈ TimeSimplex T,
        MemLp (X jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u) (ENNReal.ofReal p0) P) ∧
      (∀ u ∈ TimeSimplex T,
        (eLpNorm (fun ω ↦ ‖X jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u ω‖)
          (ENNReal.ofReal p0) P).toReal ≤
          κ * r * stateBlockCflat M * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
            dyadicFlatScale d r jN jQ jM) ∧
      (∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
        (eLpNorm (fun ω ↦
          ‖X jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u ω -
            X jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v ω‖)
          (ENNReal.ofReal p0) P).toReal ≤
          κ * r * stateBlockCflat M * ass.C_theta θ * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
            M.sk.const * M.gEnv jN *
            (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
            dyadicFlatScale d r jN jQ jM * (simplexDist u v) ^ θ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (fun ω ↦ compactPathToOpPath
            (Y_canon jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) ω))
          (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖compactPathToOpPath
            (Y_canon jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) ω)‖)
          (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  obtain ⟨θ₁, hθ₁_pos, hθ₁_le, C_abs, hC_abs, h_abs⟩ := ass.time_absorb (eps / 4) (by linarith)
  let θ : ℝ := min θ₁ 1
  have hθ_pos : 0 < θ := lt_min hθ₁_pos zero_lt_one
  have hθ_le : θ ≤ ass.theta0 := (min_le_left _ _).trans hθ₁_le
  have hθ_le₁ : θ ≤ θ₁ := min_le_left _ _
  let p0 : ℝ := max p (4 / θ + 1)
  have hp_le_p0 : p ≤ p0 := le_max_left _ _
  have hp0_ge2 : 2 ≤ p0 := hp.trans hp_le_p0
  have hp0_gt : 4 / θ < p0 := (lt_add_one (4 / θ)).trans_le (le_max_right _ _)
  by_cases hzero : M.C_m = 0 ∨ M.C_S = 0
  · refine ⟨0, le_rfl, fun {Λ₁ Λ₂ jN jQ jM} _ ↦ ?_⟩
    let st := pairStateOfModel M Λ₁ Λ₂ jN jQ jM
    obtain ⟨hmem, hbd, _⟩ := hXb (Λ₁ := Λ₁) (Λ₂ := Λ₂) (jN := jN) (jQ := jQ) (jM := jM)
      hθ_pos hθ_le hp0_ge2 le_rfl
    have h_zero : ∀ u ∈ TimeSimplex T,
        (eLpNorm (fun ω ↦ ‖X jN jQ jM st u ω‖) (ENNReal.ofReal p0) P).toReal ≤ 0 := by
      intro u hu
      refine (hbd u hu).trans_eq ?_
      rcases hzero with h0 | h0 <;> simp [h0]
    have res := opPath_zero_of_pointwise_eLpNorm_zero (p := p) M.hT (by linarith : 0 < p0)
      (hYc_meas jN jQ jM st) (hYc_pt jN jQ jM st) hmem h_zero
    refine ⟨res.1, res.2.trans ?_⟩
    simp [zero_mul]
  · have hCm_pos : 0 < M.C_m := lt_of_le_of_ne M.hC_m_nonneg (fun h ↦ hzero (Or.inl h.symm))
    have hCS_pos : 0 < M.C_S := lt_of_le_of_ne M.hC_S_nonneg (fun h ↦ hzero (Or.inr h.symm))
    let C_alg : ℝ := (p0 + (eps / 4)⁻¹) * M.adm.cOut ^ (eps / 2) * max 1 C_abs *
      (Real.exp d * (1 + M.adm.cOut ^ ((d : ℝ) / 2)))
    let C : ℝ := timeChainingConst T p0 θ * κ * stateBlockCflat M *
      (1 + ass.C_theta θ * (M.C_m⁻¹ + 2 * M.C_S⁻¹)) * C_alg
    have hcOut_nn : 0 ≤ M.adm.cOut := zero_le_one.trans M.adm.hcOut_ge_one
    have hp0_pos : 0 < p0 := by linarith
    have heps4_pos : 0 < eps / 4 := by linarith
    have hinv_sum_nn : 0 ≤ M.C_m⁻¹ + 2 * M.C_S⁻¹ :=
      add_nonneg (inv_nonneg.mpr M.hC_m_nonneg)
        (mul_nonneg zero_le_two (inv_nonneg.mpr M.hC_S_nonneg))
    have hC_alg_nn : 0 ≤ C_alg :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (add_nonneg hp0_pos.le (inv_nonneg.mpr heps4_pos.le))
            (Real.rpow_nonneg hcOut_nn _))
          (le_max_of_le_left zero_le_one))
        (mul_nonneg (Real.exp_pos d).le (add_nonneg zero_le_one (Real.rpow_nonneg hcOut_nn _)))
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (timeChainingConst_nonneg T p0 θ) hκ.le) (stateBlockCflat_nonneg M))
      (add_nonneg zero_le_one (mul_nonneg (ass.hC_theta_nonneg θ) hinv_sum_nn))) hC_alg_nn
    refine ⟨C, hC_nn, fun {Λ₁ Λ₂ jN jQ jM} hadm ↦ ?_⟩
    let st := pairStateOfModel M Λ₁ Λ₂ jN jQ jM
    let r : ℝ := max p0 (Real.log (dyadicScale jN * dyadicScale jQ * dyadicScale jM))
    have hpr : p0 ≤ r := le_max_left _ _
    obtain ⟨hmem, hbd, hinc⟩ := hXb (Λ₁ := Λ₁) (Λ₂ := Λ₂) (jN := jN) (jQ := jQ) (jM := jM)
      hθ_pos hθ_le hp0_ge2 hpr
    have hsk_nn : 0 ≤ M.sk.const := by
      rw [SoftIncidenceKernel.const_def]
      exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
    have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := by
      rw [dyadicFlatScale_apply]
      have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
      have := (dyadicScale_pos jM).le; positivity
    have hr_nn : 0 ≤ r := (by linarith : (0 : ℝ) ≤ p0).trans hpr
    have hΘ_nn : 0 ≤ ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN :=
      add_nonneg (add_nonneg (ass.hTheta0_nonneg jN) (ass.hTheta1_nonneg jN))
        (ass.hTheta2_nonneg jN)
    have hΘ_pow : 0 ≤ (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ :=
      Real.rpow_nonneg (by linarith) θ
    let R0 : ℝ := κ * r * stateBlockCflat M * M.C_m * M.C_S ^ 2 *
      M.sk.const * M.gEnv jN * dyadicFlatScale d r jN jQ jM
    let R1 : ℝ := κ * r * stateBlockCflat M * ass.C_theta θ * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
      M.sk.const * M.gEnv jN *
      (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ * dyadicFlatScale d r jN jQ jM
    have hR0_nn : 0 ≤ R0 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hκ.le hr_nn) (stateBlockCflat_nonneg M)) M.hC_m_nonneg)
      (sq_nonneg _)) hsk_nn) (M.gEnv_pos jN).le) hflat_nn
    have hR1_nn : 0 ≤ R1 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hκ.le hr_nn) (stateBlockCflat_nonneg M))
      (ass.hC_theta_nonneg θ)) (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) M.hC_m_nonneg) M.hC_S_nonneg))) hsk_nn)
      (M.gEnv_pos jN).le) hΘ_pow) hflat_nn
    obtain ⟨Y, _, hY_pt, hY_mem, hY_toReal⟩ := exists_chaining_on_submodule_full M.hT hp0_ge2
      hθ_pos hp0_gt hR0_nn hR1_nn (compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))
      isClosed_setOfPred_isCompactOperator hmem hbd hinc
    have h1N := one_le_dyadicScale jN
    have h_triv0 : (1 + (0 : ℝ)) ^ θ₁ ≤ 1 * (dyadicScale jN) ^ (eps / 4) := by
      rw [add_zero, Real.one_rpow, one_mul]
      exact Real.one_le_rpow h1N (by linarith : 0 ≤ eps / 4)
    have halg0 := dyadic_r_flat_absorb_le d M.adm heps hθ_pos hθ_le₁ hp0_ge2 zero_le_one hadm
      le_rfl h_triv0
    have hmax1 : max (1 : ℝ) 1 ≤ max 1 C_abs := max_le (le_max_left 1 C_abs) (le_max_left 1 C_abs)
    have hdN := (dyadicScale_pos jN).le; have hdQ := (dyadicScale_pos jQ).le
    have hdM := (dyadicScale_pos jM).le
    have halg0' : r * dyadicFlatScale d r jN jQ jM ≤
        C_alg * ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) := by
      have h0 : r * (1 + (0 : ℝ)) ^ θ * dyadicFlatScale d r jN jQ jM =
          r * dyadicFlatScale d r jN jQ jM := by simp
      refine h0 ▸ halg0.trans ?_
      dsimp only [C_alg]
      have hpre_nn : 0 ≤ (p0 + (eps / 4)⁻¹) * M.adm.cOut ^ (eps / 2) :=
        mul_nonneg (add_nonneg hp0_pos.le (inv_nonneg.mpr heps4_pos.le))
          (Real.rpow_nonneg hcOut_nn _)
      have htail_nn : 0 ≤ (Real.exp d * (1 + M.adm.cOut ^ ((d : ℝ) / 2))) *
          ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) :=
        mul_nonneg (mul_nonneg (Real.exp_pos d).le
          (add_nonneg zero_le_one (Real.rpow_nonneg hcOut_nn _)))
          (mul_nonneg (Real.rpow_nonneg hdN _)
            (add_nonneg (Real.rpow_nonneg hdQ _) (Real.rpow_nonneg hdM _)))
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax1 hpre_nn) htail_nn
      simpa only [mul_assoc] using hmul
    have halg1 := dyadic_r_flat_absorb_le d M.adm heps hθ_pos hθ_le₁ hp0_ge2 hC_abs hadm hΘ_nn
      (by simpa [add_assoc] using h_abs jN)
    have hR0_bd : R0 ≤ κ * stateBlockCflat M * 1 * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
        (C_alg * ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)))) := by
      dsimp only [R0]
      calc κ * r * stateBlockCflat M * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
            dyadicFlatScale d r jN jQ jM
          = (κ * stateBlockCflat M * 1 * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN) *
              (r * dyadicFlatScale d r jN jQ jM) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left halg0' (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg hκ.le (stateBlockCflat_nonneg M)) zero_le_one)
            M.hC_m_nonneg) (sq_nonneg _)) hsk_nn) (M.gEnv_pos jN).le)
    have hCmCS_fac : M.C_S ^ 2 + 2 * M.C_m * M.C_S =
        (M.C_m * M.C_S ^ 2) * (M.C_m⁻¹ + 2 * M.C_S⁻¹) := by
      field_simp [hCm_pos.ne', hCS_pos.ne']
    have hR1_bd : R1 ≤ κ * stateBlockCflat M * (ass.C_theta θ * (M.C_m⁻¹ + 2 * M.C_S⁻¹)) *
        M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
        (C_alg * ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)))) := by
      dsimp only [R1]
      calc κ * r * stateBlockCflat M * ass.C_theta θ * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
            M.sk.const * M.gEnv jN *
            (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
            dyadicFlatScale d r jN jQ jM
          = (κ * stateBlockCflat M * (ass.C_theta θ * (M.C_m⁻¹ + 2 * M.C_S⁻¹)) *
              M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN) *
              (r * (1 + (ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN)) ^ θ *
                dyadicFlatScale d r jN jQ jM) := by rw [hCmCS_fac]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left halg1
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ.le
              (stateBlockCflat_nonneg M)) (mul_nonneg (ass.hC_theta_nonneg θ) hinv_sum_nn))
              M.hC_m_nonneg) (sq_nonneg _)) hsk_nn) (M.gEnv_pos jN).le)
    have h_sum_bd : timeChainingConst T p0 θ * (R0 + R1) ≤
        C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
      refine (mul_le_mul_of_nonneg_left (add_le_add hR0_bd hR1_bd)
        (timeChainingConst_nonneg T p0 θ)).trans_eq ?_
      rw [blockProfile_apply]; dsimp only [C]; ring
    exact opPath_eLpNorm_of_canon M.hT (hYc_meas jN jQ jM st)
      (fun u hu ↦ by
        filter_upwards [hYc_pt jN jQ jM st u hu, hY_pt u hu] with ω h1 h2
        exact h1.trans h2.symm)
      (hY_mem hp hp_le_p0) ((hY_toReal hp hp_le_p0).trans h_sum_bd)

/-- Uniform `L^p` bound across decoupled `(Λ₁, Λ₂)` cutoff states (`thm:block`). -/
theorem exists_decoupledBlock_pair_eLpNorm_le {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM
          (pairStateOfModel M Λ₁ Λ₂ jN jQ jM)) (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM
            (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) ω‖) (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  have _ := hW1.isProbabilityMeasure
  simpa only [canonDecoupledOpPath_eq] using
    canon_pair_eLpNorm_le_of_bounds M ass hp heps 32 (by norm_num)
      (fun jN jQ jM st ↦ canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st)
      (fun _ _ _ st ↦ stateDecoupledX hW1 hW2 hindep st)
      (fun jN jQ jM st ↦
        aestronglyMeasurable_canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st)
      (fun jN jQ jM st ↦ canonDecoupledCompactPath_ae_eq hW1 hW2 hindep M ass jN jQ jM st)
      (fun hθ_pos hθ_le hp0 hpr ↦ stateDecoupledX_bounds hW1 hW2 hindep M ass hθ_pos hθ_le hp0 hpr)

/-- Uniform `L^p` bound across decoupled `(Λ₁, Λ₂)` cutoff states (Wick-centered case). -/
theorem exists_wickBlock_pair_eLpNorm_le {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (canonWickOpPath hW M ass jN jQ jM
          (pairStateOfModel M Λ₁ Λ₂ jN jQ jM)) (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖canonWickOpPath hW M ass jN jQ jM
            (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) ω‖) (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  have _ := hW.isProbabilityMeasure
  simpa only [canonWickOpPath_eq] using
    canon_pair_eLpNorm_le_of_bounds M ass hp heps 64 (by norm_num)
      (fun jN jQ jM st ↦ canonWickCompactPath hW M ass jN jQ jM st)
      (fun _ _ _ st ↦ stateWickX hW st)
      (fun jN jQ jM st ↦ aestronglyMeasurable_canonWickCompactPath hW M ass jN jQ jM st)
      (fun jN jQ jM st ↦ canonWickCompactPath_ae_eq hW M ass jN jQ jM st)
      (fun hθ_pos hθ_le hp0 hpr ↦ stateWickX_bounds hW M ass hθ_pos hθ_le hp0 hpr)

/-- Theorem `thm:block` (`\eqref{eq:block-bound}`, decoupled case): uniform `L^p(Ω; C(Δ_T; 𝔏))`
bound independent of `Λ` and `(N, Q, M) ∈ 𝔇`. -/
theorem exists_decoupledBlock_eLpNorm_le {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM) (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  obtain ⟨C, hC, hpair⟩ := exists_decoupledBlock_pair_eLpNorm_le hp heps hW1 hW2 hindep M ass
  refine ⟨C, hC, fun Λ {jN jQ jM} hadm ↦ ?_⟩
  rw [decoupledBlockPath_def, stateOfModel_eq_pairStateOfModel_self]
  exact hpair (Λ₁ := Λ) (Λ₂ := Λ) hadm

/-- Theorem `thm:block` (`\eqref{eq:block-bound}`, Wick-centered case): uniform `L^p(Ω; C(Δ_T; 𝔏))`
bound independent of `Λ` and `(N, Q, M) ∈ 𝔇`. -/
theorem exists_wickBlock_eLpNorm_le {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (wickBlockPath hW M ass Λ jN jQ jM) (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ‖wickBlockPath hW M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  obtain ⟨C, hC, hpair⟩ := exists_wickBlock_pair_eLpNorm_le hp heps hW M ass
  refine ⟨C, hC, fun Λ {jN jQ jM} hadm ↦ ?_⟩
  rw [wickBlockPath_def, stateOfModel_eq_pairStateOfModel_self]
  exact hpair (Λ₁ := Λ) (Λ₂ := Λ) hadm

private lemma eLpNorm_iSup_galerkin_le {Ω E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {p M₀ : ℝ} (hp : 0 < p) (hM₀ : 0 ≤ M₀)
    {K_rho lCut : ℕ} (_hK : 0 < K_rho) (_hl : 0 < lCut)
    (s_rho : Finset GalerkinCutoff) (hs_rho : s_rho.card ≤ K_rho)
    (s_t : Finset GalerkinCutoff) (hs_t : s_t.card ≤ lCut)
    (g : GalerkinCutoff → Ω → E) (hg_meas : ∀ Λ, AEStronglyMeasurable (g Λ) P)
    (f : GalerkinCutoff × GalerkinCutoff → Ω → E)
    (hf_mem : ∀ q ∈ s_rho ×ˢ s_t, MemLp (f q) (ENNReal.ofReal p) P)
    (hf_bd : ∀ q ∈ s_rho ×ˢ s_t, (eLpNorm (fun ω ↦ ‖f q ω‖) (ENNReal.ofReal p) P).toReal ≤ M₀)
    (hcover : ∀ Λ : GalerkinCutoff, ∃ q ∈ s_rho ×ˢ s_t, g Λ = f q) :
    MemLp (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖g Λ ω‖) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖g Λ ω‖) (ENNReal.ofReal p) P).toReal ≤
        (K_rho * lCut : ℝ) ^ (1 / p) * M₀ := by
  classical
  let S := s_rho ×ˢ s_t
  obtain ⟨q₀, hq₀, h_ex⟩ := hcover ⊤
  have hS_ne : S.Nonempty := ⟨q₀, hq₀⟩
  obtain ⟨hs_meas, hs_mem, hs_bd⟩ := eLpNorm_finset_sup_le_of_memLp S hf_mem hp hM₀ hf_bd
  have hg_aemeas : AEMeasurable (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖g Λ ω‖) P :=
    AEMeasurable.iSup fun Λ ↦ (hg_meas Λ).norm.aemeasurable
  have hg_pt : ∀ ω, ‖⨆ Λ : GalerkinCutoff, ‖g Λ ω‖‖ ≤ ⨆ q ∈ S, ‖f q ω‖ := fun ω ↦ by
    obtain ⟨q₁, hq₁, hmax₁⟩ := S.exists_max_image (fun q ↦ ‖f q ω‖) hS_ne
    have hsup_nn : 0 ≤ ⨆ Λ : GalerkinCutoff, ‖g Λ ω‖ :=
      Real.iSup_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hsup_nn]
    have hle_q1 : (⨆ Λ : GalerkinCutoff, ‖g Λ ω‖) ≤ ‖f q₁ ω‖ := by
      refine Real.iSup_le (fun Λ ↦ ?_) (norm_nonneg _)
      obtain ⟨q, hqS, hgq⟩ := hcover Λ
      rw [hgq]
      exact hmax₁ q hqS
    have hbdd : BddAbove (Set.range fun q ↦ ⨆ (_ : q ∈ S), ‖f q ω‖) :=
      ⟨‖f q₁ ω‖, Set.forall_mem_range.2 fun q ↦
        Real.iSup_le (fun hq ↦ hmax₁ q hq) (norm_nonneg _)⟩
    have hq1_le : ‖f q₁ ω‖ ≤ ⨆ q ∈ S, ‖f q ω‖ := by
      calc ‖f q₁ ω‖ = ⨆ (_ : q₁ ∈ S), ‖f q₁ ω‖ := (ciSup_pos (f := fun _ ↦ ‖f q₁ ω‖) hq₁).symm
        _ ≤ ⨆ q ∈ S, ‖f q ω‖ := le_ciSup hbdd q₁
    exact hle_q1.trans hq1_le
  have heLp_le : eLpNorm (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖g Λ ω‖) (ENNReal.ofReal p) P ≤
      eLpNorm (fun ω ↦ ⨆ q ∈ S, ‖f q ω‖) (ENNReal.ofReal p) P :=
    eLpNorm_mono_real hg_aemeas.aestronglyMeasurable hg_pt
  refine ⟨heLp_le.trans_lt hs_mem.eLpNorm_lt_top, ?_⟩
  have hS_card : (S.card : ℝ) ≤ (K_rho * lCut : ℝ) := by
    exact_mod_cast (Finset.card_product s_rho s_t ▸ Nat.mul_le_mul hs_rho hs_t)
  have hcard_rpow : (S.card : ℝ) ^ (1 / p) ≤ (K_rho * lCut : ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hS_card (one_div_nonneg.mpr hp.le)
  calc (eLpNorm (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖g Λ ω‖) (ENNReal.ofReal p) P).toReal
      ≤ (eLpNorm (fun ω ↦ ⨆ q ∈ S, ‖f q ω‖) (ENNReal.ofReal p) P).toReal :=
        ENNReal.toReal_mono hs_mem.eLpNorm_ne_top heLp_le
    _ ≤ (S.card : ℝ) ^ (1 / p) * M₀ := hs_bd
    _ ≤ (K_rho * lCut : ℝ) ^ (1 / p) * M₀ := mul_le_mul_of_nonneg_right hcard_rpow hM₀

/-- Theorem `thm:block` (maximal `sup_Λ` inside `L^p`, decoupled case): under
`GalerkinFiniteStateCondition`, `sup_Λ ‖B^∘_{Λ,N,Q,M}‖_{C(Δ_T; 𝔏)}` lies in `L^p(Ω)` and obeys
`\eqref{eq:block-bound}`. -/
theorem exists_decoupledBlock_iSup_eLpNorm_le {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (gal : GalerkinFiniteStateCondition M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (fun ω ↦ ⨆ Λ : GalerkinCutoff,
            ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ⨆ Λ : GalerkinCutoff,
            ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  obtain ⟨K_rho, hK_rho, h_rho⟩ := rhoGalerkinPair_finite_states M.cs M.gm
  obtain ⟨C_pair, hC_pair, hpair⟩ :=
    exists_decoupledBlock_pair_eLpNorm_le hp heps hW1 hW2 hindep M ass
  refine ⟨(K_rho * gal.lCut : ℝ) ^ (1 / p) * C_pair, by positivity, fun {jN jQ jM} hadm ↦ ?_⟩
  obtain ⟨s_rho, hs_rho, h_rho_cov⟩ := (h_rho jN).1
  obtain ⟨s_t, hs_t, h_t_cov⟩ := gal.finite_states jN jQ jM
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hg_pos : 0 ≤ M.gEnv jN := (M.gEnv_pos jN).le
  have hprof_nn : 0 ≤ blockProfile d M.gEnv eps jN jQ jM := by
    rw [blockProfile_apply]
    have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
    have := (dyadicScale_pos jM).le; positivity
  let M₀ := C_pair * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_pair M.hC_m_nonneg)
    (sq_nonneg _)) hsk_nn) hprof_nn
  have res := eLpNorm_iSup_galerkin_le (by linarith : 0 < p) hM₀_nn hK_rho gal.hlCut_pos
    s_rho hs_rho s_t hs_t
    (fun Λ ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM)
    (fun Λ ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM)
    (fun q ↦ canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM
      (pairStateOfModel M q.1 q.2 jN jQ jM))
    (fun q _ ↦ (hpair (Λ₁ := q.1) (Λ₂ := q.2) hadm).1)
    (fun q _ ↦ (hpair (Λ₁ := q.1) (Λ₂ := q.2) hadm).2)
    (fun Λ ↦ by
      obtain ⟨Λ₁, h1, hrho_eq⟩ := h_rho_cov Λ
      obtain ⟨Λ₂, h2, htime_eq⟩ := h_t_cov Λ
      exact ⟨(Λ₁, Λ₂), Finset.mem_product.mpr ⟨h1, h2⟩,
        decoupledBlockPath_eq_of_state_eq hW1 hW2 hindep M ass hrho_eq htime_eq⟩)
  exact ⟨res.1, res.2.trans_eq (by dsimp only [M₀]; ring)⟩

/-- Theorem `thm:block` (maximal `sup_Λ` inside `L^p`, Wick-centered case): under
`GalerkinFiniteStateCondition`, `sup_Λ ‖B^∘_{Λ,N,Q,M}‖_{C(Δ_T; 𝔏)}` lies in `L^p(Ω)` and obeys
`\eqref{eq:block-bound}`. -/
theorem exists_wickBlock_iSup_eLpNorm_le {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps)
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (gal : GalerkinFiniteStateCondition M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {jN jQ jM : ℕ},
        IsAdmissibleTriad M.adm jN jQ jM →
        MemLp (fun ω ↦ ⨆ Λ : GalerkinCutoff,
            ‖wickBlockPath hW M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ⨆ Λ : GalerkinCutoff,
            ‖wickBlockPath hW M ass Λ jN jQ jM ω‖)
          (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM := by
  obtain ⟨K_rho, hK_rho, h_rho⟩ := rhoGalerkinPair_finite_states M.cs M.gm
  obtain ⟨C_pair, hC_pair, hpair⟩ := exists_wickBlock_pair_eLpNorm_le hp heps hW M ass
  refine ⟨(K_rho * gal.lCut : ℝ) ^ (1 / p) * C_pair, by positivity, fun {jN jQ jM} hadm ↦ ?_⟩
  obtain ⟨s_rho, hs_rho, h_rho_cov⟩ := (h_rho jN).1
  obtain ⟨s_t, hs_t, h_t_cov⟩ := gal.finite_states jN jQ jM
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hg_pos : 0 ≤ M.gEnv jN := (M.gEnv_pos jN).le
  have hprof_nn : 0 ≤ blockProfile d M.gEnv eps jN jQ jM := by
    rw [blockProfile_apply]
    have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
    have := (dyadicScale_pos jM).le; positivity
  let M₀ := C_pair * M.C_m * M.C_S ^ 2 * M.sk.const * blockProfile d M.gEnv eps jN jQ jM
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_pair M.hC_m_nonneg)
    (sq_nonneg _)) hsk_nn) hprof_nn
  have res := eLpNorm_iSup_galerkin_le (by linarith : 0 < p) hM₀_nn hK_rho gal.hlCut_pos
    s_rho hs_rho s_t hs_t
    (fun Λ ↦ wickBlockPath hW M ass Λ jN jQ jM)
    (fun Λ ↦ aestronglyMeasurable_wickBlockPath hW M ass Λ jN jQ jM)
    (fun q ↦ canonWickOpPath hW M ass jN jQ jM (pairStateOfModel M q.1 q.2 jN jQ jM))
    (fun q _ ↦ (hpair (Λ₁ := q.1) (Λ₂ := q.2) hadm).1)
    (fun q _ ↦ (hpair (Λ₁ := q.1) (Λ₂ := q.2) hadm).2)
    (fun Λ ↦ by
      obtain ⟨Λ₁, h1, hrho_eq⟩ := h_rho_cov Λ
      obtain ⟨Λ₂, h2, htime_eq⟩ := h_t_cov Λ
      exact ⟨(Λ₁, Λ₂), Finset.mem_product.mpr ⟨h1, h2⟩,
        wickBlockPath_eq_of_state_eq hW M ass hrho_eq htime_eq⟩)
  exact ⟨res.1, res.2.trans_eq (by dsimp only [M₀]; ring)⟩

/-! ### 3. Pointwise Second Wiener Chaos Membership -/

private lemma evalCompactOpCLM_compLp_mem_of_ae {𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} {S : Submodule ℝ (Lp ℝ 2 P)}
    (Z_Lp : Lp ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) 2 P)
    (path : Ω → 𝒞 →L[ℝ] ℰ) (c : 𝒞) (e : ℰ)
    (hf_memS : (evalCompactOpCLM c e).compLp Z_Lp ∈ S)
    (hae_op : ∀ᵐ ω ∂P, path ω = (Z_Lp ω : 𝒞 →L[ℝ] ℰ)) :
    ∃ hm : MemLp (fun ω ↦ ⟪path ω c, e⟫) 2 P, hm.toLp _ ∈ S := by
  let fLp := (evalCompactOpCLM c e).compLp Z_Lp
  have hae : (fun ω ↦ ⟪path ω c, e⟫) =ᵐ[P] fLp := by
    filter_upwards [hae_op, (evalCompactOpCLM c e).coeFn_compLp Z_Lp] with ω h1 h2
    rw [h2, evalCompactOpCLM_apply, h1]
  have hm : MemLp (fun ω ↦ ⟪path ω c, e⟫) 2 P := (Lp.memLp fLp).ae_eq hae.symm
  have heq : hm.toLp _ = fLp := Lp.ext (hm.coeFn_toLp.trans hae)
  exact ⟨hm, (congrArg (· ∈ S) heq).mpr hf_memS⟩

/-- Every pointwise scalar pairing `ω ↦ ⟪decoupledBlockPath ... ω u c, e⟫` belongs to the closed
centered decoupled second Wiener chaos subspace `decoupledSecondChaosSubmodule`. -/
theorem decoupledBlockPath_eval_mem_secondChaos {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) (c e : L2Freq d) :
    ∃ hm : MemLp (fun ω ↦ ⟪decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω u c, e⟫) 2 P,
      hm.toLp _ ∈ decoupledSecondChaosSubmodule hW1 hW2 := by
  let _ := hW1.isProbabilityMeasure
  let st := stateOfModel M Λ jN jQ jM
  let F := statePullbackFlattening st u
  let hSch := state_schatten_ex st u
  refine evalCompactOpCLM_compLp_mem_of_ae (decoupledChaosLp hW1 hW2 hindep F hSch)
    (fun ω ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω u) c e
    (mem_decoupledSecondChaos_eval_decoupledChaosOperator hW1 hW2 hindep F hSch c e) ?_
  filter_upwards [decoupledBlockPath_ae_eq hW1 hW2 hindep M ass Λ jN jQ jM u] with ω hω
  exact hω.trans (stateDecoupledX_coe_eq_lp hW1 hW2 hindep st u ω)

/-- Every pointwise scalar pairing `ω ↦ ⟪wickBlockPath ... ω u c, e⟫` belongs to the closed
centered same-family second Wiener chaos subspace `wickSecondChaosSubmodule`. -/
theorem wickBlockPath_eval_mem_secondChaos {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) (c e : L2Freq d) :
    ∃ hm : MemLp (fun ω ↦ ⟪wickBlockPath hW M ass Λ jN jQ jM ω u c, e⟫) 2 P,
      hm.toLp _ ∈ wickSecondChaosSubmodule hW := by
  let _ := hW.isProbabilityMeasure
  let st := stateOfModel M Λ jN jQ jM
  let F := statePullbackFlattening st u
  let hSch := state_schatten_ex st u
  refine evalCompactOpCLM_compLp_mem_of_ae (wickChaosLp hW F hSch)
    (fun ω ↦ wickBlockPath hW M ass Λ jN jQ jM ω u) c e
    (mem_wickSecondChaos_eval_wickChaosOperator hW F hSch c e) ?_
  filter_upwards [wickBlockPath_ae_eq hW M ass Λ jN jQ jM u] with ω hω
  exact hω.trans (stateWickX_coe_eq_lp hW st u ω)

end Papers.arxiv_2606_26065
