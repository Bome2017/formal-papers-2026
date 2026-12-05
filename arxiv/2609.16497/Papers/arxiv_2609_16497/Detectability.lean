module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.Contamination

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Detectability Threshold, Unimodality, and Scale-Resolved Dimension

This module formalizes Lemma 6.3, Appendix A, and Corollary 6.4 of Lubukayi and Ntolo
(`arXiv:2609.16497v1`): the rational reparametrization of the normal normalized eigenvalue
`s_N(σ)` in terms of `u = w^2 / (w^2 + σ^2)`, its unimodality on `(0, ∞)` with boundary limits
`1` at `0⁺` and `+∞`, the exact critical contrast detectability threshold `χ_crit(q)`, special
closed-form values for filaments (`q = 2`) and walls (`q = 1`), the unique critical closing scale
`σ_*`, and the three-regime scale-resolved dimension transition `d → m → d`.

## Main declarations

- `lemma_6_3_u_parametrization`: exact algebraic reparametrization of `normalNormSpectrum` in
  terms of `u = w^2 / (w^2 + σ^2) ∈ (0, 1)` and `χ' = (η / (ρ_b * w^q)) / (2π)^{q/2}`.
- `lemma_6_3_unimodal`: existence and uniqueness of the minimizer `σ_0 > 0` of
  `normalNormSpectrum q η ρ_b w` on `(0, ∞)`, strict monotonicity on `(0, σ_0]` and `[σ_0, ∞)`,
  and boundary limits `1` at `0⁺` and `+∞`.
- `lemma_6_3_detectability_iff`: exact equivalence between nonemptiness of the sub-half
  detectability window `{σ > 0 | s_N(σ) < 1 / 2}` and `critContrast q < η / (ρ_b * w^q)`.
- `lemma_6_3_critContrast_two`, `lemma_6_3_critContrast_one`: exact evaluations
  `critContrast 2 = 16 * π` and `critContrast 1 = (3 / 2) * sqrt(12 * π)`.
- `lemma_6_3_closingScale`: at critical contrast `η / (ρ_b * w^q) = critContrast q`,
  `s_N(σ) ≤ 1 / 2` holds on `(0, ∞)` iff `σ = closingScale w q`, with
  `s_N(closingScale w q) = 1 / 2`.
- `cor_6_4_scale_resolved_dim`: three-regime scale transition `d → m → d` for the count of
  normalized eigenvalues strictly exceeding `1 / 2` across `(0, σ_-)`, `(σ_-, σ_+)`, and `(σ_+, ∞)`.

## Source correspondence

- Section 6, Lemma 6.3 and Appendix A (`main.tex:391-415`, `632-682`):
  `lemma_6_3_u_parametrization`, `lemma_6_3_unimodal`, `lemma_6_3_detectability_iff`,
  `lemma_6_3_critContrast_two`, `lemma_6_3_critContrast_one`, `lemma_6_3_closingScale`.
- Section 6, Corollary 6.4 (`main.tex:417-424`): `cor_6_4_scale_resolved_dim`.

## Formalization Notes

- Appendix A (`main.tex:643`) prints `1 + χ' u^{p+1} / (1 + χ' u^p)` instead of
  `(1 + χ' u^{p+1}) / (1 + χ' u^p)`; `lemma_6_3_u_parametrization` establishes the exact rational
  expression used in the derivative calculation (`main.tex:649-655`).
- Equation (13) (`main.tex:406`) writes `(2π)^{q/2} / (q + 2) * [2(q + 2)/q]^{q/2}` instead of
  `((2π)^{q/2} * (q + 2) / 2) * [2(q + 2)/q]^{q/2}`, and `main.tex:409` prints `3 * sqrt(12π)`
  instead of `(3 / 2) * sqrt(12π)` at `q = 1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. Internal Helpers for Reparametrization, Derivatives, and Diagonal Spectra -/

section DetectabilityHelpers

private def reducedContrast (q : ℕ) (η ρ_b w : ℝ) : ℝ :=
  (η / (ρ_b * w ^ q)) / (2 * Real.pi) ^ ((q : ℝ) / 2)

private lemma reducedContrast_pos {q : ℕ} {η ρ_b w : ℝ} (hη : 0 < η) (hρ : 0 < ρ_b)
    (hw : 0 < w) : 0 < reducedContrast q η ρ_b w := by
  dsimp only [reducedContrast]
  positivity

private def uOfScale (w σ : ℝ) : ℝ :=
  w ^ 2 / (w ^ 2 + σ ^ 2)

private lemma uOfScale_mem_Ioo {w σ : ℝ} (hw : 0 < w) (hσ : 0 < σ) :
    uOfScale w σ ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [uOfScale]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [sq_pos_of_pos hσ]

private lemma uOfScale_strictAntiOn {w : ℝ} (hw : 0 < w) :
    StrictAntiOn (uOfScale w) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only [uOfScale]
  have hden : w ^ 2 + σ₁ ^ 2 < w ^ 2 + σ₂ ^ 2 := by nlinarith [hσ₁.out, hσ₂.out]
  exact div_lt_div_of_pos_left (sq_pos_of_pos hw) (by positivity [hσ₁.out]) hden

private lemma uOfScale_surj_Ioo {w u : ℝ} (hw : 0 < w) (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ σ : ℝ, 0 < σ ∧ uOfScale w σ = u := by
  refine ⟨w * Real.sqrt ((1 - u) / u), by positivity [sub_pos.mpr hu1], ?_⟩
  dsimp only [uOfScale]
  rw [mul_pow, Real.sq_sqrt (by positivity [sub_pos.mpr hu1])]
  have hu0' : u ≠ 0 := hu0.ne'
  have hw0 : w ≠ 0 := hw.ne'
  field_simp
  ring

private def normalSpecOfU (p χ' u : ℝ) : ℝ :=
  (1 + χ' * u ^ (p + 1)) / (1 + χ' * u ^ p)

private lemma normalSpecOfU_continuousOn {p χ' : ℝ} (hp : 0 < p) (hχ' : 0 < χ') :
    ContinuousOn (normalSpecOfU p χ') (Set.Ici 0) := by
  intro u hu
  have h1 : ContinuousAt (fun x : ℝ ↦ 1 + χ' * x ^ (p + 1)) u :=
    continuousAt_const.add
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by linarith))))
  have h2 : ContinuousAt (fun x : ℝ ↦ 1 + χ' * x ^ p) u :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le)))
  have hden : 1 + χ' * u ^ p ≠ 0 := by
    have : 0 ≤ u ^ p := Real.rpow_nonneg hu p
    linarith [mul_nonneg hχ'.le this]
  exact (h1.div h2 hden).continuousWithinAt

private def derivPoly (p χ' u : ℝ) : ℝ :=
  (p + 1) * u - p + χ' * u ^ (p + 1)

private lemma derivPoly_strictMonoOn {p χ' : ℝ} (hp : 0 < p) (hχ' : 0 < χ') :
    StrictMonoOn (derivPoly p χ') (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only [derivPoly]
  have hlin : (p + 1) * u₁ - p < (p + 1) * u₂ - p := by nlinarith
  have hpow : χ' * u₁ ^ (p + 1) < χ' * u₂ ^ (p + 1) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu₁ hlt (by linarith)) hχ'
  linarith

private lemma derivPoly_continuousOn {p χ' : ℝ} (hp : 0 < p) :
    ContinuousOn (derivPoly p χ') (Set.Icc 0 1) := by
  have hc : Continuous fun u : ℝ ↦ (p + 1) * u - p + χ' * u ^ (p + 1) :=
    ((continuous_const.mul continuous_id).sub continuous_const).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))
  exact hc.continuousOn

private lemma exists_unique_root_derivPoly {p χ' : ℝ} (hp : 0 < p) (hχ' : 0 < χ') :
    ∃ u₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ u ∈ Set.Ioo (0 : ℝ) u₀, derivPoly p χ' u < 0) ∧
      (∀ u ∈ Set.Ioo u₀ 1, 0 < derivPoly p χ' u) := by
  have h0 : derivPoly p χ' 0 < 0 := by
    dsimp only [derivPoly]
    rw [Real.zero_rpow (by linarith)]
    linarith
  have h1 : 0 < derivPoly p χ' 1 := by
    dsimp only [derivPoly]
    rw [Real.one_rpow]
    linarith
  have hivt := intermediate_value_Icc (f := derivPoly p χ') (zero_le_one : (0 : ℝ) ≤ 1)
    (derivPoly_continuousOn hp)
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hivt ⟨h0.le, h1.le⟩
  have hu₀_pos : 0 < u₀ := by
    rcases hu₀_mem.1.eq_or_lt with rfl | hpos
    · linarith
    · exact hpos
  have hu₀_lt_one : u₀ < 1 := by
    rcases hu₀_mem.2.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hmono := derivPoly_strictMonoOn hp hχ'
  refine ⟨u₀, ⟨hu₀_pos, hu₀_lt_one⟩, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← hu₀_eq]
    exact hmono hu.1.le hu₀_pos.le hu.2
  · rw [← hu₀_eq]
    exact hmono hu₀_pos.le (hu₀_pos.trans hu.1).le hu.1

private lemma hasDerivAt_normalSpecOfU {p χ' u : ℝ} (_hp : 0 < p) (hχ' : 0 < χ') (hu : 0 < u) :
    HasDerivAt (normalSpecOfU p χ')
      (χ' * u ^ (p - 1) * derivPoly p χ' u / (1 + χ' * u ^ p) ^ 2) u := by
  have hrp1 : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) ((p + 1) * u ^ (p + 1 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hrp0 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + χ' * x ^ (p + 1))
      (χ' * ((p + 1) * u ^ (p + 1 - 1))) u := by
    simpa using (hrp1.const_mul χ').const_add 1
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + χ' * x ^ p) (χ' * (p * u ^ (p - 1))) u := by
    simpa using (hrp0.const_mul χ').const_add 1
  have hden : 1 + χ' * u ^ p ≠ 0 := by
    have : 0 < u ^ p := Real.rpow_pos_of_pos hu p
    linarith [mul_pos hχ' this]
  convert hd1.div hd2 hden using 1
  · rfl
  · have hup : u ^ p = u ^ (p - 1) * u := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add_one hu.ne']
    have hup1 : u ^ (p + 1) = u ^ (p - 1) * u ^ 2 := by
      conv_lhs => rw [show p + 1 = (p - 1) + 2 by ring]
      rw [Real.rpow_add hu, Real.rpow_two]
    dsimp only [derivPoly]
    rw [add_sub_cancel_right, hup, hup1]
    ring

private lemma normalSpecOfU_monotone_pieces {p χ' : ℝ} (hp : 0 < p) (hχ' : 0 < χ') :
    ∃ u₀ ∈ Set.Ioo (0 : ℝ) 1,
      StrictAntiOn (normalSpecOfU p χ') (Set.Ioc 0 u₀) ∧
      StrictMonoOn (normalSpecOfU p χ') (Set.Ico u₀ 1) := by
  obtain ⟨u₀, hu₀, hneg, hpos⟩ := exists_unique_root_derivPoly hp hχ'
  have hcont := normalSpecOfU_continuousOn hp hχ'
  refine ⟨u₀, hu₀, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioc 0 u₀)
      (hcont.mono fun _ h ↦ h.1.le) fun u hu ↦ ?_
    rw [interior_Ioc] at hu
    have hd := hasDerivAt_normalSpecOfU hp hχ' hu.1
    rw [hd.deriv]
    have hnum : χ' * u ^ (p - 1) * derivPoly p χ' u < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hχ' (Real.rpow_pos_of_pos hu.1 _)) (hneg u hu)
    have hden : 0 < (1 + χ' * u ^ p) ^ 2 := by
      have : 0 < u ^ p := Real.rpow_pos_of_pos hu.1 p
      positivity
    exact div_neg_of_neg_of_pos hnum hden
  · refine strictMonoOn_of_deriv_pos (convex_Ico u₀ 1)
      (hcont.mono fun _ h ↦ (hu₀.1.trans_le h.1).le) fun u hu ↦ ?_
    rw [interior_Ico] at hu
    have hu_pos : 0 < u := hu₀.1.trans hu.1
    have hd := hasDerivAt_normalSpecOfU hp hχ' hu_pos
    rw [hd.deriv]
    have hnum : 0 < χ' * u ^ (p - 1) * derivPoly p χ' u :=
      mul_pos (mul_pos hχ' (Real.rpow_pos_of_pos hu_pos _)) (hpos u hu)
    have hden : 0 < (1 + χ' * u ^ p) ^ 2 := by
      have : 0 < u ^ p := Real.rpow_pos_of_pos hu_pos p
      positivity
    exact div_pos hnum hden

private def halfExcessProfile (p u : ℝ) : ℝ :=
  u ^ p * (1 - 2 * u)

private def critU (p : ℝ) : ℝ :=
  p / (2 * (p + 1))

private lemma halfExcessProfile_le_critU {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    halfExcessProfile p u ≤ halfExcessProfile p (critU p) ∧
      (halfExcessProfile p u = halfExcessProfile p (critU p) ↔ u = critU p) := by
  have hcrit_pos : 0 < critU p := by dsimp only [critU]; positivity
  have hcrit_half : critU p < 1 / 2 := by
    dsimp only [critU]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcrit_val_pos : 0 < halfExcessProfile p (critU p) := by
    dsimp only [halfExcessProfile]
    exact mul_pos (Real.rpow_pos_of_pos hcrit_pos p) (by linarith)
  by_cases hu_half : 1 / 2 ≤ u
  · have hnonpos : halfExcessProfile p u ≤ 0 := by
      dsimp only [halfExcessProfile]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.le p) (by linarith)
    exact ⟨hnonpos.trans hcrit_val_pos.le,
      ⟨fun heq ↦ absurd (heq ▸ hnonpos) (not_le_of_gt hcrit_val_pos),
       fun heq ↦ absurd (heq ▸ hu_half) (not_le_of_gt hcrit_half)⟩⟩
  · push Not at hu_half
    have h12u : 0 < 1 - 2 * u := by linarith
    have hw1 : 0 < p / (p + 1) := by positivity
    have hw2 : 0 < 1 / (p + 1) := by positivity
    have hw_sum : p / (p + 1) + 1 / (p + 1) = 1 := by
      have hp1 : p + 1 ≠ 0 := by linarith
      field_simp
    have ha1 : 0 < 2 * u / p := by positivity
    have hscale : ∀ x : ℝ, 0 < x → x < 1 / 2 →
        halfExcessProfile p x =
          (p / 2) ^ p * ((2 * x / p) ^ (p / (p + 1)) * (1 - 2 * x) ^ (1 / (p + 1))) ^ (p + 1) := by
      intro x hx hx12
      have hp1 : p + 1 ≠ 0 := by linarith
      have hx_sub : 0 < 1 - 2 * x := by linarith
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx_sub.le _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hx_sub.le,
        div_mul_cancel₀ _ hp1, one_div_mul_cancel hp1, Real.rpow_one,
        ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      have harg : (p / 2) * (2 * x / p) = x := by
        have hp0 : p ≠ 0 := hp.ne'
        field_simp
      rw [harg]
      rfl
    have hcrit_amgm :
        (2 * critU p / p) ^ (p / (p + 1)) * (1 - 2 * critU p) ^ (1 / (p + 1)) = 1 / (p + 1) := by
      have hp0 : p ≠ 0 := hp.ne'
      have hp1 : p + 1 ≠ 0 := by linarith
      have heq1 : 2 * critU p / p = 1 / (p + 1) := by
        dsimp only [critU]; field_simp
      have heq2 : 1 - 2 * critU p = 1 / (p + 1) := by
        dsimp only [critU]; field_simp; ring
      rw [heq1, heq2, ← Real.rpow_add (by positivity), hw_sum, Real.rpow_one]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le ha1.le h12u.le hw_sum
    have harith : (p / (p + 1)) * (2 * u / p) + (1 / (p + 1)) * (1 - 2 * u) = 1 / (p + 1) := by
      have hp0 : p ≠ 0 := hp.ne'
      have hp1 : p + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [harith] at hamgm
    have hgm_nonneg : 0 ≤ (2 * u / p) ^ (p / (p + 1)) * (1 - 2 * u) ^ (1 / (p + 1)) := by
      positivity
    have hrpow_le := Real.rpow_le_rpow hgm_nonneg hamgm (by linarith : 0 ≤ p + 1)
    have hle : halfExcessProfile p u ≤ halfExcessProfile p (critU p) := by
      rw [hscale u hu hu_half, hscale (critU p) hcrit_pos hcrit_half, hcrit_amgm]
      exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by positivity) p)
    refine ⟨hle, ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩⟩
    rw [hscale u hu hu_half, hscale (critU p) hcrit_pos hcrit_half, hcrit_amgm] at heq
    have hp_pos : 0 < (p / 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hrpow_eq := mul_left_cancel₀ hp_pos.ne' heq
    have hbase_eq := (Real.rpow_left_inj hgm_nonneg (by positivity) (by linarith : p + 1 ≠ 0)).mp
      hrpow_eq
    conv_rhs at hbase_eq => rw [← harith]
    have heq_vars :=
      (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2 ha1.le h12u.le hw_sum).mp hbase_eq
    have hp0 : p ≠ 0 := hp.ne'
    dsimp only [critU]
    rw [div_eq_iff hp0] at heq_vars
    apply eq_div_of_mul_eq (by positivity)
    linarith

private lemma reducedContrast_mul_crit_eq_one {q : ℕ} (hq : 1 ≤ q) :
    ((critContrast q) / (2 * Real.pi) ^ ((q : ℝ) / 2)) *
      halfExcessProfile ((q : ℝ) / 2) (critU ((q : ℝ) / 2)) = 1 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  rw [critContrast_def]
  dsimp only [halfExcessProfile, critU]
  have h1 : (2 * Real.pi) ^ ((q : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hdiv : ((2 * Real.pi) ^ ((q : ℝ) / 2) * ((q : ℝ) + 2) / 2) *
      (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ ((q : ℝ) / 2) =
      (((q : ℝ) + 2) / 2) * (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) := by
    field_simp
  rw [hdiv]
  have hu_eq : (q : ℝ) / 2 / (2 * ((q : ℝ) / 2 + 1)) = (q : ℝ) / (2 * ((q : ℝ) + 2)) := by
    field_simp
  have h12u : 1 - 2 * ((q : ℝ) / (2 * ((q : ℝ) + 2))) = 2 / ((q : ℝ) + 2) := by
    have hq2 : (q : ℝ) + 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hu_eq, h12u]
  have hinv : (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) *
      ((q : ℝ) / (2 * ((q : ℝ) + 2))) ^ ((q : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hq2 : (q : ℝ) + 2 ≠ 0 := by linarith
    have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hcancel : (2 * ((q : ℝ) + 2) / (q : ℝ)) * ((q : ℝ) / (2 * ((q : ℝ) + 2))) = 1 := by
      field_simp
    rw [hcancel, Real.one_rpow]
  have hq2 : (q : ℝ) + 2 ≠ 0 := by linarith
  calc (((q : ℝ) + 2) / 2) * (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) *
        (((q : ℝ) / (2 * ((q : ℝ) + 2))) ^ ((q : ℝ) / 2) * (2 / ((q : ℝ) + 2)))
      = (((q : ℝ) + 2) / 2 * (2 / ((q : ℝ) + 2))) *
          ((2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) *
            ((q : ℝ) / (2 * ((q : ℝ) + 2))) ^ ((q : ℝ) / 2)) := by ring
    _ = 1 := by
          have hq_half : ((q : ℝ) + 2) / 2 * (2 / ((q : ℝ) + 2)) = 1 := by field_simp
          rw [hq_half, hinv, mul_one]

private lemma uOfScale_closingScale {w : ℝ} {q : ℕ} (hq : 1 ≤ q) (hw : 0 < w) :
    uOfScale w (closingScale w q) = critU ((q : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  rw [closingScale_def]
  dsimp only [uOfScale, critU]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hw0 : w ≠ 0 := hw.ne'
  have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hq2 : (q : ℝ) + 2 ≠ 0 := by linarith
  have hq4 : (q : ℝ) + 4 ≠ 0 := by linarith
  field_simp
  ring

end DetectabilityHelpers

/-! ### 2. Lemma 6.3, Appendix A, and Corollary 6.4 -/

section DetectabilityTheorems

/-- Exact rational reparametrization of the normal normalized eigenvalue `normalNormSpectrum` in
terms of `u = w^2 / (w^2 + σ^2) ∈ (0, 1)` and `χ' = (η / (ρ_b * w^q)) / (2π)^{q/2}`. -/
theorem lemma_6_3_u_parametrization {q : ℕ} (hq : 1 ≤ q) {η ρ_b w σ : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w) (hσ : 0 < σ) :
    let u := w ^ 2 / (w ^ 2 + σ ^ 2)
    let χ' := (η / (ρ_b * w ^ q)) / (2 * Real.pi) ^ ((q : ℝ) / 2)
    u ∈ Set.Ioo (0 : ℝ) 1 ∧
      normalNormSpectrum q η ρ_b w σ =
        (1 + χ' * u ^ ((q : ℝ) / 2 + 1)) / (1 + χ' * u ^ ((q : ℝ) / 2)) := by
  dsimp only
  refine ⟨uOfScale_mem_Ioo hw hσ, ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  rw [normalNormSpectrum_def, contaminationContrast_def]
  have hpi_w : 0 < 2 * Real.pi * w ^ 2 := by positivity
  have hpow_w : (2 * Real.pi * w ^ 2) ^ ((q : ℝ) / 2) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) * w ^ q := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg w), ← Real.rpow_natCast w 2,
      ← Real.rpow_mul hw.le, ← Real.rpow_natCast w q]
    congr 2; ring
  have hpow_ws : (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ ((q : ℝ) / 2) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) * w ^ q /
        (w ^ 2 / (w ^ 2 + σ ^ 2)) ^ ((q : ℝ) / 2) := by
    rw [show 2 * Real.pi * (w ^ 2 + σ ^ 2) =
          (2 * Real.pi * w ^ 2) / (w ^ 2 / (w ^ 2 + σ ^ 2)) by field_simp,
      Real.div_rpow hpi_w.le (by positivity), hpow_w]
  rw [hpow_ws, Real.rpow_add_one (by positivity)]
  have h1 : (2 * Real.pi) ^ ((q : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h2 : (w ^ 2 / (w ^ 2 + σ ^ 2)) ^ ((q : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h3 : w ^ q ≠ 0 := pow_ne_zero q hw.ne'
  have h4 : ρ_b ≠ 0 := hρ.ne'
  have h5 : η ≠ 0 := hη.ne'
  have h6 : w ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have h7 : ρ_b * (2 * Real.pi) ^ ((q : ℝ) / 2) * w ^ q +
      η * (w ^ 2 / (w ^ 2 + σ ^ 2)) ^ ((q : ℝ) / 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma normalNormSpectrum_lt_half_iff_u {q : ℕ} {η ρ_b w σ : ℝ} (hq : 1 ≤ q)
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w) (hσ : 0 < σ) :
    normalNormSpectrum q η ρ_b w σ < 1 / 2 ↔
      1 < reducedContrast q η ρ_b w * halfExcessProfile ((q : ℝ) / 2) (uOfScale w σ) := by
  have hχ' : 0 < reducedContrast q η ρ_b w := reducedContrast_pos hη hρ hw
  have hu := uOfScale_mem_Ioo hw hσ
  have hden : 0 < 1 + reducedContrast q η ρ_b w * uOfScale w σ ^ ((q : ℝ) / 2) := by
    have : 0 < uOfScale w σ ^ ((q : ℝ) / 2) := Real.rpow_pos_of_pos hu.1 _
    linarith [mul_pos hχ' this]
  dsimp only [reducedContrast, uOfScale] at hden
  have hup1 : uOfScale w σ ^ ((q : ℝ) / 2 + 1) =
      uOfScale w σ ^ ((q : ℝ) / 2) * uOfScale w σ :=
    Real.rpow_add_one hu.1.ne' _
  dsimp only [uOfScale] at hup1
  have hparam := (lemma_6_3_u_parametrization hq hη hρ hw hσ).2
  rw [hparam, div_lt_div_iff₀ hden (by norm_num)]
  dsimp only [halfExcessProfile, reducedContrast, uOfScale]
  rw [hup1]
  constructor <;> intro h <;> linarith

private lemma normalNormSpectrum_le_half_iff_u {q : ℕ} {η ρ_b w σ : ℝ} (hq : 1 ≤ q)
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w) (hσ : 0 < σ) :
    normalNormSpectrum q η ρ_b w σ ≤ 1 / 2 ↔
      1 ≤ reducedContrast q η ρ_b w * halfExcessProfile ((q : ℝ) / 2) (uOfScale w σ) := by
  have hχ' : 0 < reducedContrast q η ρ_b w := reducedContrast_pos hη hρ hw
  have hu := uOfScale_mem_Ioo hw hσ
  have hden : 0 < 1 + reducedContrast q η ρ_b w * uOfScale w σ ^ ((q : ℝ) / 2) := by
    have : 0 < uOfScale w σ ^ ((q : ℝ) / 2) := Real.rpow_pos_of_pos hu.1 _
    linarith [mul_pos hχ' this]
  dsimp only [reducedContrast, uOfScale] at hden
  have hup1 : uOfScale w σ ^ ((q : ℝ) / 2 + 1) =
      uOfScale w σ ^ ((q : ℝ) / 2) * uOfScale w σ :=
    Real.rpow_add_one hu.1.ne' _
  dsimp only [uOfScale] at hup1
  have hparam := (lemma_6_3_u_parametrization hq hη hρ hw hσ).2
  rw [hparam, div_le_div_iff₀ hden (by norm_num)]
  dsimp only [halfExcessProfile, reducedContrast, uOfScale]
  rw [hup1]
  constructor <;> intro h <;> linarith

/-- Unimodality and boundary asymptotics of `normalNormSpectrum q η ρ_b w` on `(0, ∞)`: there
exists a unique minimizer `σ_0 > 0` such that `normalNormSpectrum q η ρ_b w` is strictly decreasing
on `(0, σ_0]` and strictly increasing on `[σ_0, ∞)`, approaching `1` as `σ → 0⁺` and `σ → ∞`. -/
theorem lemma_6_3_unimodal {q : ℕ} (hq : 1 ≤ q) {η ρ_b w : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w) :
    (∃! σ_0 : ℝ, 0 < σ_0 ∧
      StrictAntiOn (normalNormSpectrum q η ρ_b w) (Set.Ioc 0 σ_0) ∧
      StrictMonoOn (normalNormSpectrum q η ρ_b w) (Set.Ici σ_0)) ∧
    Tendsto (normalNormSpectrum q η ρ_b w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto (normalNormSpectrum q η ρ_b w) atTop (nhds 1) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have hp : 0 < (q : ℝ) / 2 := by positivity
  have hχ' : 0 < reducedContrast q η ρ_b w := reducedContrast_pos hη hρ hw
  have heq_on : ∀ {σ : ℝ}, 0 < σ →
      normalNormSpectrum q η ρ_b w σ =
        normalSpecOfU ((q : ℝ) / 2) (reducedContrast q η ρ_b w) (uOfScale w σ) := fun hσ ↦
    (lemma_6_3_u_parametrization hq hη hρ hw hσ).2
  obtain ⟨u₀, hu₀, hanti_u, hmono_u⟩ := normalSpecOfU_monotone_pieces hp hχ'
  obtain ⟨σ₀, hσ₀_pos, hσ₀_eq⟩ := uOfScale_surj_Ioo hw hu₀.1 hu₀.2
  have hu_anti := uOfScale_strictAntiOn hw
  have hanti_σ : StrictAntiOn (normalNormSpectrum q η ρ_b w) (Set.Ioc 0 σ₀) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hlt
    rw [heq_on hσ₁.1, heq_on hσ₂.1]
    have hu₁₂ : uOfScale w σ₂ < uOfScale w σ₁ := hu_anti hσ₁.1 hσ₂.1 hlt
    have hu₂_ge : u₀ ≤ uOfScale w σ₂ := by
      rw [← hσ₀_eq]
      rcases hσ₂.2.eq_or_lt with rfl | hlt₂
      · exact le_rfl
      · exact (hu_anti hσ₂.1 hσ₀_pos hlt₂).le
    have hu₂_lt : uOfScale w σ₂ < 1 := (uOfScale_mem_Ioo hw hσ₂.1).2
    have hu₁_lt : uOfScale w σ₁ < 1 := (uOfScale_mem_Ioo hw hσ₁.1).2
    exact hmono_u ⟨hu₂_ge, hu₂_lt⟩ ⟨hu₂_ge.trans hu₁₂.le, hu₁_lt⟩ hu₁₂
  have hmono_σ : StrictMonoOn (normalNormSpectrum q η ρ_b w) (Set.Ici σ₀) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hlt
    have hσ₁_pos : 0 < σ₁ := hσ₀_pos.trans_le hσ₁
    have hσ₂_pos : 0 < σ₂ := hσ₁_pos.trans hlt
    rw [heq_on hσ₁_pos, heq_on hσ₂_pos]
    have hu₂₁ : uOfScale w σ₂ < uOfScale w σ₁ := hu_anti hσ₁_pos hσ₂_pos hlt
    have hu₁_le : uOfScale w σ₁ ≤ u₀ := by
      rw [← hσ₀_eq]
      rcases hσ₁.eq_or_lt with rfl | hgt₁
      · exact le_rfl
      · exact (hu_anti hσ₀_pos hσ₁_pos hgt₁).le
    have hu₂_pos : 0 < uOfScale w σ₂ := (uOfScale_mem_Ioo hw hσ₂_pos).1
    exact hanti_u ⟨hu₂_pos, hu₂₁.le.trans hu₁_le⟩ ⟨hu₂_pos.trans hu₂₁, hu₁_le⟩ hu₂₁
  refine ⟨⟨σ₀, ⟨hσ₀_pos, hanti_σ, hmono_σ⟩, ?_⟩, ?_, ?_⟩
  · rintro σ₁ ⟨hσ₁_pos, hanti₁, hmono₁⟩
    by_contra hne
    rcases lt_trichotomy σ₁ σ₀ with hlt | rfl | hgt
    · have h1 : normalNormSpectrum q η ρ_b w σ₁ < normalNormSpectrum q η ρ_b w σ₀ :=
        hmono₁ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlt.le) hlt
      have h2 : normalNormSpectrum q η ρ_b w σ₀ < normalNormSpectrum q η ρ_b w σ₁ :=
        hanti_σ ⟨hσ₁_pos, hlt.le⟩ ⟨hσ₀_pos, le_rfl⟩ hlt
      linarith
    · exact hne rfl
    · have h1 : normalNormSpectrum q η ρ_b w σ₁ < normalNormSpectrum q η ρ_b w σ₀ :=
        hanti₁ ⟨hσ₀_pos, hgt.le⟩ ⟨hσ₁_pos, le_rfl⟩ hgt
      have h2 : normalNormSpectrum q η ρ_b w σ₀ < normalNormSpectrum q η ρ_b w σ₁ :=
        hmono_σ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
      linarith
  · have hcont_u : ContinuousAt (normalSpecOfU ((q : ℝ) / 2) (reducedContrast q η ρ_b w)) 1 :=
      (normalSpecOfU_continuousOn hp hχ').continuousAt (Ici_mem_nhds zero_lt_one)
    have hval1 : normalSpecOfU ((q : ℝ) / 2) (reducedContrast q η ρ_b w) 1 = 1 := by
      dsimp only [normalSpecOfU]
      rw [Real.one_rpow, Real.one_rpow]
      have hden : 1 + reducedContrast q η ρ_b w * 1 ≠ 0 := by linarith
      field_simp
    rw [ContinuousAt, hval1] at hcont_u
    have hu_lim0 : Tendsto (uOfScale w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (uOfScale w) 0 :=
        continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) (by positivity)
      have h0 : uOfScale w 0 = 1 := by
        dsimp only [uOfScale]; have hw0 : w ≠ 0 := hw.ne'; field_simp; ring
      rw [ContinuousAt, h0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine (hcont_u.comp hu_lim0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (heq_on hσ).symm
  · have hcont_u :
        ContinuousWithinAt (normalSpecOfU ((q : ℝ) / 2) (reducedContrast q η ρ_b w))
          (Set.Ici 0) 0 :=
      normalSpecOfU_continuousOn hp hχ' 0 le_rfl
    have hval0 : normalSpecOfU ((q : ℝ) / 2) (reducedContrast q η ρ_b w) 0 = 1 := by
      dsimp only [normalSpecOfU]
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      norm_num
    rw [ContinuousWithinAt, hval0] at hcont_u
    have hu_lim_inf : Tendsto (uOfScale w) atTop (nhdsWithin 0 (Set.Ici 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun σ ↦ by
        change 0 ≤ w ^ 2 / (w ^ 2 + σ ^ 2); positivity⟩
      have hden_inf : Tendsto (fun σ : ℝ ↦ w ^ 2 + σ ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop (w ^ 2) (tendsto_pow_atTop (by norm_num))
      change Tendsto (fun σ : ℝ ↦ w ^ 2 / (w ^ 2 + σ ^ 2)) atTop (nhds 0)
      simpa using tendsto_const_nhds.div_atTop hden_inf
    refine (hcont_u.comp hu_lim_inf).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact (heq_on hσ).symm

/-- Exact critical contrast threshold criterion: for codimension `q ≥ 1`, the sub-half
detectability window `{σ > 0 | normalNormSpectrum q η ρ_b w σ < 1 / 2}` is nonempty if and only
if `critContrast q < η / (ρ_b * w ^ q)`. -/
theorem lemma_6_3_detectability_iff {q : ℕ} (hq : 1 ≤ q) {η ρ_b w : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w) :
    {σ : ℝ | 0 < σ ∧ normalNormSpectrum q η ρ_b w σ < 1 / 2}.Nonempty ↔
      critContrast q < η / (ρ_b * w ^ q) := by
  have hp : 0 < (q : ℝ) / 2 := by positivity
  have hχ' : 0 < reducedContrast q η ρ_b w := reducedContrast_pos hη hρ hw
  have hcrit_eq :
      1 < reducedContrast q η ρ_b w * halfExcessProfile ((q : ℝ) / 2) (critU ((q : ℝ) / 2)) ↔
        critContrast q < η / (ρ_b * w ^ q) := by
    have hmul1 := reducedContrast_mul_crit_eq_one hq
    have hpi_pos : 0 < (2 * Real.pi) ^ ((q : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hhalf_pos : 0 < halfExcessProfile ((q : ℝ) / 2) (critU ((q : ℝ) / 2)) := by
      have : 0 < ((critContrast q) / (2 * Real.pi) ^ ((q : ℝ) / 2)) := by
        rw [critContrast_def]; positivity
      nlinarith
    constructor
    · intro hlt
      rw [← hmul1] at hlt
      have hdiv := lt_of_mul_lt_mul_right hlt hhalf_pos.le
      dsimp only [reducedContrast] at hdiv
      exact (div_lt_div_iff_of_pos_right hpi_pos).mp hdiv
    · intro hlt
      rw [← hmul1]
      refine mul_lt_mul_of_pos_right ?_ hhalf_pos
      dsimp only [reducedContrast]
      exact (div_lt_div_iff_of_pos_right hpi_pos).mpr hlt
  rw [← hcrit_eq]
  constructor
  · rintro ⟨σ, hσ, hlt⟩
    have hu_lt := (normalNormSpectrum_lt_half_iff_u hq hη hρ hw hσ).mp hlt
    have hu_pos : 0 < uOfScale w σ := (uOfScale_mem_Ioo hw hσ).1
    have hmax := (halfExcessProfile_le_critU hp hu_pos).1
    exact lt_of_lt_of_le hu_lt (mul_le_mul_of_nonneg_left hmax hχ'.le)
  · intro hlt
    have hclose_pos : 0 < closingScale w q := by
      rw [closingScale_def]
      exact mul_pos hw (Real.sqrt_pos.mpr (by positivity))
    refine ⟨closingScale w q, hclose_pos, ?_⟩
    rw [normalNormSpectrum_lt_half_iff_u hq hη hρ hw hclose_pos, uOfScale_closingScale hq hw]
    exact hlt

/-- Exact critical contrast threshold for filaments (`q = 2`): `critContrast 2 = 16 * π`. -/
theorem lemma_6_3_critContrast_two : critContrast 2 = 16 * Real.pi := by
  rw [critContrast_def]
  norm_num
  ring

/-- Exact critical contrast threshold for walls (`q = 1`):
`critContrast 1 = (3 / 2) * sqrt(12 * π)`. -/
theorem lemma_6_3_critContrast_one : critContrast 1 = (3 / 2) * Real.sqrt (12 * Real.pi) := by
  rw [critContrast_def, Nat.cast_one]
  have h1 : (1 + 2 : ℝ) = 3 := by norm_num
  have h2 : 2 * (3 : ℝ) / 1 = 6 := by norm_num
  rw [h1, h2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (2 * Real.pi) * 3 / 2 * Real.sqrt 6
      = (3 / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt 6) := by ring
    _ = (3 / 2) * Real.sqrt ((2 * Real.pi) * 6) := by rw [← Real.sqrt_mul (by positivity)]
    _ = (3 / 2) * Real.sqrt (12 * Real.pi) := by congr 1; exact congrArg Real.sqrt (by ring)

/-- Unique closing scale at critical contrast: when `η / (ρ_b * w ^ q) = critContrast q`,
`normalNormSpectrum q η ρ_b w σ ≤ 1 / 2` holds on `(0, ∞)` if and only if
`σ = closingScale w q`, where `normalNormSpectrum q η ρ_b w (closingScale w q) = 1 / 2`. -/
theorem lemma_6_3_closingScale {q : ℕ} (hq : 1 ≤ q) {η ρ_b w : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w)
    (hχ : η / (ρ_b * w ^ q) = critContrast q) :
    (∀ {σ : ℝ}, 0 < σ →
      (normalNormSpectrum q η ρ_b w σ ≤ 1 / 2 ↔ σ = closingScale w q)) ∧
      normalNormSpectrum q η ρ_b w (closingScale w q) = 1 / 2 := by
  have hp : 0 < (q : ℝ) / 2 := by positivity
  have hχ' : 0 < reducedContrast q η ρ_b w := reducedContrast_pos hη hρ hw
  have hred_eq : reducedContrast q η ρ_b w *
      halfExcessProfile ((q : ℝ) / 2) (critU ((q : ℝ) / 2)) = 1 := by
    dsimp only [reducedContrast]
    rw [hχ]
    exact reducedContrast_mul_crit_eq_one hq
  have hclose_pos : 0 < closingScale w q := by
    rw [closingScale_def]
    exact mul_pos hw (Real.sqrt_pos.mpr (by positivity))
  have hchar : ∀ {σ : ℝ}, 0 < σ →
      (normalNormSpectrum q η ρ_b w σ ≤ 1 / 2 ↔ σ = closingScale w q) := by
    intro σ hσ
    rw [normalNormSpectrum_le_half_iff_u hq hη hρ hw hσ]
    have hu_pos : 0 < uOfScale w σ := (uOfScale_mem_Ioo hw hσ).1
    obtain ⟨hle, heq_iff⟩ := halfExcessProfile_le_critU hp hu_pos
    have hmul_le :
        reducedContrast q η ρ_b w * halfExcessProfile ((q : ℝ) / 2) (uOfScale w σ) ≤ 1 := by
      rw [← hred_eq]
      exact mul_le_mul_of_nonneg_left hle hχ'.le
    constructor
    · intro hge
      have hmul_eq : reducedContrast q η ρ_b w *
          halfExcessProfile ((q : ℝ) / 2) (uOfScale w σ) = 1 := le_antisymm hmul_le hge
      rw [← hred_eq] at hmul_eq
      have hu_eq : uOfScale w σ = critU ((q : ℝ) / 2) :=
        heq_iff.mp (mul_left_cancel₀ hχ'.ne' hmul_eq)
      rw [← uOfScale_closingScale hq hw] at hu_eq
      exact (uOfScale_strictAntiOn hw).injOn hσ hclose_pos hu_eq
    · rintro rfl
      rw [uOfScale_closingScale hq hw, hred_eq]
  refine ⟨hchar, le_antisymm ((hchar hclose_pos).mpr rfl) ?_⟩
  by_contra hlt
  push Not at hlt
  have hnonempty : {σ : ℝ | 0 < σ ∧ normalNormSpectrum q η ρ_b w σ < 1 / 2}.Nonempty :=
    ⟨closingScale w q, hclose_pos, hlt⟩
  have hstrict := (lemma_6_3_detectability_iff hq hη hρ hw).mp hnonempty
  linarith

/-- Scale-resolved local dimension transition: above critical contrast
`critContrast (d - m) < η / (ρ_b * w ^ (d - m))`, there exist `0 < σ_minus < σ_plus` such that the
count of normalized covariance eigenvalues strictly exceeding `1 / 2` equals `d` for
`σ < σ_minus`, drops to `m` on `(σ_minus, σ_plus)`, and returns to `d` for `σ > σ_plus`. -/
theorem cor_6_4_scale_resolved_dim {d m : ℕ} (hm : m < d) {η ρ_b w : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w)
    (hχ : critContrast (d - m) < η / (ρ_b * w ^ (d - m))) :
    ∃ σ_minus σ_plus : ℝ, 0 < σ_minus ∧ σ_minus < σ_plus ∧
      ∀ {σ : ℝ}, 0 < σ →
        ∀ (hS : (Matrix.diagonal (fun i : Fin d ↦
            if i.val < m then σ ^ 2
            else σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ)).IsHermitian),
          (σ < σ_minus → dimCountAboveHalf (normalizedSpectrumInc hS σ) = d) ∧
          (σ ∈ Set.Ioo σ_minus σ_plus → dimCountAboveHalf (normalizedSpectrumInc hS σ) = m) ∧
          (σ_plus < σ → dimCountAboveHalf (normalizedSpectrumInc hS σ) = d) := by
  have hq : 1 ≤ d - m := by omega
  obtain ⟨⟨σ₀, ⟨hσ₀_pos, hanti, hmono⟩, _⟩, hlim0, hlim_inf⟩ :=
    lemma_6_3_unimodal hq hη hρ hw
  obtain ⟨σ_w, hσ_w_pos, hσ_w_lt⟩ := (lemma_6_3_detectability_iff hq hη hρ hw).mpr hχ
  have hσ₀_lt : normalNormSpectrum (d - m) η ρ_b w σ₀ < 1 / 2 := by
    rcases le_or_gt σ_w σ₀ with hle | hgt
    · rcases hle.eq_or_lt with rfl | hlt
      · exact hσ_w_lt
      · exact (hanti ⟨hσ_w_pos, hlt.le⟩ ⟨hσ₀_pos, le_rfl⟩ hlt).trans hσ_w_lt
    · exact (hmono le_rfl hgt.le hgt).trans hσ_w_lt
  have hcont_pos : ContinuousOn (normalNormSpectrum (d - m) η ρ_b w) (Set.Ioi 0) := by
    have heq : normalNormSpectrum (d - m) η ρ_b w = fun x : ℝ ↦
        (w ^ 2 + x ^ 2 / (1 + contaminationContrast (d - m) η ρ_b w x)) / (w ^ 2 + x ^ 2) :=
      funext fun x ↦ normalNormSpectrum_def _ _ _ _ x
    rw [heq]
    intro σ hσ
    have hσ_pos : 0 < σ := hσ
    have hws_pos : 0 < w ^ 2 + σ ^ 2 := by nlinarith [sq_pos_of_pos hw, sq_pos_of_pos hσ_pos]
    have hden0 : ρ_b * (2 * Real.pi * (w ^ 2 + σ ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2) ≠ 0 :=
      mul_ne_zero hρ.ne' (Real.rpow_pos_of_pos (mul_pos (by positivity) hws_pos) _).ne'
    have hc_c : ContinuousAt (contaminationContrast (d - m) η ρ_b w) σ := by
      have heqc : contaminationContrast (d - m) η ρ_b w = fun x : ℝ ↦
          η / (ρ_b * (2 * Real.pi * (w ^ 2 + x ^ 2)) ^ (((d - m : ℕ) : ℝ) / 2)) :=
        funext fun x ↦ contaminationContrast_def _ _ _ _ x
      rw [heqc]
      refine continuousAt_const.div ?_ hden0
      refine continuousAt_const.mul ?_
      exact (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))).rpow_const
        (Or.inl (mul_pos (by positivity) hws_pos).ne')
    have hc_pos : 0 < contaminationContrast (d - m) η ρ_b w σ := by
      rw [contaminationContrast_def]
      exact div_pos hη (mul_pos hρ (Real.rpow_pos_of_pos (mul_pos (by positivity) hws_pos) _))
    have h1 : ContinuousAt (fun x : ℝ ↦
        w ^ 2 + x ^ 2 / (1 + contaminationContrast (d - m) η ρ_b w x)) σ :=
      continuousAt_const.add ((continuousAt_id.pow 2).div (continuousAt_const.add hc_c)
        (by linarith))
    have h2 : ContinuousAt (fun x : ℝ ↦ w ^ 2 + x ^ 2) σ :=
      continuousAt_const.add (continuousAt_id.pow 2)
    exact (h1.div h2 hws_pos.ne').continuousWithinAt
  have h_left_exists : ∃ σ_l ∈ Set.Ioo 0 σ₀,
      1 / 2 < normalNormSpectrum (d - m) η ρ_b w σ_l := by
    have hmem1 : Set.Ioo (0 : ℝ) σ₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hσ₀_pos
    have hmem2 : {σ : ℝ | 1 / 2 < normalNormSpectrum (d - m) η ρ_b w σ} ∈
        nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      hlim0 (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨σ_l, hσ_l1, hσ_l2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem1 hmem2)
    exact ⟨σ_l, hσ_l1, hσ_l2⟩
  obtain ⟨σ_l, hσ_l_mem, hσ_l_gt⟩ := h_left_exists
  obtain ⟨σ_minus, hσ_minus_mem, hσ_minus_eq⟩ :=
    intermediate_value_Icc' hσ_l_mem.2.le
      (hcont_pos.mono fun x hx ↦ hσ_l_mem.1.trans_le hx.1)
      ⟨hσ₀_lt.le, hσ_l_gt.le⟩
  have hσ_minus_pos : 0 < σ_minus := hσ_l_mem.1.trans_le hσ_minus_mem.1
  have hσ_minus_lt_σ₀ : σ_minus < σ₀ := by
    rcases hσ_minus_mem.2.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have h_right_exists : ∃ σ_r : ℝ, σ₀ < σ_r ∧
      1 / 2 < normalNormSpectrum (d - m) η ρ_b w σ_r := by
    have hmem1 : Set.Ioi σ₀ ∈ atTop := eventually_gt_atTop σ₀
    have hmem2 : {σ : ℝ | 1 / 2 < normalNormSpectrum (d - m) η ρ_b w σ} ∈ atTop :=
      hlim_inf (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨σ_r, hσ_r1, hσ_r2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem1 hmem2)
    exact ⟨σ_r, hσ_r1, hσ_r2⟩
  obtain ⟨σ_r, hσ_r_gt, hσ_r_gt_half⟩ := h_right_exists
  obtain ⟨σ_plus, hσ_plus_mem, hσ_plus_eq⟩ :=
    intermediate_value_Icc hσ_r_gt.le
      (hcont_pos.mono fun x hx ↦ hσ₀_pos.trans_le hx.1)
      ⟨hσ₀_lt.le, hσ_r_gt_half.le⟩
  have hσ₀_lt_σ_plus : σ₀ < σ_plus := by
    rcases hσ_plus_mem.1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨σ_minus, σ_plus, hσ_minus_pos, hσ_minus_lt_σ₀.trans hσ₀_lt_σ_plus, ?_⟩
  intro σ hσ hS
  have hcount : dimCountAboveHalf (normalizedSpectrumInc hS σ) =
      (Finset.univ.filter fun i : Fin d ↦
        (1 / 2 : ℝ) < if i.val < m then 1 else normalNormSpectrum (d - m) η ρ_b w σ).card := by
    rw [dimCountAboveHalf_def]
    simp_rw [normalizedSpectrumInc_def]
    rw [diagonal_filter_card_eq hS (fun x : ℝ ↦ (1 / 2 : ℝ) < x / σ ^ 2)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hσ0 : σ ≠ 0 := hσ.ne'
    split_ifs <;> field_simp
  have h_gt_half : ∀ {s : ℝ}, 1 / 2 < s →
      (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) < if i.val < m then 1 else s).card = d := by
    intro s hs
    have huniv : (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) < if i.val < m then 1 else s) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      split_ifs
      · norm_num
      · exact hs
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have h_lt_half : ∀ {s : ℝ}, s < 1 / 2 →
      (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) < if i.val < m then 1 else s).card = m := by
    intro s hs
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) < if i.val < m then 1 else s) =
        Finset.univ.filter fun i : Fin d ↦ i.val < m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ by norm_num⟩
      · exact ⟨fun h ↦ absurd h (not_lt_of_ge hs.le), fun h ↦ absurd h hi⟩
    rw [hfilt]
    let f : Fin m → Fin d := fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm.le⟩
    have himg : (Finset.univ.filter fun i : Fin d ↦ i.val < m) = Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
      Finset.card_fin]
  refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_, fun hgt ↦ ?_⟩
  · rw [hcount]
    refine h_gt_half ?_
    rw [← hσ_minus_eq]
    exact hanti ⟨hσ, hlt.le.trans hσ_minus_lt_σ₀.le⟩ ⟨hσ_minus_pos, hσ_minus_lt_σ₀.le⟩ hlt
  · rw [hcount]
    refine h_lt_half ?_
    rcases le_or_gt σ σ₀ with hle | hgt
    · rw [← hσ_minus_eq]
      exact hanti ⟨hσ_minus_pos, hσ_minus_lt_σ₀.le⟩ ⟨hσ, hle⟩ hmem.1
    · rw [← hσ_plus_eq]
      exact hmono hgt.le hσ₀_lt_σ_plus.le hmem.2
  · rw [hcount]
    refine h_gt_half ?_
    rw [← hσ_plus_eq]
    exact hmono hσ₀_lt_σ_plus.le (hσ₀_lt_σ_plus.le.trans hgt.le) hgt

/-- Scale-resolved local dimension transition for the contamination measure: above critical
contrast `critContrast (d - m) < η / (ρ_b * w ^ (d - m))`, at any ridge point `x` of
`contaminationMeasure d m η w ρ_b`, the count of normalized eigenvalues of `localCov` strictly
exceeding `1 / 2` equals `d` on `(0, σ_minus)`, `m` on `(σ_minus, σ_plus)`, and `d` on
`(σ_plus, ∞)`. -/
theorem cor_6_4_contamination_scale_resolved_dim {d m : ℕ} (hm : m < d) {η ρ_b w : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ_b) (hw : 0 < w)
    (hχ : critContrast (d - m) < η / (ρ_b * w ^ (d - m)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, m ≤ i.val → x i = 0) :
    ∃ σ_minus σ_plus : ℝ, 0 < σ_minus ∧ σ_minus < σ_plus ∧
      ∀ {σ : ℝ}, 0 < σ →
        ∀ (hS : (localCov (normGaussianKernel d σ)
            (contaminationMeasure d m η w ρ_b) x).IsHermitian),
          (σ < σ_minus → dimCountAboveHalf (normalizedSpectrumInc hS σ) = d) ∧
          (σ ∈ Set.Ioo σ_minus σ_plus → dimCountAboveHalf (normalizedSpectrumInc hS σ) = m) ∧
          (σ_plus < σ → dimCountAboveHalf (normalizedSpectrumInc hS σ) = d) := by
  obtain ⟨σ_minus, σ_plus, hσ_minus_pos, hlt, hreg⟩ :=
    cor_6_4_scale_resolved_dim hm hη hρ hw hχ
  refine ⟨σ_minus, σ_plus, hσ_minus_pos, hlt, fun {σ} hσ hS ↦ ?_⟩
  have hlaw := thm_6_2_contamination_law hm hη hw hρ hσ hx
  dsimp only at hlaw
  have hCov : localCov (normGaussianKernel d σ) (contaminationMeasure d m η w ρ_b) x =
      Matrix.diagonal (fun i : Fin d ↦
        if i.val < m then σ ^ 2 else σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ) :=
    hlaw.2.2.1
  have hD : (Matrix.diagonal (fun i : Fin d ↦
      if i.val < m then σ ^ 2 else σ ^ 2 * normalNormSpectrum (d - m) η ρ_b w σ)).IsHermitian :=
    isHermitian_diagonal_real _
  have heig : normalizedSpectrumInc hS σ = normalizedSpectrumInc hD σ := by
    ext k
    rw [normalizedSpectrumInc_def, normalizedSpectrumInc_def,
      congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hCov hS hD) k]
  rw [heig]
  exact hreg hσ hD

end DetectabilityTheorems

end Papers.arxiv_2609_16497
