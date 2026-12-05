module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Papers.arxiv_2607_05928.ExtremalDomination
import Papers.arxiv_2607_05928.ExtremalMinimizingSeq
import Papers.arxiv_2607_05928.RadialConcentration
import Papers.arxiv_2607_05928.ReversedHerbstInequality
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Existence of Extremal Functions for the Reversed Herbst Inequality

Formalization of the existence of nonnegative extremal functions achieving the sharp variational
constant `reversedHerbstBestConstant n α p q'` for the reversed Herbst inequality on `ℝⁿ`
(`n ≥ 1`), proved under standard Lean axioms via Steps 1–4 of Section 3 in `arXiv:2607.05928v1`
using `ExtremalMinimizingSeq` and `ExtremalDomination`.

## Main declarations

- `Papers.«arxiv-2607.05928».exists_radial_reversed_herbst_extremizer`: existence of a nonnegative
  radially symmetric, radially nonincreasing function `h ∈ L^p(ℝⁿ)` (`1 ≤ n`) satisfying
  `‖h‖_{L^p(ℝⁿ)} = 1` and `‖V_α(h)‖_{L^q(ℝⁿ)} = reversedHerbstBestConstant n α p q'`.
- `Papers.«arxiv-2607.05928».exists_reversed_herbst_extremizer_negConjugate`: existence of a
  nonnegative extremal function on `negConjugate q'`.
- `Papers.«arxiv-2607.05928».exists_reversed_herbst_extremizer`: existence of a nonnegative
  extremal function with explicit `q` satisfying `1 / q + 1 / q' = 1`.
- `Papers.«arxiv-2607.05928».reversed_herbst_extremizer_witness_dim2`: concrete intended-domain
  witness instantiating Theorems 1.1 and 1.2 on `(n = 2, p = 1/5, q' = 1/2, α = 3, q = -1)`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Theorem 1.2 (`\label{Rth2}`, `L363-367`): `exists_reversed_herbst_extremizer`,
    `exists_reversed_herbst_extremizer_negConjugate`,
    `exists_radial_reversed_herbst_extremizer`.
  - Section 3, Steps 1–4 (`L774-943`):
    - Step 1 (`L777-823`, minimizing sequence, normalized weighted rearrangement, radial scaling,
      Helly selection `H_j → h` a.e., Fatou bound): `step1_normalized_weighted_rearrangement`,
      `step1_radial_dilation_invariance` (in `ExtremalMinimizingSeq`), and
      `exists_radial_reversed_herbst_extremizer`.
    - Step 2 (`L825-858`, radial monotonicity of `V_α(H_j)`, lower bound `C (1 + |x|^{α/q'-n})`,
      `(1 + |x|^{α/q'-n})^q ∈ L¹(ℝⁿ)`, dominated convergence for `V_α(H_j)^q`):
      `step2_potential_lower_bound`, `step2_integrable_envelope` (in `ExtremalDomination`).
    - Step 3 (`L859-925`, two-point finiteness, weighted `L¹` bound, reversed Hölder `τ`-bound,
      local `L^p` DCT on balls, far-field tail decay `R^{-2α/q'}`, unit `L^p` norm `‖h‖_{L^p} = 1`):
      `step3_unit_lp_norm` (in `ExtremalDomination`).
    - Step 4 (`L926-943`, Fatou optimality): closes `exists_radial_reversed_herbst_extremizer`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

private lemma helly_radial_antitone_ae {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ → ℝ}
    (hnn : ∀ j, ∀ r, 0 < r → 0 ≤ f j r) (hanti : ∀ j, AntitoneOn (f j) (Ioi 0))
    (hB : ∀ r, 0 < r → ∃ M, ∀ j, f j r ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ Measurable g ∧ g 0 = 0 ∧ (∀ r, 0 ≤ g r) ∧ AntitoneOn g (Ioi 0) ∧
      (∀ r, 0 < r → Tendsto (fun k ↦ f (φ k) r) atTop (𝓝 (g r))) ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun k ↦ f (φ k) ‖x‖) atTop (𝓝 (g ‖x‖)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let F : ℕ → ℝ → ℝ := fun j t ↦ f j (Real.exp t)
  have hF_anti : ∀ j, Antitone (F j) := fun j t₁ t₂ ht ↦
    hanti j (Real.exp_pos t₁) (Real.exp_pos t₂) (Real.exp_le_exp.2 ht)
  have hF_bd : ∀ t : ℝ, ∃ M : ℝ, ∀ j, |F j t| ≤ M := fun t ↦ by
    obtain ⟨M, hM⟩ := hB (Real.exp t) (Real.exp_pos t)
    refine ⟨max 0 M, fun j ↦ ?_⟩
    rw [abs_of_nonneg (hnn j (Real.exp t) (Real.exp_pos t))]
    exact (hM j).trans (le_max_right 0 M)
  obtain ⟨φ, G, hφ, hG_anti, hG_conv⟩ :=
    Antitone.exists_subseq_tendsto_of_pointwise_bound hF_anti hF_bd
  have hG_nn : ∀ t : ℝ, 0 ≤ G t := fun t ↦
    ge_of_tendsto (hG_conv t)
      (Eventually.of_forall fun k ↦ hnn (φ k) (Real.exp t) (Real.exp_pos t))
  have hG_meas : Measurable G :=
    measurable_of_countable_not_continuousAt hG_anti.countable_not_continuousAt
  let g : ℝ → ℝ := fun r ↦ if 0 < r then G (Real.log r) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi (hG_meas.comp Real.measurable_log) measurable_const
  refine ⟨φ, g, hφ, hg_meas, by simp [g], fun r ↦ ?_, fun r₁ hr₁ r₂ hr₂ hr ↦ ?_,
    fun r hr ↦ ?_, ?_⟩
  · by_cases hr : 0 < r
    · simp only [g, hr, ↓reduceIte]; exact hG_nn _
    · simp [g, hr]
  · simp only [g, mem_Ioi.1 hr₁, mem_Ioi.1 hr₂, ↓reduceIte]
    exact hG_anti (Real.log_le_log hr₁ hr)
  · simp only [g, hr, ↓reduceIte]
    simpa [F, Real.exp_log hr] using hG_conv (Real.log r)
  · filter_upwards [(volume : Measure E).ae_ne 0] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [g, hx_pos, ↓reduceIte]
    simpa [F, Real.exp_log hx_pos] using hG_conv (Real.log ‖x‖)

/-- Existence of a nonnegative radially symmetric, radially nonincreasing extremal function on
`ℝⁿ \ {0}` (`1 ≤ n`) achieving the sharp reversed Herbst constant
`reversedHerbstBestConstant n α p q'`. -/
theorem exists_radial_reversed_herbst_extremizer {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable h ∧ (∀ x, 0 ≤ h x) ∧
      IsRadiallySymmetric h ∧ IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin n))}ᶜ h ∧
      MemLp h (ENNReal.ofReal p) volume ∧
      realSignedLpNorm h p volume = 1 ∧
      signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume =
        reversedHerbstBestConstant n α p q' := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let q := negConjugate q'
  have hq_neg : q < 0 := negConjugate_neg hq'0 hq'1
  obtain ⟨hC_pos, hC_lt⟩ := reversedHerbstBestConstant_pos_and_lt_top hn hp0 hp1 hq'0 hq'1 hα hcri
  let C_best : ℝ≥0∞ := reversedHerbstBestConstant n α p q'
  have hseq_raw : ∀ j : ℕ, ∃ h₀ : E → ℝ,
      AEMeasurable h₀ volume ∧ (∀ x, 0 ≤ h₀ x) ∧ realSignedLpNorm h₀ p volume = 1 ∧
      signedLpNorm (realHerbstPotential n α q' h₀) q volume < C_best + (j + 1 : ℝ≥0∞)⁻¹ := by
    intro j
    have hne_top : (j : ℝ≥0∞) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top j, ENNReal.one_ne_top⟩
    have hlt : reversedHerbstBestConstant n α p q' < C_best + (j + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hC_lt.ne (ENNReal.inv_ne_zero.2 hne_top)
    rw [reversedHerbstBestConstant_def] at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨h₀, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hh₀_meas, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hh₀_nn, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hh₀_norm, hlt⟩ := hlt
    dsimp only [q]
    exact ⟨h₀, hh₀_meas, hh₀_nn, hh₀_norm, hlt⟩
  have hseq_rearr : ∀ j : ℕ, ∃ f : ℝ → ℝ,
      Measurable f ∧ f 0 = 0 ∧ (∀ r, 0 ≤ f r) ∧ AntitoneOn f (Ioi 0) ∧
      AntitoneOn (fun r ↦ r ^ (α / q') * f r) (Ioi 0) ∧
      realSignedLpNorm (fun x : E ↦ f ‖x‖) p volume = 1 ∧
      MemLp (fun x : E ↦ f ‖x‖) (ENNReal.ofReal p) volume ∧
      signedLpNorm (realHerbstPotential n α q' (fun x : E ↦ f ‖x‖)) q volume <
        C_best + (j + 1 : ℝ≥0∞)⁻¹ := by
    intro j
    obtain ⟨h₀, hh₀_meas, hh₀_nn, hh₀_norm, hV₀_lt⟩ := hseq_raw j
    have hj_lt : C_best + ((j : ℝ≥0∞) + 1)⁻¹ < ⊤ :=
      ENNReal.add_lt_top.2 ⟨hC_lt, ENNReal.inv_lt_top.2 (by positivity)⟩
    obtain ⟨f, hf_meas, hf0, hf_nn, hf_anti, hwf_anti, hf_norm, hf_mem, hpot_le⟩ :=
      step1_normalized_weighted_rearrangement hn hp0 hq'0 hq'1 hα hcri hh₀_meas hh₀_nn hh₀_norm
        (hV₀_lt.trans hj_lt)
    exact ⟨f, hf_meas, hf0, hf_nn, hf_anti, hwf_anti, hf_norm, hf_mem, hpot_le.trans_lt hV₀_lt⟩
  choose f hf_meas _hf0 hf_nn hf_anti hwf_anti hf_norm hf_mem hf_pot using hseq_rearr
  have hf_lp1 : ∀ j, ∫⁻ x : E, ENNReal.ofReal (f j ‖x‖) ^ p ≤ ENNReal.ofReal 1 := fun j ↦ by
    have h := hf_norm j
    rw [realSignedLpNorm_def, signedLpNorm_def,
      show (fun x : E ↦ ENNReal.ofReal |f j ‖x‖| ^ p) =
          fun x : E ↦ ENNReal.ofReal (f j ‖x‖) ^ p from
        funext fun x ↦ by rw [abs_of_nonneg (hf_nn j _)]] at h
    have hpow := congrArg (· ^ p) h
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
    rw [ENNReal.ofReal_one]
    exact hpow.le
  let C_ball : ℝ := (1 / (volume : Measure E).real (ball (0 : E) 1)) ^ (1 / p)
  have hf_bd : ∀ j, ∀ r : ℝ, 0 < r → f j r ≤ C_ball * r ^ (-(n : ℝ) / p) := fun j r hr ↦
    antitone_radial_ball_rpow_le_on hn hp0 (fun s _ ↦ hf_nn j s) (hf_anti j)
      MeasurableSet.univ zero_lt_one
      ((setLIntegral_le_lintegral _ _).trans (hf_lp1 j)) r hr (fun _ _ ↦ trivial)
  let t : ℝ := p / 2
  have ht0 : 0 < t := by positivity
  have htp : t < p := by dsimp only [t]; linarith
  obtain ⟨C_dz, hCdz_pos, h_dz⟩ :=
    dou_zhu_radial_concentration_negConjugate hn hp0 hp1 hq'0 hq'1 hα hcri ht0 htp
  have hV_top_bd : ∀ j,
      signedLpNorm (realHerbstPotential n α q' (fun x : E ↦ f j ‖x‖)) q volume ≤ C_best + 1 :=
    fun j ↦ (hf_pot j).le.trans (add_le_add le_rfl (ENNReal.inv_le_one.2 le_add_self))
  let M_pot_enn : ℝ≥0∞ := C_best + 1
  have hM_pot_lt : M_pot_enn < ⊤ := ENNReal.add_lt_top.2 ⟨hC_lt, ENNReal.one_lt_top⟩
  have hexp_1pt : 1 - p / t = -1 := by dsimp only [t]; field_simp [hp0.ne']; ring
  let c₀ : ℝ := C_dz / (4 * M_pot_enn.toReal)
  have hM_pot_pos : 0 < M_pot_enn.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le hC_pos (le_self_add)).ne' hM_pot_lt.ne
  have hc₀_pos : 0 < c₀ := div_pos hCdz_pos (by positivity)
  have hlam_ex : ∀ j : ℕ, ∃ lam : ℝ, 0 < lam ∧ 2 * c₀ ≤ lam ^ ((n : ℝ) / p) * f j lam := by
    intro j
    by_contra hno
    push Not at hno
    have hbd_2c₀ : ∀ x : E, x ≠ 0 → f j ‖x‖ ≤ (2 * c₀) * ‖x‖ ^ (-(n : ℝ) / p) := fun x hx ↦ by
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hlt := hno ‖x‖ hx_pos
      have hpow_pos : 0 < ‖x‖ ^ ((n : ℝ) / p) := Real.rpow_pos_of_pos hx_pos _
      rw [show -(n : ℝ) / p = -((n : ℝ) / p) by ring, Real.rpow_neg hx_pos.le,
        ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      linarith
    have hrad : IsRadiallySymmetric (fun x : E ↦ f j ‖x‖) :=
      (isRadiallySymmetric_iff _).2 fun x y hxy ↦ by simp [hxy]
    have hdz_j := h_dz (2 * c₀) (fun x : E ↦ f j ‖x‖) (by positivity) (fun x ↦ hf_nn j _)
      hrad (hf_mem j) hbd_2c₀
    rw [hf_norm j, ENNReal.one_rpow, mul_one] at hdz_j
    have hle := hdz_j.trans (hV_top_bd j)
    have hreal := ENNReal.toReal_mono hM_pot_lt.ne hle
    rw [ENNReal.toReal_ofReal (by positivity), hexp_1pt, Real.rpow_neg_one] at hreal
    have hcontr : C_dz * (2 * c₀)⁻¹ = 2 * M_pot_enn.toReal := by
      dsimp only [c₀]
      field_simp [hCdz_pos.ne', hM_pot_pos.ne']
      ring
    linarith
  choose lam hlam_pos hlam_ge using hlam_ex
  let F : ℕ → ℝ → ℝ := fun j r ↦ if 0 < r then lam j ^ ((n : ℝ) / p) * f j (lam j * r) else 0
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦
    Measurable.ite measurableSet_Ioi
      (measurable_const.mul ((hf_meas j).comp (measurable_const.mul measurable_id)))
      measurable_const
  have hF_nn : ∀ j r, 0 ≤ F j r := fun j r ↦ by
    by_cases hr : 0 < r
    · simp only [F, hr, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg (hlam_pos j).le _) (hf_nn j _)
    · simp [F, hr]
  have hF_anti : ∀ j, AntitoneOn (F j) (Ioi 0) := fun j r₁ hr₁ r₂ hr₂ hr ↦ by
    simp only [F, mem_Ioi.1 hr₁, mem_Ioi.1 hr₂, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left (hf_anti j (mul_pos (hlam_pos j) hr₁)
      (mul_pos (hlam_pos j) hr₂) (mul_le_mul_of_nonneg_left hr (hlam_pos j).le))
      (Real.rpow_nonneg (hlam_pos j).le _)
  have hFw_anti : ∀ j, AntitoneOn (fun r ↦ r ^ (α / q') * F j r) (Ioi 0) :=
    fun j r₁ hr₁ r₂ hr₂ hr ↦ by
    have hr₁' : 0 < r₁ := mem_Ioi.1 hr₁
    have hr₂' : 0 < r₂ := mem_Ioi.1 hr₂
    simp only [F, hr₁', hr₂', ↓reduceIte]
    have hrewrite : ∀ r : ℝ, 0 < r →
        r ^ (α / q') * (lam j ^ ((n : ℝ) / p) * f j (lam j * r)) =
          lam j ^ ((n : ℝ) / p - α / q') *
            ((lam j * r) ^ (α / q') * f j (lam j * r)) := fun r hr_pos ↦ by
      rw [Real.mul_rpow (hlam_pos j).le hr_pos.le, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_comm (r ^ (α / q')), ← mul_assoc, ← Real.rpow_add (hlam_pos j)]
      congr 2; ring
    rw [hrewrite r₁ hr₁', hrewrite r₂ hr₂']
    exact mul_le_mul_of_nonneg_left
      (hwf_anti j (mul_pos (hlam_pos j) hr₁') (mul_pos (hlam_pos j) hr₂')
        (mul_le_mul_of_nonneg_left hr (hlam_pos j).le))
      (Real.rpow_nonneg (hlam_pos j).le _)
  have hF1 : ∀ j, 2 * c₀ ≤ F j 1 := fun j ↦ by
    simp only [F, zero_lt_one, ↓reduceIte, mul_one]
    exact hlam_ge j
  have hF_ae_H : ∀ j, (fun x : E ↦ F j ‖x‖) =ᵐ[volume]
      fun x : E ↦ lam j ^ ((n : ℝ) / p) * f j (lam j * ‖x‖) := by
    intro j
    filter_upwards [(volume : Measure E).ae_ne 0] with x hx
    simp only [F, norm_pos_iff.2 hx, ↓reduceIte]
  have hF_norm_and_pot : ∀ j,
      realSignedLpNorm (fun x : E ↦ F j ‖x‖) p volume = 1 ∧
      signedLpNorm (realHerbstPotential n α q' (fun x : E ↦ F j ‖x‖)) q volume =
        signedLpNorm (realHerbstPotential n α q' (fun x : E ↦ f j ‖x‖)) q volume := fun j ↦ by
    obtain ⟨h1, h2⟩ := step1_radial_dilation_invariance hn hp0 hq'0 hq'1 hcri (hlam_pos j)
      (f j) (hf_nn j)
    have hV_congr : realHerbstPotential n α q' (fun x : E ↦ F j ‖x‖) =
        realHerbstPotential n α q'
          (fun x : E ↦ lam j ^ ((n : ℝ) / p) * f j (lam j * ‖x‖)) := by
      ext x
      rw [realHerbstPotential_apply, realHerbstPotential_apply]
      exact herbstPotential_congr_ae α q'
        ((hF_ae_H j).mono fun _ hy ↦ congrArg ENNReal.ofReal hy) x
    rw [realSignedLpNorm_congr_ae (hF_ae_H j), h1, hf_norm j, hV_congr, h2]
    exact ⟨rfl, rfl⟩
  have hF_norm : ∀ j, realSignedLpNorm (fun x : E ↦ F j ‖x‖) p volume = 1 :=
    fun j ↦ (hF_norm_and_pot j).1
  have hF_pot : ∀ j,
      signedLpNorm (realHerbstPotential n α q' (fun x : E ↦ F j ‖x‖)) q volume <
        C_best + (j + 1 : ℝ≥0∞)⁻¹ := fun j ↦ by
    rw [(hF_norm_and_pot j).2]; exact hf_pot j
  have hF_bd : ∀ r, 0 < r → ∃ M, ∀ j, F j r ≤ M := fun r hr ↦ by
    refine ⟨C_ball * r ^ (-(n : ℝ) / p), fun j ↦ ?_⟩
    simp only [F, hr, ↓reduceIte]
    have h1 := hf_bd j (lam j * r) (mul_pos (hlam_pos j) hr)
    calc lam j ^ ((n : ℝ) / p) * f j (lam j * r)
        ≤ lam j ^ ((n : ℝ) / p) * (C_ball * (lam j * r) ^ (-(n : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hlam_pos j).le _)
      _ = C_ball * (lam j ^ ((n : ℝ) / p) * lam j ^ (-((n : ℝ) / p))) *
            r ^ (-(n : ℝ) / p) := by
          rw [Real.mul_rpow (hlam_pos j).le hr.le,
            show -(n : ℝ) / p = -((n : ℝ) / p) by ring]
          ring
      _ = C_ball * r ^ (-(n : ℝ) / p) := by
          rw [← Real.rpow_add (hlam_pos j), add_neg_cancel, Real.rpow_zero, mul_one]
  obtain ⟨φ₁, g, hφ₁, hg_meas, _, hg_nn, hg_anti, _, hF_ae⟩ :=
    helly_radial_antitone_ae hn (fun j r _ ↦ hF_nn j r) hF_anti hF_bd
  have hV_rad_inc : ∀ j, ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ →
      realHerbstPotential n α q' (fun z ↦ F j ‖z‖) x ≤
        realHerbstPotential n α q' (fun z ↦ F j ‖z‖) y := fun j x y hxy ↦ by
    rw [realHerbstPotential_apply, realHerbstPotential_apply]
    let Φ : ℝ → ℝ≥0∞ := fun r ↦
      if 0 < r then ENNReal.ofReal (r ^ (α / q') * F j r) else ⊤
    have hΦ_anti : AntitoneOn Φ (Ici 0) := fun r₁ _ r₂ _ hr ↦ by
      by_cases hr₁ : 0 < r₁
      · have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ hr
        simp only [Φ, hr₁, hr₂_pos, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (hFw_anti j hr₁ hr₂_pos hr)
      · simp [Φ, hr₁]
    have hhΦ : ∀ᵐ z ∂(volume : Measure E),
        ENNReal.ofReal (F j ‖z‖) * ENNReal.ofReal (‖z‖ ^ (α / q')) = Φ ‖z‖ := by
      filter_upwards [(volume : Measure E).ae_ne 0] with z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
      simp only [Φ, hz_pos, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (hF_nn j _), mul_comm]
    exact herbstPotential_radially_increasing_of_weighted_decreasing hn hq'0 hq'1 hα hΦ_anti hhΦ hxy
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let W_inv : ℕ → ℝ → ℝ := fun k r ↦
    if 0 < r then
      ((realHerbstPotential n α q' (fun z ↦ F (φ₁ k) ‖z‖) (r • e₀))⁻¹).toReal
    else 0
  have hW_nn : ∀ k r, 0 < r → 0 ≤ W_inv k r := fun _ _ hr ↦ by
    simp only [W_inv, hr, ↓reduceIte]; exact ENNReal.toReal_nonneg
  obtain ⟨C_low, hClow_pos, hV_low⟩ :=
    step2_potential_lower_bound hn hq'0 hq'1 hα (by positivity : 0 < 2 * c₀)
  have hW_anti : ∀ k, AntitoneOn (W_inv k) (Ioi 0) := fun k r₁ hr₁ r₂ hr₂ hr ↦ by
    simp only [W_inv, mem_Ioi.1 hr₁, mem_Ioi.1 hr₂, ↓reduceIte]
    have hV_le : realHerbstPotential n α q' (fun z ↦ F (φ₁ k) ‖z‖) (r₁ • e₀) ≤
        realHerbstPotential n α q' (fun z ↦ F (φ₁ k) ‖z‖) (r₂ • e₀) := by
      refine hV_rad_inc (φ₁ k) ?_
      rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg (mem_Ioi.1 hr₁).le, Real.norm_of_nonneg (mem_Ioi.1 hr₂).le]
      exact hr
    have hV_ne0 : realHerbstPotential n α q' (fun z ↦ F (φ₁ k) ‖z‖) (r₁ • e₀) ≠ 0 := by
      have h1 : C_low ≤ C_low * (1 + ‖r₁ • e₀‖ ^ (α / q' - (n : ℝ))) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg (r₁ • e₀)) (α / q' - (n : ℝ))]
      have hlow := (ENNReal.ofReal_le_ofReal h1).trans
        (hV_low (F (φ₁ k)) (hF_nn (φ₁ k)) (hF_anti (φ₁ k)) (hF1 (φ₁ k)) (r₁ • e₀))
      exact ((ENNReal.ofReal_pos.2 hClow_pos).trans_le hlow).ne'
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hV_ne0) (ENNReal.inv_le_inv.2 hV_le)
  have hW_bd : ∀ r, 0 < r → ∃ M, ∀ k, W_inv k r ≤ M := fun r hr ↦ by
    refine ⟨C_low⁻¹, fun k ↦ ?_⟩
    simp only [W_inv, hr, ↓reduceIte]
    have hV_low_r : ENNReal.ofReal C_low ≤
        realHerbstPotential n α q' (fun z ↦ F (φ₁ k) ‖z‖) (r • e₀) := by
      have h1 : C_low ≤ C_low * (1 + ‖r • e₀‖ ^ (α / q' - (n : ℝ))) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg (r • e₀)) (α / q' - (n : ℝ))]
      exact (ENNReal.ofReal_le_ofReal h1).trans
        (hV_low (F (φ₁ k)) (hF_nn (φ₁ k)) (hF_anti (φ₁ k)) (hF1 (φ₁ k)) (r • e₀))
    have hinv_le : (realHerbstPotential n α q' (fun z ↦ F (φ₁ k) ‖z‖) (r • e₀))⁻¹ ≤
        ENNReal.ofReal C_low⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hClow_pos, ENNReal.inv_le_inv]
      exact hV_low_r
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv_le
    rwa [ENNReal.toReal_ofReal (inv_nonneg.2 hClow_pos.le)] at htr
  obtain ⟨φ₂, k_rad, hφ₂, _, _, hk_nn, _, _, hW_ae⟩ :=
    helly_radial_antitone_ae hn hW_nn hW_anti hW_bd
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_strict : StrictMono φ := hφ₁.comp hφ₂
  have hF_ae_sub : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun m ↦ F (φ m) ‖x‖) atTop (𝓝 (g ‖x‖)) :=
    hF_ae.mono fun x hx ↦ hx.comp hφ₂.tendsto_atTop
  have hV_rad_sym : ∀ m (x : E),
      realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x =
        realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) (‖x‖ • e₀) := fun m x ↦ by
    have hx_nrm : ‖x‖ = ‖‖x‖ • e₀‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    exact le_antisymm (hV_rad_inc (φ m) hx_nrm.le) (hV_rad_inc (φ m) hx_nrm.ge)
  have hV_inv_ae : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal)
        atTop (𝓝 (k_rad ‖x‖)) := by
    filter_upwards [hW_ae, (volume : Measure E).ae_ne 0] with x hx_t hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have heq :
        (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal) =
          fun m ↦ W_inv (φ₂ m) ‖x‖ := funext fun m ↦ by
      dsimp only [W_inv]
      simp only [hx_pos, ↓reduceIte]
      rw [show φ₁ (φ₂ m) = φ m from rfl, hV_rad_sym m x]
    rw [heq]
    exact hx_t
  have hVq_tend_ae : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun m ↦ realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ^ q)
        atTop (𝓝 (ENNReal.ofReal (k_rad ‖x‖) ^ (-q))) := by
    filter_upwards [hV_inv_ae] with x hx_t
    have hinv_tend : Tendsto
        (fun m ↦ (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹)
        atTop (𝓝 (ENNReal.ofReal (k_rad ‖x‖))) := by
      have hle_inv : ∀ m, (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹ ≤
          ENNReal.ofReal C_low⁻¹ := fun m ↦ by
        have h1 : C_low ≤ C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ))) := by
          nlinarith [Real.rpow_nonneg (norm_nonneg x) (α / q' - (n : ℝ))]
        rw [ENNReal.ofReal_inv_of_pos hClow_pos, ENNReal.inv_le_inv]
        exact (ENNReal.ofReal_le_ofReal h1).trans
          (hV_low (F (φ m)) (hF_nn (φ m)) (hF_anti (φ m)) (hF1 (φ m)) x)
      have hne_top : ∀ m, (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹ ≠ ⊤ := fun m ↦
        ((hle_inv m).trans_lt ENNReal.ofReal_lt_top).ne
      have hof : Tendsto
          (fun m ↦ ENNReal.ofReal
            (((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal))
          atTop (𝓝 (ENNReal.ofReal (k_rad ‖x‖))) := ENNReal.tendsto_ofReal hx_t
      exact hof.congr fun m ↦ ENNReal.ofReal_toReal (hne_top m)
    have hpow_eq : (fun m ↦ realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ^ q) =
        fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹) ^ (-q) :=
      funext fun m ↦ by
        rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, neg_neg]
    rw [hpow_eq]
    exact ((ENNReal.continuous_rpow_const (y := -q)).tendsto _).comp hinv_tend
  have hVq_env : ∀ m,
      (fun x : E ↦ realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ^ q) ≤ᵐ[volume]
        fun x : E ↦ ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ q := fun m ↦
    Eventually.of_forall fun x ↦ ENNReal.rpow_le_rpow_of_nonpos
      (hV_low (F (φ m)) (hF_nn (φ m)) (hF_anti (φ m)) (hF1 (φ m)) x) hq_neg.le
  have hVq_env_fin : ∫⁻ x : E,
      ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ q ≠ ⊤ :=
    (step2_integrable_envelope hn hq'0 hq'1 hα hClow_pos).ne
  have hVq_meas : ∀ m, Measurable
      (fun x : E ↦ realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ^ q) := fun m ↦ by
    simp_rw [realHerbstPotential_apply]
    exact (measurable_herbstPotential α q'
      (ENNReal.measurable_ofReal.comp
        ((hF_meas (φ m)).comp continuous_norm.measurable))).pow_const q
  have hVq_dct := tendsto_lintegral_of_dominated_convergence
    (fun x : E ↦ ENNReal.ofReal (C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ)))) ^ q)
    hVq_meas hVq_env hVq_env_fin hVq_tend_ae
  have hpot_tend : Tendsto
      (fun m ↦ signedLpNorm (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖)) q volume)
      atTop (𝓝 C_best) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun m ↦ C_best + ((φ m : ℝ≥0∞) + 1)⁻¹) ?_ ?_ ?_
    · have hinv : Tendsto (fun m : ℕ ↦ ((φ m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        rw [← ENNReal.inv_top, tendsto_inv_iff]
        have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ≥0∞)) atTop (𝓝 ⊤) := ENNReal.tendsto_nat_nhds_top
        have hφ_ge : ∀ m : ℕ, (m : ℝ≥0∞) ≤ (φ m : ℝ≥0∞) + 1 := fun m ↦ by
          exact_mod_cast (hφ_strict.id_le m).trans (Nat.le_succ _)
        exact tendsto_nhds_top_mono hnat (Eventually.of_forall hφ_ge)
      simpa using (tendsto_const_nhds (x := C_best)).add hinv
    · intro m
      exact reversedHerbstBestConstant_le
        ((hF_meas (φ m)).comp continuous_norm.measurable).aemeasurable
        (fun x ↦ hF_nn (φ m) _) (hF_norm (φ m))
    · intro m; exact (hF_pot (φ m)).le
  have hVq_norm_tend : Tendsto
      (fun m ↦ ∫⁻ x : E, realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ^ q)
      atTop (𝓝 (C_best ^ q)) := by
    have hpow_eq :
        (fun m ↦ ∫⁻ x : E, realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ^ q) =
          fun m ↦
            signedLpNorm (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖)) q volume ^ q :=
      funext fun m ↦ by
        rw [signedLpNorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hq_neg.ne, ENNReal.rpow_one]
    rw [hpow_eq]
    exact ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp hpot_tend
  have hlim_int_eq : ∫⁻ x : E, ENNReal.ofReal (k_rad ‖x‖) ^ (-q) = C_best ^ q :=
    tendsto_nhds_unique hVq_dct hVq_norm_tend
  have hk_pos_set : 0 < volume {x : E | 0 < k_rad ‖x‖} := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hzero_ae : ∀ᵐ x ∂(volume : Measure E), k_rad ‖x‖ = 0 := by
      rw [← compl_mem_ae_iff] at h0
      filter_upwards [h0] with x hx
      exact le_antisymm (not_lt.1 (by simpa using hx)) (hk_nn _)
    have hlint_0 : ∫⁻ x : E, ENNReal.ofReal (k_rad ‖x‖) ^ (-q) = 0 := by
      have heq0 : (fun x : E ↦ ENNReal.ofReal (k_rad ‖x‖) ^ (-q)) =ᵐ[volume] fun _ ↦ 0 :=
        hzero_ae.mono fun x hx ↦ by
          simp [hx, ENNReal.zero_rpow_of_pos (neg_pos.2 hq_neg)]
      rw [lintegral_congr_ae heq0, lintegral_zero]
    rw [hlint_0] at hlim_int_eq
    have hCq_pos : 0 < C_best ^ q := ENNReal.rpow_pos hC_pos hC_lt.ne
    exact hCq_pos.ne' hlim_int_eq.symm
  let S_good : Set E := {x : E | 0 < k_rad ‖x‖ ∧
      Tendsto (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal)
        atTop (𝓝 (k_rad ‖x‖))}
  have hS_good_pos : 0 < volume S_good := by
    have hnull_bad : volume {x : E | ¬ Tendsto
        (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal)
        atTop (𝓝 (k_rad ‖x‖))} = 0 := ae_iff.1 hV_inv_ae
    have hsub : {x : E | 0 < k_rad ‖x‖} ⊆
        S_good ∪ {x : E | ¬ Tendsto
          (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal)
          atTop (𝓝 (k_rad ‖x‖))} := fun x hx ↦ by
      by_cases ht : Tendsto
          (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal)
          atTop (𝓝 (k_rad ‖x‖))
      · exact Or.inl ⟨hx, ht⟩
      · exact Or.inr ht
    have hle := (measure_mono (μ := (volume : Measure E)) hsub).trans (measure_union_le _ _)
    rw [hnull_bad, add_zero] at hle
    exact hk_pos_set.trans_le hle
  have h_two_pts : ∃ x₁ x₂ : E, x₁ ≠ x₂ ∧ x₁ ∈ S_good ∧ x₂ ∈ S_good := by
    have h_ex1 : ∃ x₁ : E, x₁ ∈ S_good := by
      by_contra hno
      push Not at hno
      have hemp : S_good = ∅ := eq_empty_iff_forall_notMem.2 hno
      rw [hemp, measure_empty] at hS_good_pos
      exact lt_irrefl 0 hS_good_pos
    obtain ⟨x₁, hx₁⟩ := h_ex1
    refine ⟨x₁, ?_⟩
    by_contra hno
    push Not at hno
    have hsub : S_good ⊆ {x₁} := fun x hx ↦ by
      by_contra hne
      exact hno x (Ne.symm hne) hx₁ hx
    have hle := (measure_mono (μ := (volume : Measure E)) hsub).trans_eq (measure_singleton x₁)
    exact (hS_good_pos.trans_le hle).not_ge le_rfl
  obtain ⟨x₁, x₂, hx₁₂, ⟨hk₁_pos, hx₁_t⟩, ⟨hk₂_pos, hx₂_t⟩⟩ := h_two_pts
  let M_pot : ℝ := 2 * max (k_rad ‖x₁‖)⁻¹ (k_rad ‖x₂‖)⁻¹
  have hM_pot_pos : 0 < M_pot := by positivity
  have hk_bd_of_pos : ∀ x : E, 0 < k_rad ‖x‖ →
      Tendsto (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal)
        atTop (𝓝 (k_rad ‖x‖)) →
      (k_rad ‖x‖)⁻¹ < M_pot →
      ∃ N₀ : ℕ, ∀ m ≥ N₀,
        realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x ≤ ENNReal.ofReal M_pot := by
    intro x hkx_pos hxt hlt_M
    have hev : ∀ᶠ m in atTop,
        (M_pot⁻¹ : ℝ) < ((realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹).toReal := by
      refine hxt (Ioi_mem_nhds ?_)
      rw [inv_lt_comm₀ hM_pot_pos hkx_pos]
      exact hlt_M
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨N₀, fun m hm ↦ ?_⟩
    have hgt := hN₀ m hm
    have hinv_le : (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹ ≤
        ENNReal.ofReal C_low⁻¹ := by
      have h1 : C_low ≤ C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ))) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg x) (α / q' - (n : ℝ))]
      rw [ENNReal.ofReal_inv_of_pos hClow_pos, ENNReal.inv_le_inv]
      exact (ENNReal.ofReal_le_ofReal h1).trans
        (hV_low (F (φ m)) (hF_nn (φ m)) (hF_anti (φ m)) (hF1 (φ m)) x)
    have hne_top : (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹ ≠ ⊤ :=
      (hinv_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hle_inv : ENNReal.ofReal M_pot⁻¹ ≤
        (realHerbstPotential n α q' (fun z ↦ F (φ m) ‖z‖) x)⁻¹ := by
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal hgt.le
    rw [ENNReal.ofReal_inv_of_pos hM_pot_pos, ENNReal.inv_le_inv] at hle_inv
    exact hle_inv
  have h1_lt : (k_rad ‖x₁‖)⁻¹ < M_pot := by
    have hle : (k_rad ‖x₁‖)⁻¹ ≤ max (k_rad ‖x₁‖)⁻¹ (k_rad ‖x₂‖)⁻¹ := le_max_left _ _
    have hpos : 0 < max (k_rad ‖x₁‖)⁻¹ (k_rad ‖x₂‖)⁻¹ := lt_of_lt_of_le (inv_pos.2 hk₁_pos) hle
    dsimp only [M_pot]; linarith
  have h2_lt : (k_rad ‖x₂‖)⁻¹ < M_pot := by
    have hle : (k_rad ‖x₂‖)⁻¹ ≤ max (k_rad ‖x₁‖)⁻¹ (k_rad ‖x₂‖)⁻¹ := le_max_right _ _
    have hpos : 0 < max (k_rad ‖x₁‖)⁻¹ (k_rad ‖x₂‖)⁻¹ := lt_of_lt_of_le (inv_pos.2 hk₂_pos) hle
    dsimp only [M_pot]; linarith
  obtain ⟨N₁, hN₁⟩ := hk_bd_of_pos x₁ hk₁_pos hx₁_t h1_lt
  obtain ⟨N₂, hN₂⟩ := hk_bd_of_pos x₂ hk₂_pos hx₂_t h2_lt
  let N₀ : ℕ := max N₁ N₂
  let G_seq : ℕ → ℝ → ℝ := fun m ↦ F (φ (m + N₀))
  have hG_meas : ∀ m, Measurable (G_seq m) := fun m ↦ hF_meas (φ (m + N₀))
  have hG_nn : ∀ m r, 0 ≤ G_seq m r := fun m r ↦ hF_nn (φ (m + N₀)) r
  have hG_anti : ∀ m, AntitoneOn (G_seq m) (Ioi 0) := fun m ↦ hF_anti (φ (m + N₀))
  have hG_norm : ∀ m, realSignedLpNorm (fun x : E ↦ G_seq m ‖x‖) p volume = 1 :=
    fun m ↦ hF_norm (φ (m + N₀))
  have hG_ae : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun m ↦ G_seq m ‖x‖) atTop (𝓝 (g ‖x‖)) := by
    filter_upwards [hF_ae_sub] with x hx
    exact hx.comp (tendsto_add_atTop_nat N₀)
  have hVx₁_bd : ∀ m,
      realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x₁ ≤ ENNReal.ofReal M_pot :=
    fun m ↦ hN₁ (m + N₀) (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
  have hVx₂_bd : ∀ m,
      realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x₂ ≤ ENNReal.ofReal M_pot :=
    fun m ↦ hN₂ (m + N₀) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hdx_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₁₂)
  let c_tri : ℝ := (2 : ℝ) ^ (-(α / q' - (n : ℝ))) * ‖x₁ - x₂‖ ^ (α / q' - (n : ℝ))
  have hc_tri_pos : 0 < c_tri := by positivity
  let C_w1 : ℝ := (2 * M_pot) / c_tri
  have hCw1_pos : 0 < C_w1 := div_pos (by positivity) hc_tri_pos
  have hGw1 : ∀ m, (∫⁻ y : E, ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
      ENNReal.ofReal C_w1 := fun m ↦ by
    have htri : ∀ y : E,
        ENNReal.ofReal c_tri * (ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
          ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (G_seq m ‖y‖) *
            ENNReal.ofReal (‖y‖ ^ (α / q')) +
          ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (G_seq m ‖y‖) *
            ENNReal.ofReal (‖y‖ ^ (α / q')) := fun y ↦ by
      have hnorm_max : ‖x₁ - x₂‖ / 2 ≤ max ‖x₁ - y‖ ‖x₂ - y‖ := by
        have hsum := norm_sub_le_norm_sub_add_norm_sub x₁ y x₂
        rw [norm_sub_rev y x₂] at hsum
        have hmax2 : ‖x₁ - x₂‖ ≤ 2 * max ‖x₁ - y‖ ‖x₂ - y‖ :=
          hsum.trans (by
            linarith [le_max_left ‖x₁ - y‖ ‖x₂ - y‖, le_max_right ‖x₁ - y‖ ‖x₂ - y‖])
        linarith
      have hpow_le : c_tri ≤ ‖x₁ - y‖ ^ (α / q' - (n : ℝ)) + ‖x₂ - y‖ ^ (α / q' - (n : ℝ)) := by
        have hc_eq : c_tri = (‖x₁ - x₂‖ / 2) ^ (α / q' - (n : ℝ)) := by
          dsimp only [c_tri]
          rw [div_eq_mul_inv ‖x₁ - x₂‖ 2, mul_comm ‖x₁ - x₂‖ 2⁻¹,
            Real.mul_rpow (inv_nonneg.2 zero_le_two) (norm_nonneg _),
            ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two, neg_one_mul]
        rw [hc_eq]
        rcases le_total ‖x₁ - y‖ ‖x₂ - y‖ with h12 | h21
        · rw [max_eq_right h12] at hnorm_max
          exact (Real.rpow_le_rpow (by positivity) hnorm_max hγ_pos.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
        · rw [max_eq_left h21] at hnorm_max
          exact (Real.rpow_le_rpow (by positivity) hnorm_max hγ_pos.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      calc ENNReal.ofReal c_tri *
              (ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q')))
          ≤ ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ)) +
                ‖x₂ - y‖ ^ (α / q' - (n : ℝ))) *
              (ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) := by
            gcongr
        _ = (ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) +
                ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ)))) *
              (ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)]
        _ = ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (G_seq m ‖y‖) *
              ENNReal.ofReal (‖y‖ ^ (α / q')) +
            ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (G_seq m ‖y‖) *
              ENNReal.ofReal (‖y‖ ^ (α / q')) := by ring
    have hm1 : Measurable fun y : E ↦
        ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (G_seq m ‖y‖) *
          ENNReal.ofReal (‖y‖ ^ (α / q')) :=
      ((ENNReal.measurable_ofReal.comp
        (((continuous_const.sub continuous_id).norm.measurable).pow_const
          (α / q' - (n : ℝ)))).mul
        (ENNReal.measurable_ofReal.comp ((hG_meas m).comp continuous_norm.measurable))).mul
        (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const (α / q')))
    have hsum_le : ENNReal.ofReal c_tri *
        (∫⁻ y : E, ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
        ENNReal.ofReal (2 * M_pot) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc (∫⁻ y : E, ENNReal.ofReal c_tri *
              (ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))))
          ≤ ∫⁻ y : E,
              ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) *
                ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q')) +
              ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ))) *
                ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q')) :=
            lintegral_mono htri
        _ = realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x₁ +
              realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x₂ := by
            rw [lintegral_add_left hm1, realHerbstPotential_apply, herbstPotential_apply,
              realHerbstPotential_apply, herbstPotential_apply]
        _ ≤ ENNReal.ofReal M_pot + ENNReal.ofReal M_pot := add_le_add (hVx₁_bd m) (hVx₂_bd m)
        _ = ENNReal.ofReal (2 * M_pot) := by
            rw [← ENNReal.ofReal_add hM_pot_pos.le hM_pot_pos.le, two_mul]
    rw [ENNReal.ofReal_div_of_pos hc_tri_pos]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc_tri_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
  have hg_norm : realSignedLpNorm (fun x : E ↦ g ‖x‖) p volume = 1 :=
    step3_unit_lp_norm hn hp0 hq'0 hq'1 hα hcri hG_meas hG_nn hG_anti hG_norm hg_meas hg_nn
      hG_ae hCw1_pos hGw1 hM_pot_pos hVx₁_bd
  let h : E → ℝ := fun x ↦ g ‖x‖
  have hh_meas : Measurable h := hg_meas.comp continuous_norm.measurable
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ hg_nn _
  have hh_rad : IsRadiallySymmetric h :=
    (isRadiallySymmetric_iff _).2 fun x y hxy ↦ by simp [h, hxy]
  have hh_dec : IsRadiallyDecreasingOn {(0 : E)}ᶜ h :=
    (isRadiallyDecreasingOn_iff _ _).2 fun x hx y hy hxy ↦
      hg_anti (norm_pos_iff.2 (by simpa using hx)) (norm_pos_iff.2 (by simpa using hy)) hxy
  have hh_mem : MemLp h (ENNReal.ofReal p) volume := by
    rw [MemLp, ← realSignedLpNorm_eq_eLpNorm hp0 hh_meas.aestronglyMeasurable, hg_norm]
    exact ENNReal.one_lt_top
  have hpot_fatou : ∀ x : E,
      liminf (fun m ↦ realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x) atTop ≥
        realHerbstPotential n α q' h x := fun x ↦ by
    simp_rw [realHerbstPotential_apply, herbstPotential_apply]
    have hmeas_m : ∀ m, Measurable fun y : E ↦
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q')) := fun m ↦
      ((ENNReal.measurable_ofReal.comp
        (((continuous_const.sub continuous_id).norm.measurable).pow_const
          (α / q' - (n : ℝ)))).mul
        (ENNReal.measurable_ofReal.comp ((hG_meas m).comp continuous_norm.measurable))).mul
        (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const (α / q')))
    have hlim_ae : ∀ᵐ y ∂(volume : Measure E),
        Tendsto (fun m ↦ ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
            ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q')))
          atTop (𝓝 (ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
            ENNReal.ofReal (h y) * ENNReal.ofReal (‖y‖ ^ (α / q')))) := by
      filter_upwards [hG_ae] with y hy
      exact ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hy) (Or.inr ENNReal.ofReal_ne_top))
        (Or.inr ENNReal.ofReal_ne_top)
    have hliminf_eq : (fun y : E ↦
        ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          ENNReal.ofReal (h y) * ENNReal.ofReal (‖y‖ ^ (α / q'))) =ᵐ[volume]
        fun y ↦ liminf (fun m ↦ ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          ENNReal.ofReal (G_seq m ‖y‖) * ENNReal.ofReal (‖y‖ ^ (α / q'))) atTop :=
      hlim_ae.mono fun y hy ↦ hy.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_eq]
    exact lintegral_liminf_le hmeas_m
  have hVq_ge_lim : ∀ᵐ x ∂(volume : Measure E),
      ENNReal.ofReal (k_rad ‖x‖) ^ (-q) ≤ realHerbstPotential n α q' h x ^ q := by
    filter_upwards [hV_inv_ae] with x hx_t
    have hinv_tend : Tendsto
        (fun m ↦ (realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x)⁻¹)
        atTop (𝓝 (ENNReal.ofReal (k_rad ‖x‖))) := by
      have hle_inv : ∀ m, (realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x)⁻¹ ≤
          ENNReal.ofReal C_low⁻¹ := fun m ↦ by
        have h1 : C_low ≤ C_low * (1 + ‖x‖ ^ (α / q' - (n : ℝ))) := by
          nlinarith [Real.rpow_nonneg (norm_nonneg x) (α / q' - (n : ℝ))]
        rw [ENNReal.ofReal_inv_of_pos hClow_pos, ENNReal.inv_le_inv]
        exact (ENNReal.ofReal_le_ofReal h1).trans
          (hV_low (G_seq m) (hG_nn m) (hG_anti m) (hF1 (φ (m + N₀))) x)
      have hne_top : ∀ m, (realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x)⁻¹ ≠ ⊤ := fun m ↦
        ((hle_inv m).trans_lt ENNReal.ofReal_lt_top).ne
      have hx_t' : Tendsto
          (fun m ↦ ((realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x)⁻¹).toReal)
          atTop (𝓝 (k_rad ‖x‖)) := hx_t.comp (tendsto_add_atTop_nat N₀)
      have hof := ENNReal.tendsto_ofReal hx_t'
      exact hof.congr fun m ↦ ENNReal.ofReal_toReal (hne_top m)
    have hV_tend : Tendsto (fun m ↦ realHerbstPotential n α q' (fun z ↦ G_seq m ‖z‖) x)
        atTop (𝓝 (ENNReal.ofReal (k_rad ‖x‖))⁻¹) := by
      have h1 := hinv_tend.inv
      simpa only [inv_inv] using h1
    have hV_le : realHerbstPotential n α q' h x ≤ (ENNReal.ofReal (k_rad ‖x‖))⁻¹ := by
      have hf_lim := hpot_fatou x
      rwa [hV_tend.liminf_eq] at hf_lim
    calc ENNReal.ofReal (k_rad ‖x‖) ^ (-q)
        = ((ENNReal.ofReal (k_rad ‖x‖))⁻¹) ^ q := by
          rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul]
      _ ≤ realHerbstPotential n α q' h x ^ q :=
          ENNReal.rpow_le_rpow_of_nonpos hV_le hq_neg.le
  have hh_pot_le : signedLpNorm (realHerbstPotential n α q' h) q volume ≤ C_best := by
    rw [signedLpNorm_def]
    have h1 : C_best ^ q ≤ ∫⁻ x : E, realHerbstPotential n α q' h x ^ q :=
      hlim_int_eq.symm.trans_le (lintegral_mono_ae hVq_ge_lim)
    have hpow := ENNReal.rpow_le_rpow_of_nonpos h1 (one_div_neg.2 hq_neg).le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_neg.ne, ENNReal.rpow_one] at hpow
  have hh_pot_ge : C_best ≤ signedLpNorm (realHerbstPotential n α q' h) q volume :=
    reversedHerbstBestConstant_le hh_meas.aemeasurable hh_nn hg_norm
  exact
    ⟨h, hh_meas, hh_nn, hh_rad, hh_dec, hh_mem, hg_norm, le_antisymm hh_pot_le hh_pot_ge⟩

/-- Existence of a nonnegative extremal function `h ∈ L^p(ℝⁿ)` (`1 ≤ n`) achieving
`‖V_α(h)‖_{L^q(ℝⁿ)} = reversedHerbstBestConstant n α p q'` for `q = negConjugate q'`. -/
theorem exists_reversed_herbst_extremizer_negConjugate {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable h volume ∧ (∀ x, 0 ≤ h x) ∧
      MemLp h (ENNReal.ofReal p) volume ∧
      realSignedLpNorm h p volume = 1 ∧
      signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume =
        reversedHerbstBestConstant n α p q' := by
  obtain ⟨h, hh_meas, hh_nn, _, _, hh_mem, hh_norm, hh_opt⟩ :=
    exists_radial_reversed_herbst_extremizer hn hp0 hp1 hq'0 hq'1 hα hcri
  exact ⟨h, hh_meas.aemeasurable, hh_nn, hh_mem, hh_norm, hh_opt⟩

/-- Existence of a nonnegative extremal function `h ∈ L^p(ℝⁿ)` (`1 ≤ n`) achieving
`‖V_α(h)‖_{L^q(ℝⁿ)} = reversedHerbstBestConstant n α p q'` with explicit `q` satisfying
`1 / q + 1 / q' = 1`. -/
theorem exists_reversed_herbst_extremizer {n : ℕ} (hn : 1 ≤ n) {α p q' q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q') (hqq' : 1 / q + 1 / q' = 1) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable h volume ∧ (∀ x, 0 ≤ h x) ∧
      MemLp h (ENNReal.ofReal p) volume ∧
      realSignedLpNorm h p volume = 1 ∧
      signedLpNorm (realHerbstPotential n α q' h) q volume =
        reversedHerbstBestConstant n α p q' := by
  rw [eq_negConjugate_of_one_div_add hqq']
  exact exists_reversed_herbst_extremizer_negConjugate hn hp0 hp1 hq'0 hq'1 hα hcri

/-- Intended-domain witness instantiating both the reversed Herbst inequality and extremal
existence on `(n = 2, p = 1/5, q' = 1/2, α = 3, q = -1)`. -/
theorem reversed_herbst_extremizer_witness_dim2 :
    0 < reversedHerbstBestConstant 2 3 (1 / 5) (1 / 2) ∧
      reversedHerbstBestConstant 2 3 (1 / 5) (1 / 2) < ⊤ ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (g h : EuclideanSpace ℝ (Fin 2) → ℝ),
          AEMeasurable g volume → AEMeasurable h volume →
          (∀ x, 0 ≤ g x) → (∀ y, 0 ≤ h y) →
          ENNReal.ofReal C * realSignedLpNorm g (1 / 2) volume *
              realSignedLpNorm h (1 / 5) volume ≤
            ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ y : EuclideanSpace ℝ (Fin 2),
              ENNReal.ofReal
                (‖x - y‖ ^ ((3 : ℝ) / (1 / 2) - 2) * ‖y‖ ^ ((3 : ℝ) / (1 / 2)) *
                  g x * h y)) ∧
      (∃ h₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
        AEMeasurable h₀ volume ∧ (∀ x, 0 ≤ h₀ x) ∧
        MemLp h₀ (ENNReal.ofReal (1 / 5)) volume ∧
        realSignedLpNorm h₀ (1 / 5) volume = 1 ∧
        signedLpNorm (realHerbstPotential 2 3 (1 / 2) h₀) (-1) volume =
          reversedHerbstBestConstant 2 3 (1 / 5) (1 / 2)) := by
  have hn : (1 : ℕ) ≤ 2 := by omega
  have hp0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hp1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hq'0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq'1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hα : ((2 : ℕ) : ℝ) < 3 := by norm_num
  have hcri : IsReversedHerbstCritical 2 3 (1 / 5) (1 / 2) := by
    rw [isReversedHerbstCritical_iff]; norm_num
  have hqq' : 1 / (-1 : ℝ) + 1 / (1 / 2 : ℝ) = 1 := by norm_num
  obtain ⟨hpos, hlt⟩ := reversedHerbstBestConstant_pos_and_lt_top hn hp0 hp1 hq'0 hq'1 hα hcri
  obtain ⟨C, hC_pos, hineq⟩ :=
    reversed_herbst_inequality_lintegral hn hp0 hp1 hq'0 hq'1 hα hcri
  obtain ⟨h₀, hh₀_meas, hh₀_nn, hh₀_mem, hh₀_norm, hh₀_opt⟩ :=
    exists_reversed_herbst_extremizer hn hp0 hp1 hq'0 hq'1 hα hcri hqq'
  exact ⟨hpos, hlt, ⟨C, hC_pos, fun g h hg hh hg0 hh0 ↦ by
    simpa using hineq g h hg hh hg0 hh0⟩,
    ⟨h₀, hh₀_meas, hh₀_nn, hh₀_mem, hh₀_norm, hh₀_opt⟩⟩

end Papers.arxiv_2607_05928

end
