module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.Moments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cap Centre-of-Mass ODE, Appendix C, and Monotonicity of `F(φ)`

Continuity, endpoint limits, and interior differentiability of the cap-support bifurcation
integrals, the nonlinear differential equation and monotonicity of the cap centre-of-mass norm
`s(φ)`, critical-point sign analysis of `G(φ)`, and global monotonicity and root-counting
properties of `F(φ)` across dimensions `d ≥ 1` (`1 < m < 2`) and `d ≥ 2` (`m > 2`), formalized in
Lean under standard Lean axioms.

## Main declarations

* **Continuity, endpoint limits, and derivatives of cap integrals**: `continuous_capDenom`,
  `continuousOn_capDenom`, `continuous_capNumer`, `continuousOn_capNumer`,
  `tendsto_bifurcationF_nhdsGT_zero`, `continuousOn_bifurcationF`, `hasDerivAt_capDenom`,
  `hasDerivAt_capNumer`.
* **Cap centre-of-mass ODE and monotonicity (Appendix C)**: `lemma_capCMNorm_hasDerivAt`,
  `lemma_capCMNorm_deriv`, `tendsto_capCMNorm_nhdsGT_zero`, `tendsto_capCMNorm_nhdsLT_pi`,
  `lemma_capCMNorm_strictAntiOn`, `capCMNorm_gt_one_div`, `hasDerivAt_bifurcationF`,
  `deriv_bifurcationF_pos_iff`, `deriv_bifurcationF_neg_iff`, `deriv_bifurcationF_eq_zero_iff`,
  `lemma_bifurcationG_deriv_neg_of_eq_zero`, `lemma_bifurcationG_deriv_pos_of_eq_zero`,
  `lemma_bifurcationG_div_sin_sq_tendsto_pi`.
* **Critical colatitude, `κ₃`, and monotonicity of `F(φ)`**: `prop_bifurcationF_sign_deriv`,
  `criticalAngle`, `kappa3`, `bifurcationG_pos_of_lt_criticalAngle`,
  `deriv_bifurcationF_pos_of_lt_criticalAngle`, `bifurcationG_neg_of_criticalAngle_lt`,
  `deriv_bifurcationF_neg_of_criticalAngle_lt`, `strictMonoOn_bifurcationF_Icc_criticalAngle`,
  `strictAntiOn_bifurcationF_Icc_criticalAngle_pi`, `kappa3_pos`, `kappa3_lt_kappa2`,
  `lemma_bifurcationF_monotone_dim_two`, `strictMonoOn_bifurcationF_of_lt_two`,
  `existsUnique_phi_bifurcationF_of_lt_two`.

## Source correspondence

* `main.tex`, Sections 2.2, 3 and Appendix C: `\label{eqn:F}`, `\label{eqn:sposinphi}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Continuity, Rescaling, and Differentiability of Cap Integrals -/

private theorem cos_sub_cos_pos {θ φ : ℝ} (h0 : 0 ≤ θ) (hlt : θ < φ) (hpi : φ ≤ Real.pi) :
    0 < Real.cos θ - Real.cos φ :=
  sub_pos.mpr (Real.strictAntiOn_cos ⟨h0, hlt.le.trans hpi⟩ ⟨h0.trans hlt.le, hpi⟩ hlt)

private theorem one_sub_cos_pos {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < 1 - Real.cos φ ∧ 0 < 1 + Real.cos φ :=
  ⟨Real.cos_zero ▸ cos_sub_cos_pos le_rfl hφ.1 hφ.2.le,
   by linarith [cos_sub_cos_pos hφ.1.le hφ.2 le_rfl, Real.cos_pi]⟩

private theorem setIntegral_Ioo_pos_of_pos_at {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo a b) volume) (hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (hx₀ : x₀ ∈ Ioo a b) (hf_cont : ContinuousAt f x₀) (hf_pos : 0 < f x₀) :
    0 < ∫ x in Ioo a b, f x :=
  (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn) hf_int).mpr
    (volume.measure_pos_of_mem_nhds (Filter.inter_mem
      (hf_cont.eventually (eventually_ne_nhds hf_pos.ne')) (isOpen_Ioo.mem_nhds hx₀)))

private theorem continuous_cap_weighted (d : ℕ) {m : ℝ} (hm : 1 < m) {g : ℝ → ℝ}
    (hg : Continuous g) : Continuous fun ψ ↦ ∫ θ in (0 : ℝ)..ψ,
      (Real.cos θ - Real.cos ψ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * g (Real.cos θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (((((Real.continuous_cos.comp continuous_snd).sub
      (Real.continuous_cos.comp continuous_fst)).rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr (sub_pos.mpr hm).le)).mul
      ((Real.continuous_sin.comp continuous_snd).pow _)).mul
      (hg.comp (Real.continuous_cos.comp continuous_snd))) continuous_id

/-- Global continuity of `capDenom d m` for `1 < m`. -/
theorem continuous_capDenom (d : ℕ) {m : ℝ} (hm : 1 < m) : Continuous (capDenom d m) := by
  simpa [funext (capDenom_def d m)] using
    continuous_cap_weighted d hm (g := fun _ ↦ (1 : ℝ)) continuous_const

/-- Continuity of `capDenom d m` on `[0, π]` for `1 < m`. -/
theorem continuousOn_capDenom (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (capDenom d m) (Icc 0 Real.pi) := (continuous_capDenom d hm).continuousOn

/-- Global continuity of `capNumer d m` for `1 < m`. -/
theorem continuous_capNumer (d : ℕ) {m : ℝ} (hm : 1 < m) : Continuous (capNumer d m) := by
  simpa [funext (capNumer_def d m)] using continuous_cap_weighted d hm (g := id) continuous_id

/-- Continuity of `capNumer d m` on `[0, π]` for `1 < m`. -/
theorem continuousOn_capNumer (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (capNumer d m) (Icc 0 Real.pi) := (continuous_capNumer d hm).continuousOn

private theorem capDenom_pos_of_mem_Ioc (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioc 0 Real.pi) :
    0 < capDenom d m φ := by
  rcases eq_or_lt_of_le hφ.2 with rfl | hlt
  · simpa [capDenom_def, fullSupportDenom_def] using fullSupportDenom_pos d hm le_rfl
  · exact capDenom_pos d hm ⟨hφ.1, hlt⟩

private theorem bifurcationF_eq_mul_rpow_sub_one (d : ℕ) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : bifurcationF d m φ =
      ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) * capCMNorm d m φ *
        capDenom d m φ ^ (m - 1) := by
  have hD : 0 < capDenom d m φ := capDenom_pos d hm hφ
  rw [bifurcationF_def, show capNumer d m φ = capCMNorm d m φ * capDenom d m φ by
      rw [capCMNorm_def, div_mul_cancel₀ _ hD.ne'],
    show ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) *
        (capCMNorm d m φ * capDenom d m φ) * capDenom d m φ ^ (m - 2) =
      ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) * capCMNorm d m φ *
        (capDenom d m φ * capDenom d m φ ^ (m - 2)) by ring,
    show capDenom d m φ * capDenom d m φ ^ (m - 2) = capDenom d m φ ^ (m - 1) by
      rw [show m - 1 = 1 + (m - 2) by ring, Real.rpow_add hD, Real.rpow_one]]

private theorem tendsto_bifurcationF_nhdsGE_zero (d : ℕ) {m : ℝ} (hm : 1 < m) :
    Tendsto (bifurcationF d m) (𝓝[≥] 0) (𝓝 0) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hD0 : capDenom d m 0 = 0 := by simp [capDenom_def]
  let C : ℝ := |((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1)|
  have hc : ContinuousAt (fun φ ↦ C * |capDenom d m φ| ^ (m - 1)) 0 := continuousAt_const.mul
    (((continuous_capDenom d hm).abs.rpow_const fun _ ↦ Or.inr hm1.le).continuousAt)
  have h0 : Tendsto (fun φ ↦ C * |capDenom d m φ| ^ (m - 1)) (𝓝 0) (𝓝 0) := by
    simpa [hD0, Real.zero_rpow hm1.ne'] using hc.tendsto
  refine squeeze_zero_norm' ?_ (h0.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ico_mem_nhdsGE Real.pi_pos] with φ hφ
  rcases eq_or_lt_of_le hφ.1 with rfl | hpos
  · simp [hD0, Real.zero_rpow hm1.ne']
  · have hIoo : φ ∈ Ioo 0 Real.pi := ⟨hpos, hφ.2⟩; have hD := capDenom_pos d hm hIoo
    rw [bifurcationF_eq_mul_rpow_sub_one d hm hIoo, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hD _), abs_of_pos hD]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      (by rw [abs_of_pos (capCMNorm_pos d hm hIoo)]; exact (capCMNorm_lt_one d hm hIoo).le))
      (Real.rpow_nonneg hD.le _)

/-- Right-hand endpoint limit `lim_{φ → 0⁺} bifurcationF d m φ = 0` for `1 < m`. -/
theorem tendsto_bifurcationF_nhdsGT_zero (d : ℕ) {m : ℝ} (hm : 1 < m) :
    Tendsto (bifurcationF d m) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_bifurcationF_nhdsGE_zero d hm).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- Continuity of `bifurcationF d m` on `[0, π]` for `1 < m`. -/
theorem continuousOn_bifurcationF (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (bifurcationF d m) (Icc 0 Real.pi) := fun φ hφ ↦ by
  rcases eq_or_lt_of_le hφ.1 with rfl | hpos
  · rw [ContinuousWithinAt, bifurcationF_zero]
    exact (tendsto_bifurcationF_nhdsGE_zero d hm).mono_left
      (nhdsWithin_mono _ Icc_subset_Ici_self)
  · rw [funext (bifurcationF_def d m)]
    exact (continuousWithinAt_const.mul (continuousOn_capNumer d hm φ hφ)).mul
      ((continuousOn_capDenom d hm φ hφ).rpow_const
        (Or.inl (capDenom_pos_of_mem_Ioc d hm ⟨hpos, hφ.2⟩).ne'))

private def capRescaledIntegrand (d : ℕ) (p : ℝ) (g : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (1 - t) ^ p * t ^ (((d : ℝ) - 2) / 2) * (2 - u * t) ^ (((d : ℝ) - 2) / 2) * g (1 - u * t)

private theorem cap_rescaled_map_image {ψ : ℝ} (hψ : ψ ∈ Ioo 0 Real.pi) :
    (fun θ : ℝ ↦ (1 - Real.cos θ) / (1 - Real.cos ψ)) '' Ioo 0 ψ = Ioo 0 1 := by
  obtain ⟨hu_pos, h1c⟩ := one_sub_cos_pos hψ; ext t; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨div_pos (one_sub_cos_pos ⟨hθ.1, hθ.2.trans hψ.2⟩).1 hu_pos,
      (div_lt_one hu_pos).mpr (by linarith [cos_sub_cos_pos hθ.1.le hθ.2 hψ.2.le])⟩
  · intro ht; let z : ℝ := 1 - (1 - Real.cos ψ) * t
    have hz_gt : Real.cos ψ < z := by dsimp only [z]; nlinarith [ht.1, ht.2]
    have hz_lt : z < 1 := by dsimp only [z]; nlinarith [ht.1, ht.2]
    have hz1 : -1 ≤ z := by linarith
    refine ⟨Real.arccos z, ⟨Real.arccos_one ▸ Real.strictAntiOn_arccos ⟨hz1, hz_lt.le⟩
      ⟨by norm_num, le_rfl⟩ hz_lt, ?_⟩, ?_⟩
    · conv_rhs => rw [← Real.arccos_cos hψ.1.le hψ.2.le]
      exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨hz1, hz_lt.le⟩ hz_gt
    · dsimp only; rw [Real.cos_arccos hz1 hz_lt.le]; dsimp only [z]; field_simp [hu_pos.ne']; ring

private theorem cap_rescaled_map_injOn {ψ : ℝ} (hψ : ψ ∈ Ioo 0 Real.pi) :
    InjOn (fun θ : ℝ ↦ (1 - Real.cos θ) / (1 - Real.cos ψ)) (Ioo 0 ψ) :=
  fun _ hθ₁ _ hθ₂ heq ↦ Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, (hθ₁.2.trans hψ.2).le⟩
    ⟨hθ₂.1.le, (hθ₂.2.trans hψ.2).le⟩
    (by linarith [(div_left_inj₀ (one_sub_cos_pos hψ).1.ne').mp heq])

private theorem cap_rescaled_jacobian_eq {d : ℕ} (hd : 1 ≤ d) (p : ℝ) (g : ℝ → ℝ)
    {ψ θ : ℝ} (hψ : ψ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 ψ) :
    |Real.sin θ / (1 - Real.cos ψ)| •
        capRescaledIntegrand d p g (1 - Real.cos ψ) ((1 - Real.cos θ) / (1 - Real.cos ψ)) =
      (1 - Real.cos ψ) ^ (-(p + (d : ℝ) / 2)) *
        ((Real.cos θ - Real.cos ψ) ^ p * Real.sin θ ^ (d - 1) * g (Real.cos θ)) := by
  let u : ℝ := 1 - Real.cos ψ; let t : ℝ := (1 - Real.cos θ) / u; let r : ℝ := ((d : ℝ) - 2) / 2
  have hu_pos : 0 < u := (one_sub_cos_pos hψ).1
  have hθ_Ioo : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans hψ.2⟩
  obtain ⟨hc1, hc2⟩ := one_sub_cos_pos hθ_Ioo
  have hsin_pos := Real.sin_pos_of_mem_Ioo hθ_Ioo; have ht_pos := div_pos hc1 hu_pos
  have hdiff : 0 < Real.cos θ - Real.cos ψ := cos_sub_cos_pos hθ.1.le hθ.2 hψ.2.le
  have h1ut : 1 - u * t = Real.cos θ := by dsimp only [t]; field_simp [hu_pos.ne']; ring
  have h2ut : 2 - u * t = 1 + Real.cos θ := by linarith
  have h1t : 1 - t = (Real.cos θ - Real.cos ψ) / u := by
    dsimp only [t]; field_simp [hu_pos.ne']; dsimp only [u]; ring
  have ht_prod : t * (2 - u * t) = Real.sin θ ^ 2 / u := by
    rw [h2ut]; dsimp only [t]; rw [div_mul_eq_mul_div,
      show (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 by
        linear_combination -(Real.sin_sq_add_cos_sq θ)]
  have hsin_rpow : (Real.sin θ ^ 2) ^ r * Real.sin θ = Real.sin θ ^ (d - 1) := by
    rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_pos.le, Nat.cast_ofNat,
      ← Real.rpow_add_one hsin_pos.ne', ← Real.rpow_natCast (Real.sin θ) (d - 1),
      Nat.cast_sub hd, Nat.cast_one]; congr 1; dsimp only [r]; ring
  have hu_rpow : u⁻¹ * u ^ (-p) * u ^ (-r) = u ^ (-(p + (d : ℝ) / 2)) := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
    congr 1; dsimp only [r]; ring
  have htr : t ^ r * (2 - u * t) ^ r = (Real.sin θ ^ 2) ^ r * u ^ (-r) := by
    rw [← Real.mul_rpow ht_pos.le (h2ut ▸ hc2.le), ht_prod,
      Real.div_rpow (sq_nonneg _) hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
  have h1tr : (1 - t) ^ p = (Real.cos θ - Real.cos ψ) ^ p * u ^ (-p) := by
    rw [h1t, Real.div_rpow hdiff.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
  change |Real.sin θ / u| • ((1 - t) ^ p * t ^ r * (2 - u * t) ^ r * g (1 - u * t)) =
    u ^ (-(p + (d : ℝ) / 2)) * ((Real.cos θ - Real.cos ψ) ^ p * Real.sin θ ^ (d - 1) * g _)
  rw [smul_eq_mul, abs_of_pos (div_pos hsin_pos hu_pos), h1ut,
    mul_assoc ((1 - t) ^ p) (t ^ r) ((2 - u * t) ^ r), htr, h1tr,
    show (Real.sin θ / u) * ((Real.cos θ - Real.cos ψ) ^ p * u ^ (-p) *
        ((Real.sin θ ^ 2) ^ r * u ^ (-r)) * g (Real.cos θ)) =
      (u⁻¹ * u ^ (-p) * u ^ (-r)) * ((Real.cos θ - Real.cos ψ) ^ p *
        ((Real.sin θ ^ 2) ^ r * Real.sin θ) * g (Real.cos θ)) by rw [div_eq_mul_inv]; ring,
    hu_rpow, hsin_rpow]

private theorem integral_cap_eq_rescaled {d : ℕ} (hd : 1 ≤ d) (p : ℝ) (g : ℝ → ℝ)
    {ψ : ℝ} (hψ : ψ ∈ Ioo 0 Real.pi) :
    ∫ θ in Ioo 0 ψ, (Real.cos θ - Real.cos ψ) ^ p * Real.sin θ ^ (d - 1) * g (Real.cos θ) =
      (1 - Real.cos ψ) ^ (p + (d : ℝ) / 2) *
        ∫ t in Ioo 0 1, capRescaledIntegrand d p g (1 - Real.cos ψ) t := by
  let u : ℝ := 1 - Real.cos ψ; have hu_pos : 0 < u := (one_sub_cos_pos hψ).1
  have hderiv : ∀ θ ∈ Ioo 0 ψ,
      HasDerivWithinAt (fun x ↦ (1 - Real.cos x) / u) (Real.sin θ / u) (Ioo 0 ψ) θ := fun θ _ ↦
    ((((hasDerivAt_const θ 1).sub (Real.hasDerivAt_cos θ)).div_const u).congr_deriv
      (by ring)).hasDerivWithinAt
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    (cap_rescaled_map_injOn hψ) (capRescaledIntegrand d p g u)
  rw [cap_rescaled_map_image hψ] at himg
  rw [himg, setIntegral_congr_fun measurableSet_Ioo
    (fun θ hθ ↦ cap_rescaled_jacobian_eq hd p g hψ hθ), integral_const_mul, ← mul_assoc,
    ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem continuousOn_integral_capRescaled {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : -1 < p)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun u ↦ ∫ t in Ioo 0 1, capRescaledIntegrand d p g u t) (Ioo 0 2) := by
  intro u₀ hu₀; rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hu₀)]
  let r : ℝ := ((d : ℝ) - 2) / 2; let b : ℝ := (u₀ + 2) / 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_lt : b < 2 := by dsimp only [b]; linarith [hu₀.2]
  have hu₀_mem : Ioo 0 b ∈ 𝓝 u₀ :=
    isOpen_Ioo.mem_nhds ⟨hu₀.1, by dsimp only [b]; linarith [hu₀.2]⟩
  let ψ : ℝ × ℝ → ℝ := fun z ↦ (2 - z.1 * z.2) ^ r * g (1 - z.1 * z.2)
  have hψ_cont : ContinuousOn ψ (Icc 0 b ×ˢ Icc 0 1) := fun z hz ↦
    (((continuousAt_const.sub (continuousAt_fst.mul continuousAt_snd)).rpow_const
      (Or.inl (by
        change 2 - z.1 * z.2 ≠ 0; nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2, hb_lt]))).mul
      (hg.continuousAt.comp (continuousAt_const.sub
        (continuousAt_fst.mul continuousAt_snd)))).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hψ_cont
  let M : ℝ := max 0 C
  have hbeta : IntegrableOn (fun t : ℝ ↦ t ^ r * (1 - t) ^ p) (Ioo 0 1) volume := by
    rw [show r = (d : ℝ) / 2 - 1 by dsimp only [r]; ring, show p = (p + 1) - 1 by ring]
    exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, by linarith⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ M * (t ^ r * (1 - t) ^ p)) ?_ ?_ (hbeta.const_mul M) ?_
  · filter_upwards [hu₀_mem] with u hu
    have hcont : ContinuousOn (capRescaledIntegrand d p g u) (Ioo 0 1) := fun t ht ↦
      ((((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (sub_pos.mpr ht.2).ne')).mul (continuousAt_id.rpow_const (Or.inl ht.1.ne'))).mul
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by nlinarith [hu.1, hu.2, ht.1, ht.2, hb_lt] : 2 - u * t ≠ 0)))).mul
        (hg.continuousAt.comp (continuousAt_const.sub
          (continuousAt_const.mul continuousAt_id))) |>.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hu₀_mem] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hψ_le : ‖ψ (u, t)‖ ≤ M :=
      (hC (u, t) ⟨⟨hu.1.le, hu.2.le⟩, ⟨ht.1.le, ht.2.le⟩⟩).trans (le_max_right 0 C)
    have ht_nn : 0 ≤ t ^ r * (1 - t) ^ p :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    have heq : capRescaledIntegrand d p g u t = ψ (u, t) * (t ^ r * (1 - t) ^ p) := by
      dsimp only [capRescaledIntegrand, ψ, r]; ring
    rw [heq, norm_mul, Real.norm_of_nonneg ht_nn]
    exact mul_le_mul_of_nonneg_right hψ_le ht_nn
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h2ut : 2 - u₀ * t ≠ 0 := by nlinarith [hu₀.1, hu₀.2, ht.1, ht.2]
    exact ((continuousAt_const.mul ((continuousAt_const.sub
      (continuousAt_id.mul continuousAt_const)).rpow_const (Or.inl h2ut))).mul
      (hg.continuousAt.comp (continuousAt_const.sub
        (continuousAt_id.mul continuousAt_const)))).tendsto

private def capDerivKernel (d : ℕ) (m : ℝ) (g : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  (Real.sin ψ / (m - 1)) * ∫ θ in Ioo 0 ψ,
    (Real.cos θ - Real.cos ψ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * g (Real.cos θ)

private theorem continuousOn_capDerivKernel {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m)
    {g : ℝ → ℝ} (hg : Continuous g) : ContinuousOn (capDerivKernel d m g) (Ioo 0 Real.pi) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hq : -1 < (2 - m) / (m - 1) := by
    have heq : (2 - m) / (m - 1) = 1 / (m - 1) - 1 := by field_simp [hm1]; ring
    linarith [one_div_pos.mpr (sub_pos.mpr hm)]
  let F : ℝ → ℝ := fun ψ ↦ (Real.sin ψ / (m - 1)) *
    ((1 - Real.cos ψ) ^ ((2 - m) / (m - 1) + (d : ℝ) / 2) *
      ∫ t in Ioo 0 1, capRescaledIntegrand d ((2 - m) / (m - 1)) g (1 - Real.cos ψ) t)
  have hmaps : MapsTo (fun ψ ↦ 1 - Real.cos ψ) (Ioo 0 Real.pi) (Ioo 0 2) := fun ψ hψ ↦
    ⟨(one_sub_cos_pos hψ).1, by dsimp only; linarith [(one_sub_cos_pos hψ).2]⟩
  have hF_cont : ContinuousOn F (Ioo 0 Real.pi) :=
    (Real.continuous_sin.div_const _).continuousOn.mul
      (((continuous_const.sub Real.continuous_cos).continuousOn.rpow_const fun ψ hψ ↦
        Or.inl (hmaps hψ).1.ne').mul ((continuousOn_integral_capRescaled hd hq hg).comp
          (continuous_const.sub Real.continuous_cos).continuousOn hmaps))
  exact hF_cont.congr fun ψ hψ ↦ by
    dsimp only [capDerivKernel, F]; rw [integral_cap_eq_rescaled hd _ g hψ]

private theorem hasDerivAt_cap_weighted {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    {g : ℝ → ℝ} (hg : Continuous g) (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun ψ ↦ ∫ θ in (0 : ℝ)..ψ,
        (Real.cos θ - Real.cos ψ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * g (Real.cos θ))
      (capDerivKernel d m g φ) φ := by
  let p : ℝ := 1 / (m - 1); let q : ℝ := (2 - m) / (m - 1)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hp_pos : 0 < p := one_div_pos.mpr hm1
  have hpm1 : p - 1 = q := by dsimp only [p, q]; field_simp [hm1.ne']; ring
  let I_cap : ℝ → ℝ := fun ψ ↦ ∫ θ in (0 : ℝ)..ψ,
    (Real.cos θ - Real.cos ψ) ^ p * Real.sin θ ^ (d - 1) * g (Real.cos θ)
  have hfub : ∀ {φ₁ φ₂ : ℝ}, 0 < φ₁ → φ₁ < φ₂ → φ₂ < Real.pi →
      ∫ ψ in φ₁..φ₂, capDerivKernel d m g ψ = I_cap φ₂ - I_cap φ₁ := by
    intro φ₁ φ₂ hφ₁ h12 hφ₂
    let T : Set (ℝ × ℝ) := {z | φ₁ < z.1 ∧ z.1 < φ₂ ∧ 0 < z.2 ∧ z.2 < z.1}
    have hT_open : IsOpen T := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_fst)))
    let Kf : (ℝ → ℝ) → ℝ × ℝ → ℝ := fun h ↦ T.indicator fun z ↦ (Real.sin z.1 / (m - 1)) *
      ((Real.cos z.2 - Real.cos z.1) ^ q * Real.sin z.2 ^ (d - 1) * h (Real.cos z.2))
    let K : ℝ × ℝ → ℝ := Kf g
    have hK_meas : Measurable K :=
      (((Real.continuous_sin.comp continuous_fst).div_const _).measurable.mul
        (((((Real.continuous_cos.comp continuous_snd).sub
          (Real.continuous_cos.comp continuous_fst)).measurable.pow_const q).mul
          ((Real.continuous_sin.comp continuous_snd).pow _).measurable).mul
          (hg.comp (Real.continuous_cos.comp continuous_snd)).measurable)).indicator
        hT_open.measurableSet
    have hKf_x : ∀ (h : ℝ → ℝ) {x : ℝ}, x ∈ Ioo φ₁ φ₂ →
        (fun y ↦ Kf h (x, y)) = (Ioo 0 x).indicator fun y ↦ (Real.sin x / (m - 1)) *
          ((Real.cos y - Real.cos x) ^ q * Real.sin y ^ (d - 1) * h (Real.cos y)) :=
      fun h {x} hx ↦ by
        ext y; dsimp only [Kf]; by_cases hy : y ∈ Ioo 0 x
        · rw [indicator_of_mem (⟨hx.1, hx.2, hy.1, hy.2⟩ : (x, y) ∈ T), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun (hz : (x, y) ∈ T) ↦ hy ⟨hz.2.2.1, hz.2.2.2⟩),
            indicator_of_notMem hy]
    have hKf_x0 : ∀ (h : ℝ → ℝ) {x : ℝ}, x ∉ Ioo φ₁ φ₂ →
        (fun y ↦ Kf h (x, y)) = fun _ ↦ 0 := fun h {x} hx ↦ by
      ext y; exact indicator_of_notMem (fun (hz : (x, y) ∈ T) ↦ hx ⟨hz.1, hz.2.1⟩) _
    have hslice_eq : ∀ h : ℝ → ℝ,
        (fun x ↦ ∫ y, Kf h (x, y)) = (Ioo φ₁ φ₂).indicator (capDerivKernel d m h) := fun h ↦ by
      ext x; by_cases hx : x ∈ Ioo φ₁ φ₂
      · rw [indicator_of_mem hx, hKf_x h hx, integral_indicator measurableSet_Ioo,
          capDerivKernel, ← integral_const_mul]
      · rw [indicator_of_notMem hx, hKf_x0 h hx]; simp
    have hslice_int : ∀ x, Integrable (fun y ↦ K (x, y)) volume := fun x ↦ by
      by_cases hx : x ∈ Ioo φ₁ φ₂
      · rw [hKf_x g hx, integrable_indicator_iff measurableSet_Ioo]
        exact ((integrableOn_strictSupport_invPow_kernel d hm
          ⟨hφ₁.trans hx.1, hx.2.trans hφ₂⟩).mul_continuousOn_of_subset
          (hg.comp Real.continuous_cos).continuousOn measurableSet_Ioo isCompact_Icc
          Ioo_subset_Icc_self).const_mul (Real.sin x / (m - 1))
      · rw [hKf_x0 g hx]; exact integrable_zero _ _ _
    have hK_int : Integrable K (volume.prod volume) := by
      rw [integrable_prod_iff hK_meas.aestronglyMeasurable]; refine ⟨ae_of_all _ hslice_int, ?_⟩
      have hnorm_K : ∀ z, ‖K z‖ = Kf (fun u ↦ |g u|) z := fun z ↦ by
        dsimp only [K, Kf]; by_cases hz : z ∈ T
        · have hz1 : z.1 ∈ Ioo 0 Real.pi := ⟨hφ₁.trans hz.1, hz.2.1.trans hφ₂⟩
          rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (div_pos (Real.sin_pos_of_mem_Ioo hz1) hm1),
            abs_of_pos (mul_pos (Real.rpow_pos_of_pos
              (cos_sub_cos_pos hz.2.2.1.le hz.2.2.2 hz1.2.le) _)
              (pow_pos (Real.sin_pos_of_mem_Ioo ⟨hz.2.2.1, hz.2.2.2.trans hz1.2⟩) _))]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero]
      simp_rw [hnorm_K]
      rw [hslice_eq (fun u ↦ |g u|), integrable_indicator_iff measurableSet_Ioo]
      have hsub : Icc φ₁ φ₂ ⊆ Ioo 0 Real.pi := fun x hx ↦ ⟨hφ₁.trans_le hx.1, hx.2.trans_lt hφ₂⟩
      exact ((continuousOn_capDerivKernel hd hm hg.abs).mono hsub).integrableOn_compact
        isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have hlhs : ∫ x, ∫ y, K (x, y) = ∫ ψ in φ₁..φ₂, capDerivKernel d m g ψ := by
      rw [hslice_eq g, integral_indicator measurableSet_Ioo,
        intervalIntegral.integral_of_le h12.le, integral_Ioc_eq_integral_Ioo]
    have hrhs : ∫ y, ∫ x, K (x, y) = I_cap φ₂ - I_cap φ₁ := by
      let fc (c y : ℝ) := (Real.cos y - Real.cos c) ^ p * Real.sin y ^ (d - 1) * g (Real.cos y)
      let f₂ := fc φ₂; let f₁ := fc φ₁
      have hfn : ∀ y, (∫ x, K (x, y)) =
          (Ioo 0 φ₂).indicator f₂ y - (Ioo 0 φ₁).indicator f₁ y := fun y ↦ by
        by_cases hy2 : y ∈ Ioo 0 φ₂
        · let a : ℝ := max φ₁ y; have ha_lt : a < φ₂ := max_lt h12 hy2.2
          have hcongr : (fun x ↦ K (x, y)) = (Ioo a φ₂).indicator (fun x ↦
              (Real.sin y ^ (d - 1) * g (Real.cos y)) *
                ((Real.sin x / (m - 1)) * (Real.cos y - Real.cos x) ^ q)) := by
            ext x; dsimp only [K, Kf]
            have hiff : (x, y) ∈ T ↔ x ∈ Ioo a φ₂ := by
              simp only [T, a, Set.mem_ofPred_eq, mem_Ioo, max_lt_iff, hy2.1, true_and]; tauto
            by_cases hx : x ∈ Ioo a φ₂
            · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]; ring
            · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]
          rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul]
          let Φ : ℝ → ℝ := fun x ↦ (Real.cos y - Real.cos x) ^ p
          have hΦ_cont : ContinuousOn Φ (Icc a φ₂) :=
            ((continuous_const.sub Real.continuous_cos).rpow_const
              fun _ ↦ Or.inr hp_pos.le).continuousOn
          have hΦ_deriv : ∀ x ∈ Ioo a φ₂,
              HasDerivAt Φ ((Real.sin x / (m - 1)) * (Real.cos y - Real.cos x) ^ q) x := by
            intro x hx; have hyx : y < x := (le_max_right φ₁ y).trans_lt hx.1
            refine (((hasDerivAt_const x (Real.cos y)).sub (Real.hasDerivAt_cos x)).rpow_const
              (Or.inl (cos_sub_cos_pos hy2.1.le hyx (hx.2.trans hφ₂).le).ne')).congr_deriv ?_
            simp only [Pi.sub_apply]; rw [hpm1]; dsimp only [p]; ring
          have hΦ_nn : ∀ x ∈ Ioo a φ₂,
              0 ≤ (Real.sin x / (m - 1)) * (Real.cos y - Real.cos x) ^ q := fun x hx ↦ by
            have hyx : y < x := (le_max_right φ₁ y).trans_lt hx.1
            exact mul_nonneg (div_nonneg
              (Real.sin_pos_of_mem_Ioo ⟨hy2.1.trans hyx, hx.2.trans hφ₂⟩).le hm1.le)
              (Real.rpow_nonneg (cos_sub_cos_pos hy2.1.le hyx (hx.2.trans hφ₂).le).le _)
          have hint_d : IntervalIntegrable
              (fun x ↦ (Real.sin x / (m - 1)) * (Real.cos y - Real.cos x) ^ q) volume a φ₂ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt.le).mpr
              (intervalIntegral.integrableOn_deriv_of_nonneg hΦ_cont hΦ_deriv hΦ_nn)
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_lt.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt.le hΦ_cont hΦ_deriv hint_d,
            indicator_of_mem hy2]
          by_cases hy1 : y < φ₁
          · rw [indicator_of_mem (⟨hy2.1, hy1⟩ : y ∈ Ioo 0 φ₁),
              show a = φ₁ from max_eq_left hy1.le]; dsimp only [Φ, f₂, f₁, fc]; ring
          · rw [indicator_of_notMem (fun hz : y ∈ Ioo 0 φ₁ ↦ hy1 hz.2),
              show a = y from max_eq_right (not_lt.mp hy1)]
            dsimp only [Φ, f₂, fc]; rw [sub_self, Real.zero_rpow hp_pos.ne']; ring
        · rw [indicator_of_notMem hy2,
            indicator_of_notMem (fun hz : y ∈ Ioo 0 φ₁ ↦ hy2 ⟨hz.1, hz.2.trans h12⟩), sub_self]
          rw [show (fun x ↦ K (x, y)) = fun _ ↦ 0 from funext fun _ ↦ indicator_of_notMem
            (fun (hz : (_, y) ∈ T) ↦ hy2 ⟨hz.2.2.1, hz.2.2.2.trans hz.2.1⟩) _]; simp
      have hf_int : ∀ c : ℝ, Integrable ((Ioo 0 c).indicator (fc c)) volume := fun c ↦
        (integrable_indicator_iff measurableSet_Ioo).mpr
          (((((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le).mul
            (Real.continuous_sin.pow _)).mul (hg.comp Real.continuous_cos)).continuousOn
              |>.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
      rw [funext hfn, integral_sub (hf_int φ₂) (hf_int φ₁), integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hφ₁.trans h12).le,
        ← intervalIntegral.integral_of_le hφ₁.le]
    rw [← hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int, hrhs]
  let φ₁ : ℝ := φ / 2; have hφ₁_pos := half_pos hφ.1; have hφ₁_lt := half_lt_self hφ.1
  have hJ_cont := continuousOn_capDerivKernel hd hm hg
  have hJ_int : IntervalIntegrable (capDerivKernel d m g) volume φ₁ φ :=
    (hJ_cont.mono (uIcc_of_le hφ₁_lt.le ▸ fun x hx ↦
      ⟨hφ₁_pos.trans_le hx.1, hx.2.trans_lt hφ.2⟩)).intervalIntegrable
  refine ((intervalIntegral.integral_hasDerivAt_right hJ_int
    (hJ_cont.stronglyMeasurableAtFilter isOpen_Ioo φ hφ)
    (hJ_cont.continuousAt (isOpen_Ioo.mem_nhds hφ))).const_add
    (I_cap φ₁)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ₁_lt, hφ.2⟩] with ψ hψ
  change I_cap ψ = I_cap φ₁ + ∫ u in φ₁..ψ, capDerivKernel d m g u
  rw [hfub hφ₁_pos hψ.1 hψ.2, add_sub_cancel]

/-- Derivative of `capDenom d m` at `φ ∈ (0, π)` (`1 ≤ d`, `1 < m`). -/
theorem hasDerivAt_capDenom {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (capDenom d m) ((Real.sin φ / (m - 1)) * ∫ θ in (0 : ℝ)..φ,
      (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1)) φ := by
  have h := hasDerivAt_cap_weighted hd hm (g := fun _ ↦ 1) continuous_const hφ
  rw [capDerivKernel, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hφ.1.le]
    at h; simp only [mul_one] at h; rwa [← funext (capDenom_def d m)] at h

/-- Derivative of `capNumer d m` at `φ ∈ (0, π)` (`1 ≤ d`, `1 < m`). -/
theorem hasDerivAt_capNumer {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (capNumer d m) ((Real.sin φ / (m - 1)) * ∫ θ in (0 : ℝ)..φ,
      (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) φ := by
  have h := hasDerivAt_cap_weighted hd hm (g := id) continuous_id hφ
  rw [capDerivKernel, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hφ.1.le]
    at h; simp only [id_eq] at h; rwa [← funext (capNumer_def d m)] at h

/-! ### 2. Cap Centre-of-Mass ODE, Monotonicity of `s(φ)`, and Derivative of `F(φ)` -/

private theorem cap_invPow_div_denom_closed {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    ((∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
          Real.sin θ ^ (d - 1)) / capDenom d m φ =
        (capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ) / Real.sin φ ^ 2) ∧
      ((∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
          Real.sin θ ^ (d - 1) * Real.cos θ) / capDenom d m φ =
        1 + Real.cos φ * ((capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ) /
          Real.sin φ ^ 2)) := by
  let κ : ℝ := (bifurcationF d m φ)⁻¹; let s : ℝ := capCMNorm d m φ
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m := by linarith
  have hsin := Real.sin_pos_of_mem_Ioo hφ; have hs : 0 < s := capCMNorm_pos d hm hφ
  have hκ : 0 < κ := inv_pos.mpr (bifurcationF_pos hd hm hφ)
  obtain ⟨h1, hs_eq⟩ :=
    (strictSupport_consistency_iff hd hm hκ hs hφ).mpr ⟨rfl, inv_inv (bifurcationF d m φ)⟩
  obtain ⟨hB_sys, _, _, hA_val⟩ := lemma_ABC_strictSupport hd hm hκ hs hφ (northPole d) h1 hs_eq
  let γ : ℝ := (m - 1) * κ * s / m; have hγ : 0 < γ := div_pos (mul_pos (mul_pos hm1 hκ) hs) hm0
  let w : ℝ := Metric.unitSphereArea d * γ ^ ((2 - m) / (m - 1))
  have hwD : w * capDenom d m φ = γ⁻¹ := by
    dsimp only [w]
    rw [show (2 - m) / (m - 1) = -1 + 1 / (m - 1) by field_simp [hm1.ne']; ring,
      Real.rpow_add hγ, Real.rpow_neg_one, show Metric.unitSphereArea d *
        (γ⁻¹ * γ ^ (1 / (m - 1))) * capDenom d m φ =
        γ⁻¹ * (Metric.unitSphereArea d * γ ^ (1 / (m - 1)) * capDenom d m φ) by ring, h1, mul_one]
  have hw_ne : w ≠ 0 := fun hw0 ↦
    hγ.ne' (inv_eq_zero.mp ((zero_mul _).symm.trans (hw0 ▸ hwD)).symm)
  have hA := momentA_strictSupportProfile hd hm hκ hs ⟨hφ.1, hφ.2.le⟩ (northPole d)
  have hB := momentB_strictSupportProfile hd hm hκ hs ⟨hφ.1, hφ.2.le⟩ (northPole d)
  refine ⟨by rw [← mul_div_mul_left _ _ hw_ne, ← hA, hwD, div_inv_eq_mul, mul_comm, hA_val]
             dsimp only [γ]; field_simp [hm1.ne', hm0.ne', hκ.ne', hs.ne', hsin.ne']
             dsimp only [s]; ring, ?_⟩
  rw [← mul_div_mul_left _ _ hw_ne, ← hB, hwD, div_inv_eq_mul, mul_comm, hB_sys, hA_val]
  dsimp only [γ]; field_simp [hm1.ne', hm0.ne', hκ.ne', hs.ne', hsin.ne']; dsimp only [s]; ring

/-- Nonlinear differential equation for `capCMNorm d m` on `(0, π)` (`HasDerivAt` form). -/
theorem lemma_capCMNorm_hasDerivAt {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (capCMNorm d m) ((1 + (d : ℝ) * (m - 1) * capCMNorm d m φ * Real.cos φ -
        (1 + (d : ℝ) * (m - 1)) * capCMNorm d m φ ^ 2) / ((m - 1) * Real.sin φ)) φ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hD := capDenom_pos d hm hφ
  have hsin := Real.sin_pos_of_mem_Ioo hφ
  obtain ⟨hA_div, hB_div⟩ := cap_invPow_div_denom_closed hd hm hφ
  nth_rw 1 [funext (capCMNorm_def d m)]
  refine ((hasDerivAt_capNumer hd hm hφ).div (hasDerivAt_capDenom hd hm hφ) hD.ne').congr_deriv ?_
  let IA : ℝ := ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
    Real.sin θ ^ (d - 1)
  let IB : ℝ := ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
    Real.sin θ ^ (d - 1) * Real.cos θ
  rw [show (Real.sin φ / (m - 1) * IB * capDenom d m φ -
        capNumer d m φ * (Real.sin φ / (m - 1) * IA)) / capDenom d m φ ^ 2 =
      (Real.sin φ / (m - 1)) * (IB / capDenom d m φ - capCMNorm d m φ * (IA / capDenom d m φ)) by
      rw [capCMNorm_def]; field_simp [hm1.ne', hD.ne'], hB_div, hA_div]
  field_simp [hm1.ne', hsin.ne']; linear_combination Real.sin_sq_add_cos_sq φ

/-- Nonlinear differential equation for `deriv (capCMNorm d m)` on `(0, π)`. -/
theorem lemma_capCMNorm_deriv {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : deriv (capCMNorm d m) φ =
      (1 + (d : ℝ) * (m - 1) * capCMNorm d m φ * Real.cos φ -
        (1 + (d : ℝ) * (m - 1)) * capCMNorm d m φ ^ 2) / ((m - 1) * Real.sin φ) :=
  (lemma_capCMNorm_hasDerivAt hd hm hφ).deriv

/-- Right-hand endpoint limit `lim_{φ → 0⁺} capCMNorm d m φ = 1` for `1 < m`. -/
theorem tendsto_capCMNorm_nhdsGT_zero (d : ℕ) {m : ℝ} (hm : 1 < m) :
    Tendsto (capCMNorm d m) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Real.cos_zero ▸ Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ using (cos_lt_capCMNorm d hm hφ).le
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with φ hφ using (capCMNorm_lt_one d hm hφ).le

/-- Left-hand endpoint limit `lim_{φ → π⁻} capCMNorm d m φ = 1 / (1 + d (m - 1))`. -/
theorem tendsto_capCMNorm_nhdsLT_pi {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (capCMNorm d m) (𝓝[<] Real.pi) (𝓝 (1 / (1 + (d : ℝ) * (m - 1)))) := by
  have hcont : ContinuousAt (capCMNorm d m) Real.pi := by
    rw [funext (capCMNorm_def d m)]
    exact (continuous_capNumer d hm).continuousAt.div (continuous_capDenom d hm).continuousAt
      (capDenom_pos_of_mem_Ioc d hm ⟨Real.pi_pos, le_rfl⟩).ne'
  exact capCMNorm_pi hd hm ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

private theorem deriv_capCMNorm_neg {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : deriv (capCMNorm d m) φ < 0 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hD := capDenom_pos d hm hφ
  let p : ℝ := 1 / (m - 1); let q : ℝ := (2 - m) / (m - 1)
  have hqp : q + 1 = p := by dsimp only [p, q]; field_simp [hm1.ne']; ring
  let w : ℝ → ℝ := fun θ ↦ (Real.cos θ - Real.cos φ) ^ q * Real.sin θ ^ (d - 1)
  have hw_int : IntegrableOn w (Ioo 0 φ) volume :=
    integrableOn_strictSupport_invPow_kernel d hm hφ
  have hw_mul_int : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn (fun θ ↦ w θ * g θ) (Ioo 0 φ)
      volume := fun hg ↦ hw_int.mul_continuousOn_of_subset hg.continuousOn measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self
  let IA : ℝ := ∫ θ in Ioo 0 φ, w θ; let IB : ℝ := ∫ θ in Ioo 0 φ, w θ * Real.cos θ
  let IC : ℝ := ∫ θ in Ioo 0 φ, w θ * Real.cos θ ^ 2
  have hw_pos : ∀ θ ∈ Ioo 0 φ, 0 < w θ := fun θ hθ ↦ mul_pos
    (Real.rpow_pos_of_pos (cos_sub_cos_pos hθ.1.le hθ.2 hφ.2.le) _)
    (pow_pos (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans hφ.2⟩) _)
  have hw_cont : ∀ θ ∈ Ioo 0 φ, ContinuousAt w θ := fun θ hθ ↦
    (((Real.continuous_cos.sub continuous_const).continuousAt).rpow_const (Or.inl
      (cos_sub_cos_pos hθ.1.le hθ.2 hφ.2.le).ne')).mul (Real.continuous_sin.pow _).continuousAt
  have hIA_pos : 0 < IA := setIntegral_Ioo_pos_of_pos_at hw_int (fun θ hθ ↦ (hw_pos θ hθ).le)
    ⟨half_pos hφ.1, half_lt_self hφ.1⟩ (hw_cont _ ⟨half_pos hφ.1, half_lt_self hφ.1⟩)
    (hw_pos _ ⟨half_pos hφ.1, half_lt_self hφ.1⟩)
  let r : ℝ := IB / IA; let θ₀ : ℝ := if r = Real.cos (φ / 3) then 2 * φ / 3 else φ / 3
  have hθ₀ : θ₀ ∈ Ioo 0 φ := by dsimp only [θ₀]; split_ifs <;> constructor <;> linarith [hφ.1]
  have hne : Real.cos θ₀ - r ≠ 0 := by
    dsimp only [θ₀]; split_ifs with heq
    · linarith [cos_sub_cos_pos (θ := φ / 3) (φ := 2 * φ / 3)
        (by linarith [hφ.1]) (by linarith [hφ.1]) (by linarith [hφ.1, hφ.2])]
    · exact sub_ne_zero.mpr (Ne.symm heq)
  have hquad_pos : 0 < ∫ θ in Ioo 0 φ, w θ * (Real.cos θ - r) ^ 2 :=
    setIntegral_Ioo_pos_of_pos_at (hw_mul_int ((Real.continuous_cos.sub continuous_const).pow 2))
      (fun θ hθ ↦ mul_nonneg (hw_pos θ hθ).le (sq_nonneg _)) hθ₀
      ((hw_cont θ₀ hθ₀).mul (((Real.continuous_cos.sub continuous_const).pow 2).continuousAt))
      (mul_pos (hw_pos θ₀ hθ₀) (sq_pos_of_ne_zero hne))
  have hiC : IntegrableOn (fun θ ↦ w θ * Real.cos θ ^ 2) (Ioo 0 φ) volume :=
    hw_mul_int (g := fun θ ↦ Real.cos θ ^ 2) (Real.continuous_cos.pow 2)
  have hiB := hw_mul_int Real.continuous_cos
  have hi23 : IntegrableOn (fun θ ↦ -(2 * r) * (w θ * Real.cos θ) + r ^ 2 * w θ)
      (Ioo 0 φ) volume := IntegrableOn.congr_fun
    ((hiB.const_mul (-(2 * r))).add (hw_int.const_mul (r ^ 2))) (fun _ _ ↦ rfl) measurableSet_Ioo
  have hquad_eq : ∫ θ in Ioo 0 φ, w θ * (Real.cos θ - r) ^ 2 = (IA * IC - IB ^ 2) / IA := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ show w θ * (Real.cos θ - r) ^ 2 =
        w θ * Real.cos θ ^ 2 + (-(2 * r) * (w θ * Real.cos θ) + r ^ 2 * w θ) by ring,
      integral_add hiC hi23, integral_add (hiB.const_mul (-(2 * r))) (hw_int.const_mul (r ^ 2)),
      integral_const_mul, integral_const_mul]
    change IC + (-(2 * r) * IB + r ^ 2 * IA) = (IA * IC - IB ^ 2) / IA
    dsimp only [r]; field_simp [hIA_pos.ne']; ring
  have hcs_neg : IB ^ 2 - IA * IC < 0 := by
    linarith [(div_pos_iff_of_pos_right hIA_pos).mp (hquad_eq ▸ hquad_pos)]
  have hD_eq : capDenom d m φ = IB - Real.cos φ * IA := by
    rw [capDenom_def, intervalIntegral.integral_of_le hφ.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_sub hiB (hw_int.const_mul (Real.cos φ))]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    dsimp only [w]; change (Real.cos θ - Real.cos φ) ^ p * Real.sin θ ^ (d - 1) = _ - _
    rw [← hqp, Real.rpow_add_one (cos_sub_cos_pos hθ.1.le hθ.2 hφ.2.le).ne']; ring
  have hN_eq : capNumer d m φ = IC - Real.cos φ * IB := by
    rw [capNumer_def, intervalIntegral.integral_of_le hφ.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_sub hiC (hiB.const_mul (Real.cos φ))]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    dsimp only [w]; change (Real.cos θ - Real.cos φ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ = _
    rw [← hqp, Real.rpow_add_one (cos_sub_cos_pos hθ.1.le hθ.2 hφ.2.le).ne']; ring
  have hdN := hasDerivAt_capNumer hd hm hφ; have hdD := hasDerivAt_capDenom hd hm hφ
  rw [intervalIntegral.integral_of_le hφ.1.le, integral_Ioc_eq_integral_Ioo] at hdN hdD
  have hq_d := hdN.fun_div hdD hD.ne'; rw [← funext (capCMNorm_def d m)] at hq_d
  have hderiv_quot : deriv (capCMNorm d m) φ =
      (Real.sin φ / ((m - 1) * capDenom d m φ ^ 2)) * (IB ^ 2 - IA * IC) := by
    rw [hq_d.deriv]
    change ((Real.sin φ / (m - 1) * IB) * capDenom d m φ -
      capNumer d m φ * (Real.sin φ / (m - 1) * IA)) / capDenom d m φ ^ 2 = _
    rw [hD_eq, hN_eq]; field_simp [hm1.ne', hD.ne']; ring
  have hsin := Real.sin_pos_of_mem_Ioo hφ
  rw [hderiv_quot]; exact mul_neg_of_pos_of_neg (by positivity) hcs_neg

private theorem continuousOn_capCMNorm_Ioc (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (capCMNorm d m) (Ioc 0 Real.pi) := fun φ hφ ↦ by
  rw [funext (capCMNorm_def d m)]
  exact (continuous_capNumer d hm).continuousWithinAt.div
    (continuous_capDenom d hm).continuousWithinAt (capDenom_pos_of_mem_Ioc d hm hφ).ne'

private theorem strictAntiOn_capCMNorm_Ioc {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    StrictAntiOn (capCMNorm d m) (Ioc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) (continuousOn_capCMNorm_Ioc d hm) ?_
  rw [interior_Ioc]; exact fun φ hφ ↦ deriv_capCMNorm_neg hd hm hφ

/-- Strict decreasing property of `capCMNorm d m` on `(0, π)` (`1 ≤ d`, `1 < m`). -/
theorem lemma_capCMNorm_strictAntiOn {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    StrictAntiOn (capCMNorm d m) (Ioo 0 Real.pi) :=
  (strictAntiOn_capCMNorm_Ioc hd hm).mono Ioo_subset_Ioc_self

/-- Strict lower and upper bounds `1 / (1 + d (m - 1)) < capCMNorm d m φ < 1` on `(0, π)`. -/
theorem capCMNorm_gt_one_div {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    1 / (1 + (d : ℝ) * (m - 1)) < capCMNorm d m φ ∧ capCMNorm d m φ < 1 :=
  ⟨capCMNorm_pi hd hm ▸ strictAntiOn_capCMNorm_Ioc hd hm ⟨hφ.1, hφ.2.le⟩ ⟨Real.pi_pos, le_rfl⟩
    hφ.2, capCMNorm_lt_one d hm hφ⟩

/-- Derivative of `bifurcationF d m` on `(0, π)` in terms of `bifurcationG d m`. -/
theorem hasDerivAt_bifurcationF {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : HasDerivAt (bifurcationF d m)
      (bifurcationF d m φ * bifurcationG d m φ /
        ((m - 1) * capCMNorm d m φ * Real.sin φ)) φ := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hD := capDenom_pos d hm hφ
  have hsin := Real.sin_pos_of_mem_Ioo hφ; have hs := capCMNorm_pos d hm hφ
  obtain ⟨hA_div, hB_div⟩ := cap_invPow_div_denom_closed hd hm hφ
  let C_F : ℝ := ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1)
  have hd_prod : HasDerivAt (fun ψ ↦ C_F * capNumer d m ψ * capDenom d m ψ ^ (m - 2)) _ φ :=
    ((hasDerivAt_capNumer hd hm hφ).const_mul C_F).mul
      ((hasDerivAt_capDenom hd hm hφ).rpow_const (Or.inl hD.ne'))
  nth_rw 1 [funext (bifurcationF_def d m)]; refine hd_prod.congr_deriv ?_
  let IA : ℝ := ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
    Real.sin θ ^ (d - 1)
  let IB : ℝ := ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
    Real.sin θ ^ (d - 1) * Real.cos θ
  have hF_eq : C_F * capNumer d m φ * capDenom d m φ ^ (m - 2) = bifurcationF d m φ := rfl
  change C_F * (Real.sin φ / (m - 1) * IB) * capDenom d m φ ^ (m - 2) +
    C_F * capNumer d m φ * (Real.sin φ / (m - 1) * IA * (m - 2) *
      capDenom d m φ ^ (m - 2 - 1)) = _
  have hfactor : C_F * (Real.sin φ / (m - 1) * IB) * capDenom d m φ ^ (m - 2) +
        C_F * capNumer d m φ * (Real.sin φ / (m - 1) * IA * (m - 2) *
          capDenom d m φ ^ (m - 2 - 1)) =
      bifurcationF d m φ * (Real.sin φ / (m - 1)) *
        ((IB / capDenom d m φ) / capCMNorm d m φ + (m - 2) * (IA / capDenom d m φ)) := by
    rw [← hF_eq, Real.rpow_sub_one hD.ne' (m - 2),
      show capNumer d m φ = capCMNorm d m φ * capDenom d m φ by
        rw [capCMNorm_def, div_mul_cancel₀ _ hD.ne']]
    field_simp [hm1.ne', hD.ne', hs.ne']
  rw [hfactor, hB_div, hA_div, bifurcationG_eq_one_add]; field_simp [hm1.ne', hs.ne', hsin.ne']
  linear_combination bifurcationF d m φ * Real.sin_sq_add_cos_sq φ

/-- Sign equivalence `0 < deriv (bifurcationF d m) φ ↔ 0 < bifurcationG d m φ` on `(0, π)`. -/
theorem deriv_bifurcationF_pos_iff {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : 0 < deriv (bifurcationF d m) φ ↔ 0 < bifurcationG d m φ := by
  rw [(hasDerivAt_bifurcationF hd hm hφ).deriv]
  have hden : 0 < (m - 1) * capCMNorm d m φ * Real.sin φ :=
    mul_pos (mul_pos (sub_pos.mpr hm) (capCMNorm_pos d hm hφ)) (Real.sin_pos_of_mem_Ioo hφ)
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left (bifurcationF_pos hd hm hφ)]

/-- Sign equivalence `deriv (bifurcationF d m) φ < 0 ↔ bifurcationG d m φ < 0` on `(0, π)`. -/
theorem deriv_bifurcationF_neg_iff {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : deriv (bifurcationF d m) φ < 0 ↔ bifurcationG d m φ < 0 := by
  rw [(hasDerivAt_bifurcationF hd hm hφ).deriv]; have hF := bifurcationF_pos hd hm hφ
  have hden : 0 < (m - 1) * capCMNorm d m φ * Real.sin φ :=
    mul_pos (mul_pos (sub_pos.mpr hm) (capCMNorm_pos d hm hφ)) (Real.sin_pos_of_mem_Ioo hφ)
  constructor <;> intro h
  · have hmul := mul_neg_of_neg_of_pos h hden; rw [div_mul_cancel₀ _ hden.ne'] at hmul; nlinarith
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hF h) hden

/-- Zero equivalence `deriv (bifurcationF d m) φ = 0 ↔ bifurcationG d m φ = 0` on `(0, π)`. -/
theorem deriv_bifurcationF_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : deriv (bifurcationF d m) φ = 0 ↔ bifurcationG d m φ = 0 := by
  rw [(hasDerivAt_bifurcationF hd hm hφ).deriv]
  have hden : (m - 1) * capCMNorm d m φ * Real.sin φ ≠ 0 :=
    (mul_pos (mul_pos (sub_pos.mpr hm) (capCMNorm_pos d hm hφ)) (Real.sin_pos_of_mem_Ioo hφ)).ne'
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (bifurcationF_pos hd hm hφ).ne']

/-! ### 3. Critical-Point Derivative and Endpoint Asymptotics of `G(φ)` -/

private theorem hasDerivAt_bifurcationG {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) : HasDerivAt (bifurcationG d m)
      ((m - 1) * ((d : ℝ) + 1) *
          (-Real.sin φ * capCMNorm d m φ + Real.cos φ * deriv (capCMNorm d m) φ) +
        2 * (m - 2) * (1 + (d : ℝ) * (m - 1)) * capCMNorm d m φ *
          deriv (capCMNorm d m) φ) φ := by
  have hs' := (lemma_capCMNorm_hasDerivAt hd hm hφ).differentiableAt.hasDerivAt
  nth_rw 1 [funext (bifurcationG_eq_one_add d m)]
  have h1 := ((Real.hasDerivAt_cos φ).const_mul ((m - 1) * ((d : ℝ) + 1))).fun_mul hs'
  have h2 := (hs'.fun_pow 2).const_mul ((m - 2) * (1 + (d : ℝ) * (m - 1)))
  refine (((hasDerivAt_const φ (1 : ℝ)).fun_add h1).fun_add h2).congr_deriv ?_
  push_cast; ring

private theorem continuousOn_bifurcationG_Ioo {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (bifurcationG d m) (Ioo 0 Real.pi) := fun _ hφ ↦
  (hasDerivAt_bifurcationG hd hm hφ).continuousAt.continuousWithinAt

private theorem one_sub_sq_capCMNorm_pos_of_bifurcationG_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {m φ₀ : ℝ} (hm : 1 < m) (hφ₀ : φ₀ ∈ Ioo 0 Real.pi) (hG0 : bifurcationG d m φ₀ = 0) :
    0 < 1 - (m - 2) ^ 2 * capCMNorm d m φ₀ ^ 2 := by
  let s : ℝ := capCMNorm d m φ₀; have hs_pos := capCMNorm_pos d hm hφ₀
  have hs_lt : s < 1 := capCMNorm_lt_one d hm hφ₀
  rcases le_or_gt m 2 with hm2 | hm2
  · nlinarith [sq_nonneg (m - 2), sq_nonneg s, (by nlinarith : (m - 2) ^ 2 < 1),
      (by nlinarith : s ^ 2 < 1)]
  · have hm1 : 0 < m - 1 := sub_pos.mpr hm; have h1dm : 0 < 1 + (d : ℝ) * (m - 1) := by positivity
    have hc_gt : -1 < Real.cos φ₀ := by linarith [(one_sub_cos_pos hφ₀).2]
    have hG_exp := (bifurcationG_eq_one_add d m φ₀).symm.trans hG0
    have hmul_gt : -(m - 1) * ((d : ℝ) + 1) * s < (m - 1) * ((d : ℝ) + 1) * Real.cos φ₀ * s := by
      have : 0 < (m - 1) * ((d : ℝ) + 1) * s := by positivity
      nlinarith
    have hquad_lt : ((m - 2) * s - 1) * ((1 + (d : ℝ) * (m - 1)) * s - 1) < 0 := by
      have : ((m - 2) * s - 1) * ((1 + (d : ℝ) * (m - 1)) * s - 1) =
          1 - (m - 1) * ((d : ℝ) + 1) * s + (m - 2) * (1 + (d : ℝ) * (m - 1)) * s ^ 2 := by ring
      linarith
    have hs_gt := (capCMNorm_gt_one_div hd hm hφ₀).1
    have hfac_pos : 0 < (1 + (d : ℝ) * (m - 1)) * s - 1 := by
      rw [div_lt_iff₀ h1dm] at hs_gt; dsimp only [s]; linarith
    nlinarith [mul_pos (by linarith : 0 < m - 2) hs_pos]

/-- Closed-form derivative of `bifurcationG d m` at any interior zero `φ₀ ∈ (0, π)`. -/
theorem deriv_bifurcationG_of_eq_zero {d : ℕ} (hd : 1 ≤ d) {m φ₀ : ℝ} (hm : 1 < m)
    (hφ₀ : φ₀ ∈ Ioo 0 Real.pi) (hG0 : bifurcationG d m φ₀ = 0) :
    deriv (bifurcationG d m) φ₀ =
      -(m - 1) * ((d : ℝ) + 1) * (m - 2) * Real.sin φ₀ * capCMNorm d m φ₀ ^ 3 *
        ((m - 1) * ((d : ℝ) - 1) + 2) / (1 - (m - 2) ^ 2 * capCMNorm d m φ₀ ^ 2) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hs := capCMNorm_pos d hm hφ₀; have hsin := Real.sin_pos_of_mem_Ioo hφ₀
  have hden := one_sub_sq_capCMNorm_pos_of_bifurcationG_eq_zero hd hm hφ₀ hG0
  have hG_exp := (bifurcationG_eq_one_add d m φ₀).symm.trans hG0
  have hc_eq : Real.cos φ₀ = -(1 + (m - 2) * (1 + (d : ℝ) * (m - 1)) * capCMNorm d m φ₀ ^ 2) /
      ((m - 1) * ((d : ℝ) + 1) * capCMNorm d m φ₀) := by
    field_simp [hm1.ne', hd1.ne', hs.ne']; linarith
  have hsin2 : Real.sin φ₀ ^ 2 = 1 - Real.cos φ₀ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq φ₀
  rw [(hasDerivAt_bifurcationG hd hm hφ₀).deriv, lemma_capCMNorm_deriv hd hm hφ₀]
  field_simp [hm1.ne', hsin.ne', hden.ne']; rw [hsin2, hc_eq]
  field_simp [hm1.ne', hd1.ne', hs.ne']; ring

/-- For `2 < m`, `deriv (bifurcationG d m) φ₀ < 0` at every root `φ₀ ∈ (0, π)` of
`bifurcationG d m`. -/
theorem lemma_bifurcationG_deriv_neg_of_eq_zero {d : ℕ} (hd : 1 ≤ d) {m φ₀ : ℝ} (hm : 2 < m)
    (hφ₀ : φ₀ ∈ Ioo 0 Real.pi) (hG0 : bifurcationG d m φ₀ = 0) :
    deriv (bifurcationG d m) φ₀ < 0 := by
  have hm1 : 1 < m := by linarith
  rw [deriv_bifurcationG_of_eq_zero hd hm1 hφ₀ hG0]
  have hs := capCMNorm_pos d hm1 hφ₀; have hsin := Real.sin_pos_of_mem_Ioo hφ₀
  have hd_ge : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hd)
  have hfac : 0 < (m - 1) * ((d : ℝ) - 1) + 2 := by nlinarith
  have hnum_pos : 0 < (m - 1) * ((d : ℝ) + 1) * (m - 2) * Real.sin φ₀ *
      capCMNorm d m φ₀ ^ 3 * ((m - 1) * ((d : ℝ) - 1) + 2) := by positivity
  exact div_neg_of_neg_of_pos (by linarith)
    (one_sub_sq_capCMNorm_pos_of_bifurcationG_eq_zero hd hm1 hφ₀ hG0)

/-- For `1 < m < 2`, `0 < deriv (bifurcationG d m) φ₀` at every root `φ₀ ∈ (0, π)` of
`bifurcationG d m`. -/
theorem lemma_bifurcationG_deriv_pos_of_eq_zero {d : ℕ} (hd : 1 ≤ d) {m φ₀ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hφ₀ : φ₀ ∈ Ioo 0 Real.pi) (hG0 : bifurcationG d m φ₀ = 0) :
    0 < deriv (bifurcationG d m) φ₀ := by
  rw [deriv_bifurcationG_of_eq_zero hd hm1 hφ₀ hG0]
  have hs := capCMNorm_pos d hm1 hφ₀; have hsin := Real.sin_pos_of_mem_Ioo hφ₀
  have hd_ge : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hd)
  have hfac : 0 < (m - 1) * ((d : ℝ) - 1) + 2 := by nlinarith
  have h2m : 0 < 2 - m := sub_pos.mpr hm2
  refine div_pos ?_ (one_sub_sq_capCMNorm_pos_of_bifurcationG_eq_zero hd hm1 hφ₀ hG0)
  rw [show -(m - 1) * ((d : ℝ) + 1) * (m - 2) * Real.sin φ₀ *
      capCMNorm d m φ₀ ^ 3 * ((m - 1) * ((d : ℝ) - 1) + 2) =
    (m - 1) * ((d : ℝ) + 1) * (2 - m) * Real.sin φ₀ *
      capCMNorm d m φ₀ ^ 3 * ((m - 1) * ((d : ℝ) - 1) + 2) by ring]; positivity

private theorem tendsto_sub_nhdsLT (c : ℝ) : Tendsto (fun y : ℝ ↦ y - c) (𝓝[<] c) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨sub_self c ▸ ((continuous_id.sub
    continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < c); change y - c < 0; linarith

private theorem tendsto_sub_nhdsGT (c : ℝ) : Tendsto (fun y : ℝ ↦ y - c) (𝓝[>] c) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨sub_self c ▸ ((continuous_id.sub
    continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y (hy : c < y); change 0 < y - c; linarith

private theorem tendsto_one_sub_cos_nhdsLT_pi :
    Tendsto (fun φ ↦ 1 - Real.cos φ) (𝓝[<] Real.pi) (𝓝[<] 2) := by
  have hc : Continuous (fun φ : ℝ ↦ 1 - Real.cos φ) := continuous_const.sub Real.continuous_cos
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := hc.continuousAt (x := Real.pi) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio Real.pi))
    rwa [Real.cos_pi, show (1 : ℝ) - (-1) = 2 by norm_num] at h
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ
    change 1 - Real.cos φ < 2; linarith [(one_sub_cos_pos hφ).2]

private theorem exists_tendsto_capCMNorm_slope_pi {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 1 < m) :
    ∃ K : ℝ, Tendsto
      (fun φ ↦ (capCMNorm d m φ - 1 / (1 + (d : ℝ) * (m - 1))) / (1 + Real.cos φ))
      (𝓝[<] Real.pi) (𝓝 K) := by
  have hd1 : 1 ≤ d := (by omega); let p : ℝ := 1 / (m - 1); let q_d : ℝ := ((d : ℝ) - 2) / 2
  have hp : 0 < p := one_div_pos.mpr (sub_pos.mpr hm)
  have hqd_nn : 0 ≤ q_d := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) two_pos.le
  let I₀ : ℝ → ℝ := fun u ↦ ∫ t in Ioo 0 1, capRescaledIntegrand d p (fun _ ↦ 1) u t
  let I₁ : ℝ → ℝ := fun u ↦ ∫ t in Ioo 0 1, capRescaledIntegrand d p id u t
  have hs_eq : ∀ φ ∈ Ioo 0 Real.pi,
      capCMNorm d m φ = I₁ (1 - Real.cos φ) / I₀ (1 - Real.cos φ) := fun φ hφ ↦ by
    have hu_pos : 0 < (1 - Real.cos φ) ^ (p + (d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (one_sub_cos_pos hφ).1 _
    have hD : capDenom d m φ = (1 - Real.cos φ) ^ (p + (d : ℝ) / 2) * I₀ (1 - Real.cos φ) := by
      rw [capDenom_def, intervalIntegral.integral_of_le hφ.1.le, integral_Ioc_eq_integral_Ioo]
      simpa only [mul_one] using integral_cap_eq_rescaled hd1 p (fun _ ↦ 1) hφ
    have hN : capNumer d m φ = (1 - Real.cos φ) ^ (p + (d : ℝ) / 2) * I₁ (1 - Real.cos φ) := by
      rw [capNumer_def, intervalIntegral.integral_of_le hφ.1.le, integral_Ioc_eq_integral_Ioo]
      simpa only [id_eq] using integral_cap_eq_rescaled hd1 p id hφ
    rw [capCMNorm_def, hN, hD, mul_div_mul_left _ _ hu_pos.ne']
  have hI_cont : ∀ {g : ℝ → ℝ}, Continuous g → ∀ u : ℝ,
      Continuous (capRescaledIntegrand d p g u) := fun {g} hg u ↦
    ((((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp.le).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hqd_nn)).mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr hqd_nn)).mul
      (hg.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hI_int : ∀ {g : ℝ → ℝ}, Continuous g → ∀ u : ℝ,
      IntegrableOn (capRescaledIntegrand d p g u) (Ioo 0 1) volume := fun {g} hg u ↦
    ((hI_cont hg u).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hI₀_pos : 0 < I₀ 2 := setIntegral_Ioo_pos_of_pos_at (x₀ := 1 / 2)
    (hI_int continuous_const 2) (fun t ht ↦ by
      dsimp only [capRescaledIntegrand]; rw [mul_one]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)
        (Real.rpow_nonneg ht.1.le _)) (Real.rpow_nonneg (by linarith [ht.2]) _))
    ⟨by norm_num, by norm_num⟩ (hI_cont continuous_const 2).continuousAt
    (by dsimp only [capRescaledIntegrand]; rw [mul_one]
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos (by norm_num) _))
  let dq (u t : ℝ) := (1 - t) ^ p * t ^ q_d * (((2 - u * t) ^ q_d - (2 - 2 * t) ^ q_d) / (2 - u))
  let dq2 (t : ℝ) := (1 - t) ^ p * t ^ q_d * (t * q_d * (2 - 2 * t) ^ (q_d - 1))
  let C₀ : ℝ := q_d * max ((2 : ℝ) ^ (q_d - 1)) 1
  let B (t : ℝ) := C₀ * ((1 - t) ^ (p + q_d - 1) + (1 - t) ^ p)
  have hr_int : ∀ {r : ℝ}, -1 < r → IntegrableOn (fun t : ℝ ↦ (1 - t) ^ r) (Ioo 0 1) volume :=
    fun {r} hr ↦ (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := r + 1)
      |>.mpr ⟨one_pos, by linarith⟩).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  have hB_int : IntegrableOn B (Ioo 0 1) volume :=
    ((hr_int (by linarith)).add (hr_int (by linarith))).const_mul C₀
  have hbnd : ∀ u ∈ Ioo (1 : ℝ) 2, ∀ t ∈ Ioo (0 : ℝ) 1, |dq u t| ≤ B t := by
    intro u hu t ht; have ha_lt : 2 - 2 * t < 2 - u * t := by nlinarith [hu.2, ht.1]
    have ha_pos : 0 < 2 - 2 * t := by linarith [ht.2]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (f := fun x : ℝ ↦ x ^ q_d)
      (f' := fun x ↦ q_d * x ^ (q_d - 1)) ha_lt
      (fun x hx ↦ (Real.continuousAt_rpow_const x q_d
        (Or.inl (ha_pos.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_id x).rpow_const (Or.inl (ha_pos.trans hx.1).ne')
        |>.congr_deriv (by simp only [id_eq]; ring))
    have hquot_eq : ((2 - u * t) ^ q_d - (2 - 2 * t) ^ q_d) / (2 - u) =
        t * (q_d * ξ ^ (q_d - 1)) := by
      rw [show (2 - u * t) - (2 - 2 * t) = (2 - u) * t by ring] at hslope
      calc ((2 - u * t) ^ q_d - (2 - 2 * t) ^ q_d) / (2 - u)
          = (((2 - u * t) ^ q_d - (2 - 2 * t) ^ q_d) / ((2 - u) * t)) * t := by
            field_simp [(sub_pos.mpr hu.2).ne', ht.1.ne']
        _ = t * (q_d * ξ ^ (q_d - 1)) := by rw [← hslope]; ring
    have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
    have hξ_bound : ξ ^ (q_d - 1) ≤ max ((2 : ℝ) ^ (q_d - 1)) 1 * ((1 - t) ^ (q_d - 1) + 1) := by
      rcases le_or_gt 0 (q_d - 1) with hq1 | hq1
      · calc ξ ^ (q_d - 1) ≤ (2 : ℝ) ^ (q_d - 1) :=
              Real.rpow_le_rpow hξ_pos.le (by nlinarith [hξ.2, hu.1, ht.1]) hq1
          _ ≤ max ((2 : ℝ) ^ (q_d - 1)) 1 * ((1 - t) ^ (q_d - 1) + 1) := by
              simpa using mul_le_mul (le_max_left _ _)
                (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith [ht.2]) _))
                zero_le_one (le_trans zero_le_one (le_max_right _ _))
      · calc ξ ^ (q_d - 1) ≤ (2 - 2 * t) ^ (q_d - 1) :=
              Real.rpow_le_rpow_of_nonpos ha_pos hξ.1.le hq1.le
          _ = (2 : ℝ) ^ (q_d - 1) * (1 - t) ^ (q_d - 1) := by
              rw [show 2 - 2 * t = 2 * (1 - t) by ring,
                Real.mul_rpow two_pos.le (by linarith [ht.2])]
          _ ≤ max ((2 : ℝ) ^ (q_d - 1)) 1 * ((1 - t) ^ (q_d - 1) + 1) :=
              mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
                (Real.rpow_nonneg (by linarith [ht.2]) _)
                (le_trans zero_le_one (le_max_right _ _))
    have ht_le1 : t ^ q_d * t ≤ 1 := by
      simpa using mul_le_mul (Real.rpow_le_one ht.1.le ht.2.le hqd_nn) ht.2.le ht.1.le zero_le_one
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2; dsimp only [dq, B, C₀]
    rw [hquot_eq, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      abs_of_nonneg (mul_nonneg ht.1.le (mul_nonneg hqd_nn (Real.rpow_nonneg hξ_pos.le _)))]
    calc (1 - t) ^ p * t ^ q_d * (t * (q_d * ξ ^ (q_d - 1)))
        = (t ^ q_d * t) * ((1 - t) ^ p * (q_d * ξ ^ (q_d - 1))) := by ring
      _ ≤ 1 * ((1 - t) ^ p * (q_d * (max ((2 : ℝ) ^ (q_d - 1)) 1 *
            ((1 - t) ^ (q_d - 1) + 1)))) :=
          mul_le_mul ht_le1 (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hξ_bound hqd_nn) (Real.rpow_nonneg h1t_pos.le _))
            (by positivity) zero_le_one
      _ = q_d * max ((2 : ℝ) ^ (q_d - 1)) 1 * ((1 - t) ^ (p + q_d - 1) + (1 - t) ^ p) := by
          rw [show p + q_d - 1 = p + (q_d - 1) by ring, Real.rpow_add h1t_pos]; ring
  have hdq_cont : ∀ u : ℝ, Continuous (dq u) := fun u ↦
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp.le).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hqd_nn)).mul
      ((((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr hqd_nn).sub
        ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
          fun _ ↦ Or.inr hqd_nn)).div_const _)
  have hdq_pt : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun u ↦ dq u t) (𝓝[<] 2) (𝓝 (dq2 t)) := by
    intro t ht
    have hd_at : HasDerivAt (fun u : ℝ ↦ (2 - u * t) ^ q_d)
        (-t * q_d * (2 - 2 * t) ^ (q_d - 1)) 2 :=
      (((hasDerivAt_const (2 : ℝ) (2 : ℝ)).sub
        ((hasDerivAt_id (2 : ℝ)).mul_const t)).rpow_const
          (Or.inl (by linarith [ht.2] : 0 < 2 - 2 * t).ne')).congr_deriv
        (by simp only [id_eq, Pi.sub_apply]; ring)
    have hq_lim := (hd_at.tendsto_slope_zero_left.comp (tendsto_sub_nhdsLT 2)).neg
    refine tendsto_const_nhds.mul ?_
    rw [show t * q_d * (2 - 2 * t) ^ (q_d - 1) = -(-t * q_d * (2 - 2 * t) ^ (q_d - 1)) by ring]
    refine hq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 2)
    dsimp only [Function.comp_def, smul_eq_mul]; rw [show 2 + (u - 2) = u by ring]
    field_simp [sub_ne_zero.mpr hu.ne, (sub_pos.mpr hu).ne']; ring
  let rem : ℝ → ℝ := fun t ↦ capRescaledIntegrand d p (fun _ ↦ 1) 2 t * t
  have hrem_cont : Continuous rem := (hI_cont continuous_const 2).mul continuous_id
  have hrem_int : IntegrableOn rem (Ioo 0 1) volume :=
    (hrem_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hLc : ∀ c ∈ Icc (0 : ℝ) 1, ∃ Lc : ℝ, Tendsto (fun u ↦
      ((∫ t in Ioo 0 1, capRescaledIntegrand d p (fun x ↦ 1 - c + c * x) u t) -
        ∫ t in Ioo 0 1, capRescaledIntegrand d p (fun x ↦ 1 - c + c * x) 2 t) / (2 - u))
      (𝓝[<] 2) (𝓝 Lc) := fun c hc ↦ by
    have hg_c : Continuous fun x : ℝ ↦ 1 - c + c * x :=
      continuous_const.add (continuous_const.mul continuous_id)
    refine ⟨∫ t in Ioo 0 1, (dq2 t * (1 - 2 * c * t) + c * rem t),
      (tendsto_integral_filter_of_dominated_convergence
        (F := fun u t ↦ dq u t * (1 - c * u * t) + c * rem t) (bound := fun t ↦ B t + |rem t|)
        (Filter.Eventually.of_forall fun u ↦
          (((hdq_cont u).mul (continuous_const.sub (continuous_const.mul continuous_id))).add
            (hrem_cont.const_mul c)).continuousOn.aestronglyMeasurable measurableSet_Ioo)
        (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with u hu
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hcut0 : 0 ≤ c * u * t :=
              mul_nonneg (mul_nonneg hc.1 (zero_lt_one.trans hu.1).le) ht.1.le
            have hcut2 : c * u * t ≤ 2 := (mul_le_of_le_one_right
              (mul_nonneg hc.1 (zero_lt_one.trans hu.1).le) ht.2.le).trans
              ((mul_le_of_le_one_left (zero_lt_one.trans hu.1).le hc.2).trans hu.2.le)
            have h1cut : |1 - c * u * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hc1 : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
            calc ‖dq u t * (1 - c * u * t) + c * rem t‖
                ≤ |dq u t| * |1 - c * u * t| + |c| * |rem t| := by
                  rw [Real.norm_eq_abs, ← abs_mul, ← abs_mul c]; exact abs_add_le _ _
              _ ≤ B t * 1 + 1 * |rem t| := add_le_add (mul_le_mul (hbnd u hu t ht) h1cut
                  (abs_nonneg _) ((abs_nonneg _).trans (hbnd u hu t ht)))
                  (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
              _ = B t + |rem t| := by ring)
        (hB_int.add hrem_int.norm)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
          have hc_u : Continuous fun u : ℝ ↦ 1 - c * u * t :=
            continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
          have hlim_u : Tendsto (fun u ↦ 1 - c * u * t) (𝓝[<] 2) (𝓝 (1 - c * 2 * t)) :=
            hc_u.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [show 1 - c * 2 * t = 1 - 2 * c * t by ring] at hlim_u
          exact ((hdq_pt t ht).mul hlim_u).add tendsto_const_nhds)).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with u hu
    rw [← integral_sub (hI_int hg_c u) (hI_int hg_c 2), ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [dq, rem, capRescaledIntegrand, q_d]; field_simp [(sub_pos.mpr hu.2).ne']; ring
  obtain ⟨L₀, hL₀⟩ := hLc 0 ⟨le_rfl, zero_le_one⟩; obtain ⟨L₁, hL₁⟩ := hLc 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, zero_mul, add_zero] at hL₀; simp only [sub_self, one_mul, zero_add] at hL₁
  change Tendsto (fun u ↦ (I₀ u - I₀ 2) / (2 - u)) (𝓝[<] 2) (𝓝 L₀) at hL₀
  change Tendsto (fun u ↦ (I₁ u - I₁ 2) / (2 - u)) (𝓝[<] 2) (𝓝 L₁) at hL₁
  have h2u_0 : Tendsto (fun u : ℝ ↦ 2 - u) (𝓝[<] 2) (𝓝 0) := sub_self (2 : ℝ) ▸
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dq {f : ℝ → ℝ} {L : ℝ} (h : Tendsto (fun u ↦ (f u - f 2) / (2 - u)) (𝓝[<] 2) (𝓝 L)) :
      Tendsto f (𝓝[<] 2) (𝓝 (f 2)) := by
    have h0 := (h.mul h2u_0).add_const (f 2); rw [mul_zero, zero_add] at h0
    refine h0.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u (hu : u < 2)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hu).ne', sub_add_cancel]
  have hI₀_lim := hlim_dq hL₀; have hI₁_lim := hlim_dq hL₁
  have hu_tendsto := tendsto_one_sub_cos_nhdsLT_pi
  have hs_pi_ratio : I₁ 2 / I₀ 2 = 1 / (1 + (d : ℝ) * (m - 1)) :=
    tendsto_nhds_unique ((hI₁_lim.comp hu_tendsto).div (hI₀_lim.comp hu_tendsto) hI₀_pos.ne')
      ((tendsto_capCMNorm_nhdsLT_pi hd1 hm).congr'
        (by filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ using hs_eq φ hφ))
  let K : ℝ := (L₁ * I₀ 2 - I₁ 2 * L₀) / I₀ 2 ^ 2
  have hquot_u : Tendsto (fun u ↦ (I₁ u / I₀ u - I₁ 2 / I₀ 2) / (2 - u)) (𝓝[<] 2) (𝓝 K) := by
    have h := ((hL₁.mul_const (I₀ 2)).sub (hL₀.const_mul (I₁ 2))).div
      (hI₀_lim.mul_const (I₀ 2)) (mul_ne_zero hI₀_pos.ne' hI₀_pos.ne')
    rw [← sq] at h; refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2),
      hI₀_lim.eventually (eventually_ne_nhds hI₀_pos.ne')] with u hu hI₀u
    dsimp only [Pi.div_apply]; field_simp [(sub_pos.mpr hu.2).ne', hI₀u, hI₀_pos.ne']; ring
  refine ⟨K, (hquot_u.comp hu_tendsto).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ; dsimp only [Function.comp_def]
  rw [hs_eq φ hφ, hs_pi_ratio, show 2 - (1 - Real.cos φ) = 1 + Real.cos φ by ring]

private theorem tendsto_capCMNorm_slope_and_deriv_pi {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (fun φ ↦ (capCMNorm d m φ - 1 / (1 + (d : ℝ) * (m - 1))) / (1 + Real.cos φ))
        (𝓝[<] Real.pi)
        (𝓝 ((d : ℝ) * (m - 1) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)))) ∧
      Tendsto (fun φ ↦ deriv (capCMNorm d m) φ / Real.sin φ) (𝓝[<] Real.pi)
        (𝓝 (-(d : ℝ) * (m - 1) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)))) := by
  have hd1 : 1 ≤ d := (by omega); have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let α : ℝ := (d : ℝ) * (m - 1); let s_π : ℝ := 1 / (1 + α)
  have h1α : 0 < 1 + α := by dsimp only [α]; positivity
  obtain ⟨K, hK⟩ := exists_tendsto_capCMNorm_slope_pi hd hm
  let L : ℝ := (α * s_π - (α + 2) * K) / (2 * (m - 1))
  have hΔ : Tendsto (fun φ ↦ capCMNorm d m φ - s_π) (𝓝[<] Real.pi) (𝓝 0) := by
    simpa [s_π, α] using (tendsto_capCMNorm_nhdsLT_pi hd1 hm).sub_const s_π
  have h1_sub_cos : Tendsto (fun φ ↦ (m - 1) * (1 - Real.cos φ)) (𝓝[<] Real.pi)
      (𝓝 (2 * (m - 1))) := by
    simpa [mul_comm] using
      (tendsto_one_sub_cos_nhdsLT_pi.mono_right nhdsWithin_le_nhds).const_mul (m - 1)
  have hL_tendsto : Tendsto (fun φ ↦ deriv (capCMNorm d m) φ / Real.sin φ)
      (𝓝[<] Real.pi) (𝓝 L) := by
    have hnum := (((tendsto_const_nhds (x := α * s_π)).sub (hK.const_mul (α + 2))).add
      (hΔ.const_mul α)).sub ((hK.const_mul (1 + α)).mul hΔ)
    rw [mul_zero, add_zero, mul_zero, sub_zero] at hnum
    refine (hnum.div h1_sub_cos (mul_pos two_pos hm1).ne').congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ
    obtain ⟨h1mc, h1c⟩ := one_sub_cos_pos hφ
    have hsin2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
      linear_combination Real.sin_sq_add_cos_sq φ
    dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    rw [lemma_capCMNorm_deriv hd1 hm hφ, div_div, mul_assoc (m - 1), ← sq, hsin2]
    dsimp only [α, s_π]; field_simp [hm1.ne', h1α.ne', h1c.ne', h1mc.ne']; ring
  have hK_negL : Tendsto (fun φ ↦ (capCMNorm d m φ - s_π) / (1 + Real.cos φ))
      (𝓝[<] Real.pi) (𝓝 (-L)) := by
    have hL' := hL_tendsto; rw [Metric.tendsto_nhdsWithin_nhds] at hL' ⊢
    intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := hL' ε hε
    refine ⟨min δ Real.pi, lt_min hδ_pos Real.pi_pos, fun φ (hφ_lt : φ < Real.pi) hφ_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hφ_lt), neg_sub] at hφ_dist
    have hφ_Ioo : φ ∈ Ioo 0 Real.pi := ⟨by linarith [min_le_right δ Real.pi], hφ_lt⟩
    have hf_diff : DifferentiableOn ℝ (capCMNorm d m) (Ioo φ Real.pi) := fun x hx ↦
      (lemma_capCMNorm_hasDerivAt hd1 hm
        ⟨hφ_Ioo.1.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    let g_cos : ℝ → ℝ := fun x ↦ 1 + Real.cos x
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_deriv_eq_ratio_slope g_cos hφ_lt
      (continuous_const.add Real.continuous_cos).continuousOn
      ((differentiable_const (1 : ℝ)).add Real.differentiable_cos).differentiableOn
      (capCMNorm d m)
      ((continuousOn_capCMNorm_Ioc d hm).mono fun _ hx ↦ ⟨hφ_Ioo.1.trans_le hx.1, hx.2⟩) hf_diff
    have hg_deriv : deriv g_cos ξ = -Real.sin ξ :=
      (((hasDerivAt_const ξ (1 : ℝ)).fun_add (Real.hasDerivAt_cos ξ)).congr_deriv (by ring)).deriv
    have hsin_ξ := Real.sin_pos_of_mem_Ioo ⟨hφ_Ioo.1.trans hξ.1, hξ.2⟩
    have hslope_eq : (capCMNorm d m φ - s_π) / (1 + Real.cos φ) =
        -(deriv (capCMNorm d m) ξ / Real.sin ξ) := by
      dsimp only [g_cos] at hratio
      rw [Real.cos_pi, add_neg_cancel, zero_sub, capCMNorm_pi hd1 hm, hg_deriv] at hratio
      dsimp only [s_π, α]; field_simp [(one_sub_cos_pos hφ_Ioo).2.ne', hsin_ξ.ne'] at hratio ⊢
      linarith
    rw [hslope_eq, dist_neg_neg]; refine hδ hξ.2 ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), neg_sub]
    linarith [hξ.1, min_le_left δ Real.pi]
  have hKL : K = -L := tendsto_nhds_unique hK hK_negL
  have hden2_pos : 0 < ((d : ℝ) - 2) * (m - 1) + 2 := by
    have : (0 : ℝ) ≤ (d : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hd); nlinarith
  have hL_eq : L = -(d : ℝ) * (m - 1) /
      ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)) := by
    have hlin : 2 * (m - 1) * L = α * s_π - (α + 2) * (-L) := by
      rw [← hKL]; dsimp only [L]; field_simp [hm1.ne']
    have hsolve : (((d : ℝ) - 2) * (m - 1) + 2) * L = -α * s_π := by
      dsimp only [α] at hlin ⊢; linarith
    dsimp only [s_π, α] at hsolve; field_simp [h1α.ne', hden2_pos.ne'] at hsolve ⊢; linarith
  have hK_eq :
      K = (d : ℝ) * (m - 1) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)) := by
    rw [hKL, hL_eq]; ring
  exact ⟨hK_eq ▸ hK, hL_eq ▸ hL_tendsto⟩

/-- Left-hand limit of `deriv (capCMNorm d m) φ / sin φ` as `φ → π⁻` (`2 ≤ d`, `1 < m`). -/
theorem tendsto_deriv_capCMNorm_div_sin_nhdsLT_pi {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (fun φ ↦ deriv (capCMNorm d m) φ / Real.sin φ) (𝓝[<] Real.pi)
      (𝓝 (-(d : ℝ) * (m - 1) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)))) :=
  (tendsto_capCMNorm_slope_and_deriv_pi hd hm).2

/-- Exact limit of `bifurcationG d m φ / sin^2 φ` as `φ → π⁻`, strictly negative (`2 < m`). -/
theorem lemma_bifurcationG_div_sin_sq_tendsto_pi {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    Tendsto (fun φ ↦ bifurcationG d m φ / Real.sin φ ^ 2) (𝓝[<] Real.pi)
      (𝓝 (-(m - 1) * (m - 2) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)))) ∧
      -(m - 1) * (m - 2) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)) < 0 := by
  have hd1 : 1 ≤ d := (by omega); have hm1_gt : 1 < m := by linarith
  have hm1 : 0 < m - 1 := sub_pos.mpr hm1_gt; have hm2 : 0 < m - 2 := sub_pos.mpr hm
  have hd2 : (0 : ℝ) ≤ (d : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hden1 : 0 < 1 + (d : ℝ) * (m - 1) := by positivity
  have hden2 : 0 < ((d : ℝ) - 2) * (m - 1) + 2 := by nlinarith
  refine ⟨?_, div_neg_of_neg_of_pos (by nlinarith) (mul_pos hden1 hden2)⟩
  let s_π : ℝ := 1 / (1 + (d : ℝ) * (m - 1))
  let K : ℝ := (d : ℝ) * (m - 1) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2))
  have hK : Tendsto (fun φ ↦ (capCMNorm d m φ - s_π) / (1 + Real.cos φ)) (𝓝[<] Real.pi) (𝓝 K) :=
    (tendsto_capCMNorm_slope_and_deriv_pi hd hm1_gt).1
  have hΔ : Tendsto (fun φ ↦ capCMNorm d m φ - s_π) (𝓝[<] Real.pi) (𝓝 0) := by
    simpa [s_π] using (tendsto_capCMNorm_nhdsLT_pi hd1 hm1_gt).sub_const s_π
  have hnum := (((tendsto_const_nhds (x := (m - 1) * ((d : ℝ) + 1) * s_π)).add
    (hK.const_mul (-(m - 1) * ((d : ℝ) + 1) + 2 * (m - 2)))).add
    (hΔ.const_mul ((m - 1) * ((d : ℝ) + 1)))).add
    ((hK.const_mul ((m - 2) * (1 + (d : ℝ) * (m - 1)))).mul hΔ)
  rw [mul_zero, add_zero, mul_zero, add_zero] at hnum
  have hlim := hnum.div (tendsto_one_sub_cos_nhdsLT_pi.mono_right nhdsWithin_le_nhds) two_ne_zero
  rw [show ((m - 1) * ((d : ℝ) + 1) * s_π +
      (-(m - 1) * ((d : ℝ) + 1) + 2 * (m - 2)) * K) / 2 =
      -(m - 1) * (m - 2) / ((1 + (d : ℝ) * (m - 1)) * (((d : ℝ) - 2) * (m - 1) + 2)) by
    dsimp only [s_π, K]; field_simp [hden1.ne', hden2.ne']; ring] at hlim; refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ; obtain ⟨h1mc, h1c⟩ := one_sub_cos_pos hφ
  have hsin2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
    linear_combination Real.sin_sq_add_cos_sq φ
  dsimp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, s_π]
  rw [bifurcationG_eq_one_add, hsin2]; field_simp [hden1.ne', h1c.ne', h1mc.ne']; ring

/-! ### 4. Critical Colatitude `φ̄`, Critical Value `κ₃`, and Monotonicity of `F(φ)` -/

/-- Right-hand endpoint limit `lim_{φ → 0⁺} bifurcationG d m φ = (m - 1) (2 + d (m - 1))`. -/
theorem tendsto_bifurcationG_nhdsGT_zero (d : ℕ) {m : ℝ} (hm : 1 < m) :
    Tendsto (bifurcationG d m) (𝓝[>] 0) (𝓝 ((m - 1) * (2 + (d : ℝ) * (m - 1)))) := by
  have hs := tendsto_capCMNorm_nhdsGT_zero d hm
  have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) :=
    Real.cos_zero ▸ Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((hc.const_mul ((m - 1) * ((d : ℝ) + 1))).mul hs)).add
    ((hs.pow 2).const_mul ((m - 2) * (1 + (d : ℝ) * (m - 1))))
  rw [show 1 + (m - 1) * ((d : ℝ) + 1) * 1 * 1 +
      (m - 2) * (1 + (d : ℝ) * (m - 1)) * 1 ^ 2 = (m - 1) * (2 + (d : ℝ) * (m - 1)) by ring] at h
  exact h.congr fun φ ↦ (bifurcationG_eq_one_add d m φ).symm

private theorem exists_lt_bifurcationG_pos (d : ℕ) {m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    ∃ a ∈ Ioo 0 r, 0 < bifurcationG d m a := by
  obtain ⟨δ, hδ, ha_all⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_bifurcationG_nhdsGT_zero d hm
    ).eventually (eventually_gt_nhds (by have : 0 < m - 1 := sub_pos.mpr hm; positivity)))
  let a : ℝ := min (δ / 2) (r / 2); have ha_pos : 0 < a := lt_min (by positivity) (by linarith)
  refine ⟨a, ⟨ha_pos, (min_le_right _ _).trans_lt (by linarith)⟩, ha_all ⟨?_, ha_pos⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
  exact (min_le_left _ _).trans_lt (by linarith)

private theorem exists_gt_bifurcationG_neg {d : ℕ} (hd : 2 ≤ d) {m r : ℝ} (hm : 2 < m)
    (hr : r < Real.pi) : ∃ b ∈ Ioo r Real.pi, bifurcationG d m b < 0 := by
  obtain ⟨hpi_lim, hpi_neg⟩ := lemma_bifurcationG_div_sin_sq_tendsto_pi hd hm
  have hneg_ev : ∀ᶠ x in 𝓝[<] Real.pi, bifurcationG d m x < 0 := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos,
      hpi_lim.eventually (eventually_lt_nhds hpi_neg)] with x hx hlt
    have hsin2 : 0 < Real.sin x ^ 2 := sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hx)
    have hmul := mul_neg_of_neg_of_pos hlt hsin2; rwa [div_mul_cancel₀ _ hsin2.ne'] at hmul
  obtain ⟨δ, hδ, hb_all⟩ := Metric.mem_nhdsWithin_iff.mp hneg_ev
  let b : ℝ := max (Real.pi - δ / 2) ((r + Real.pi) / 2)
  have hb_lt : b < Real.pi := max_lt (by linarith) (by linarith)
  refine ⟨b, ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hb_lt⟩, hb_all ⟨?_, hb_lt⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hb_lt), neg_sub]
  linarith [le_max_left (Real.pi - δ / 2) ((r + Real.pi) / 2)]

private theorem first_zero_crossing_from_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 ≤ f b) :
    ∃ c ∈ Ioc a b, f c = 0 ∧ (∀ y ∈ Ico a c, f y < 0) := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' {0}
  have hS_cl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨z₀, hz₀, hfz₀⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb⟩
  have hS_bdd : BddBelow S := bddBelow_Icc.mono inter_subset_left
  let c : ℝ := sInf S; have hc_mem : c ∈ S := hS_cl.csInf_mem ⟨z₀, hz₀, hfz₀⟩ hS_bdd
  refine ⟨c, ⟨lt_of_le_of_ne hc_mem.1.1 fun heq ↦ ha.ne (heq ▸ hc_mem.2), hc_mem.1.2⟩,
    hc_mem.2, fun y hy ↦ ?_⟩; by_contra hge; push Not at hge
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hy.1
    (hcont.mono (Icc_subset_Icc_right (hy.2.le.trans hc_mem.1.2))) ⟨ha.le, hge⟩
  exact absurd (csInf_le hS_bdd ⟨⟨hz.1, hz.2.trans (hy.2.le.trans hc_mem.1.2)⟩, hfz⟩)
    (not_le.mpr (hz.2.trans_lt hy.2))

private theorem deriv_nonneg_of_neg_left {f : ℝ → ℝ} {a c f' : ℝ} (hac : a < c)
    (hd : HasDerivAt f f' c) (hfc : f c = 0) (hneg : ∀ y ∈ Ico a c, f y < 0) : 0 ≤ f' := by
  refine ge_of_tendsto (hd.tendsto_slope_zero_left.comp (tendsto_sub_nhdsLT c)) ?_
  filter_upwards [Ioo_mem_nhdsLT hac] with y hy; dsimp only [Function.comp_def, smul_eq_mul]
  rw [show c + (y - c) = y by ring, hfc, sub_zero, inv_mul_eq_div]
  exact (div_pos_of_neg_of_neg (hneg y ⟨hy.1.le, hy.2⟩) (sub_neg.mpr hy.2)).le

/-- Existence and uniqueness of an interior root of `bifurcationG d m` for `2 ≤ d` and `2 < m`. -/
theorem existsUnique_bifurcationG_eq_zero {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    ∃! φBar, φBar ∈ Ioo 0 Real.pi ∧ bifurcationG d m φBar = 0 := by
  have hd1 : 1 ≤ d := (by omega); have hm1 : 1 < m := by linarith
  obtain ⟨a, ha_Ioo, ha_val⟩ := exists_lt_bifurcationG_pos d hm1 (half_pos Real.pi_pos)
  obtain ⟨b, hb_Ioo, hb_val⟩ := exists_gt_bifurcationG_neg hd hm (half_lt_self Real.pi_pos)
  obtain ⟨φ₀, hφ₀_Icc, hGφ₀⟩ := intermediate_value_Icc' (ha_Ioo.2.trans hb_Ioo.1).le
    ((continuousOn_bifurcationG_Ioo hd1 hm1).mono
      fun x hx ↦ ⟨ha_Ioo.1.trans_le hx.1, hx.2.trans_lt hb_Ioo.2⟩) ⟨hb_val.le, ha_val.le⟩
  have hφ₀_Ioo : φ₀ ∈ Ioo 0 Real.pi := ⟨ha_Ioo.1.trans_le hφ₀_Icc.1, hφ₀_Icc.2.trans_lt hb_Ioo.2⟩
  have hlt_imp : ∀ {x₁ x₂}, x₁ ∈ Ioo 0 Real.pi → x₂ ∈ Ioo 0 Real.pi → x₁ < x₂ →
      bifurcationG d m x₁ = 0 → bifurcationG d m x₂ = 0 → False := by
    intro x₁ x₂ hx₁ hx₂ hlt hz₁ hz₂
    have hd₁ := hasDerivAt_bifurcationG hd1 hm1 hx₁
    have hneg₁ := lemma_bifurcationG_deriv_neg_of_eq_zero hd1 hm hx₁ hz₁; rw [hd₁.deriv] at hneg₁
    obtain ⟨δ, hδ, hδ_neg⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hd₁.tendsto_slope_zero_right.comp (tendsto_sub_nhdsGT x₁)).eventually
        (eventually_lt_nhds hneg₁))
    let x_mid : ℝ := min (x₁ + δ / 2) ((x₁ + x₂) / 2)
    have hx_gt : x₁ < x_mid := lt_min (by linarith) (by linarith)
    have hx_lt : x_mid < x₂ := (min_le_right _ _).trans_lt (by linarith)
    have hslope_neg : ((x_mid - x₁)⁻¹ *
        (bifurcationG d m (x₁ + (x_mid - x₁)) - bifurcationG d m x₁)) < 0 :=
      hδ_neg ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]
        exact (sub_le_iff_le_add'.mpr (min_le_left _ _)).trans_lt (by linarith), hx_gt⟩
    rw [show x₁ + (x_mid - x₁) = x_mid by ring, hz₁, sub_zero] at hslope_neg
    have hGx_mid : bifurcationG d m x_mid < 0 := by
      have hmul := mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hx_gt)
      rwa [mul_comm, mul_inv_cancel_left₀ (sub_pos.mpr hx_gt).ne'] at hmul
    obtain ⟨c, hc_Ioc, hGc, hc_neg⟩ := first_zero_crossing_from_neg hx_lt
      ((continuousOn_bifurcationG_Ioo hd1 hm1).mono
        fun x hx ↦ ⟨(hx₁.1.trans hx_gt).trans_le hx.1, hx.2.trans_lt hx₂.2⟩) hGx_mid hz₂.ge
    have hc_Ioo : c ∈ Ioo 0 Real.pi :=
      ⟨(hx₁.1.trans hx_gt).trans hc_Ioc.1, hc_Ioc.2.trans_lt hx₂.2⟩
    have hge := deriv_nonneg_of_neg_left hc_Ioc.1 (hasDerivAt_bifurcationG hd1 hm1 hc_Ioo) hGc
      hc_neg
    rw [← (hasDerivAt_bifurcationG hd1 hm1 hc_Ioo).deriv] at hge
    linarith [lemma_bifurcationG_deriv_neg_of_eq_zero hd1 hm hc_Ioo hGc]
  refine ⟨φ₀, ⟨hφ₀_Ioo, hGφ₀⟩, fun y ⟨hy, hGy⟩ ↦ ?_⟩
  exact (lt_trichotomy y φ₀).elim (fun h ↦ (hlt_imp hy hφ₀_Ioo h hGy hGφ₀).elim) fun h ↦
    h.elim id fun h ↦ (hlt_imp hφ₀_Ioo hy h hGφ₀ hGy).elim

/-- Critical colatitude `φ̄ ∈ (0, π)` where `bifurcationG d m` vanishes. -/
def criticalAngle (d : ℕ) (m : ℝ) : ℝ := sInf {φ ∈ Ioo 0 Real.pi | bifurcationG d m φ = 0}

/-- Definitional unfolding of `criticalAngle`. -/
theorem criticalAngle_def (d : ℕ) (m : ℝ) :
    criticalAngle d m = sInf {φ ∈ Ioo 0 Real.pi | bifurcationG d m φ = 0} := rfl

/-- Third critical interaction strength `κ₃ = (bifurcationF d m (criticalAngle d m))⁻¹`. -/
def kappa3 (d : ℕ) (m : ℝ) : ℝ := (bifurcationF d m (criticalAngle d m))⁻¹

/-- Definitional unfolding of `kappa3`. -/
theorem kappa3_def (d : ℕ) (m : ℝ) : kappa3 d m = (bifurcationF d m (criticalAngle d m))⁻¹ := rfl

private theorem criticalAngle_spec {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    criticalAngle d m ∈ Ioo 0 Real.pi ∧ bifurcationG d m (criticalAngle d m) = 0 ∧
      ∀ φ ∈ Ioo 0 Real.pi, bifurcationG d m φ = 0 → φ = criticalAngle d m := by
  obtain ⟨φ₀, ⟨hφ₀, hG₀⟩, hunique⟩ := existsUnique_bifurcationG_eq_zero hd hm
  have hset : {φ ∈ Ioo 0 Real.pi | bifurcationG d m φ = 0} = {φ₀} :=
    Set.ext fun φ ↦ ⟨fun h ↦ hunique φ h, fun h ↦ h ▸ ⟨hφ₀, hG₀⟩⟩
  have heq : criticalAngle d m = φ₀ := by rw [criticalAngle_def, hset, csInf_singleton]
  exact ⟨heq ▸ hφ₀, heq ▸ hG₀, fun φ hφ hG ↦ heq.symm ▸ hunique φ ⟨hφ, hG⟩⟩

/-- For `2 ≤ d` and `2 < m`, `criticalAngle d m ∈ (0, π)`. -/
theorem criticalAngle_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    criticalAngle d m ∈ Ioo 0 Real.pi := (criticalAngle_spec hd hm).1

/-- At `criticalAngle d m`, `bifurcationG d m` vanishes (`2 ≤ d`, `2 < m`). -/
theorem bifurcationG_criticalAngle {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    bifurcationG d m (criticalAngle d m) = 0 := (criticalAngle_spec hd hm).2.1

/-- At `criticalAngle d m`, `deriv (bifurcationF d m)` vanishes (`2 ≤ d`, `2 < m`). -/
theorem deriv_bifurcationF_criticalAngle {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    deriv (bifurcationF d m) (criticalAngle d m) = 0 :=
  (deriv_bifurcationF_eq_zero_iff (by omega) (by linarith) (criticalAngle_mem_Ioo hd hm)).mpr
    (bifurcationG_criticalAngle hd hm)

/-- Strict positivity `0 < bifurcationG d m φ` on `(0, criticalAngle d m)` (`2 ≤ d`, `2 < m`). -/
theorem bifurcationG_pos_of_lt_criticalAngle {d : ℕ} (hd : 2 ≤ d) {m φ : ℝ} (hm : 2 < m)
    (hφ : φ ∈ Ioo 0 (criticalAngle d m)) : 0 < bifurcationG d m φ := by
  have hd1 : 1 ≤ d := (by omega); have hm1 : 1 < m := by linarith
  have hcrit := criticalAngle_mem_Ioo hd hm; by_contra hle; push Not at hle
  obtain ⟨a, ha_Ioo, ha_val⟩ := exists_lt_bifurcationG_pos d hm1 hφ.1
  obtain ⟨z, hz_Icc, hGz⟩ := intermediate_value_Icc' ha_Ioo.2.le
    ((continuousOn_bifurcationG_Ioo hd1 hm1).mono
      fun x hx ↦ ⟨ha_Ioo.1.trans_le hx.1, hx.2.trans_lt (hφ.2.trans hcrit.2)⟩) ⟨hle, ha_val.le⟩
  linarith [(criticalAngle_spec hd hm).2.2 z
    ⟨ha_Ioo.1.trans_le hz_Icc.1, hz_Icc.2.trans_lt (hφ.2.trans hcrit.2)⟩ hGz, hz_Icc.2, hφ.2]

/-- Strict positivity `0 < deriv (bifurcationF d m) φ` on `(0, criticalAngle d m)`. -/
theorem deriv_bifurcationF_pos_of_lt_criticalAngle {d : ℕ} (hd : 2 ≤ d) {m φ : ℝ} (hm : 2 < m)
    (hφ : φ ∈ Ioo 0 (criticalAngle d m)) : 0 < deriv (bifurcationF d m) φ :=
  (deriv_bifurcationF_pos_iff (by omega) (by linarith)
    ⟨hφ.1, hφ.2.trans (criticalAngle_mem_Ioo hd hm).2⟩).mpr
    (bifurcationG_pos_of_lt_criticalAngle hd hm hφ)

/-- Strict negativity `bifurcationG d m φ < 0` on `(criticalAngle d m, π)` (`2 ≤ d`, `2 < m`). -/
theorem bifurcationG_neg_of_criticalAngle_lt {d : ℕ} (hd : 2 ≤ d) {m φ : ℝ} (hm : 2 < m)
    (hφ : φ ∈ Ioo (criticalAngle d m) Real.pi) : bifurcationG d m φ < 0 := by
  have hd1 : 1 ≤ d := (by omega); have hm1 : 1 < m := by linarith
  have hcrit := criticalAngle_mem_Ioo hd hm; by_contra hge; push Not at hge
  obtain ⟨b, hb_Ioo, hb_val⟩ := exists_gt_bifurcationG_neg hd hm hφ.2
  obtain ⟨z, hz_Icc, hGz⟩ := intermediate_value_Icc' hb_Ioo.1.le
    ((continuousOn_bifurcationG_Ioo hd1 hm1).mono
      fun x hx ↦ ⟨(hcrit.1.trans hφ.1).trans_le hx.1, hx.2.trans_lt hb_Ioo.2⟩) ⟨hb_val.le, hge⟩
  linarith [(criticalAngle_spec hd hm).2.2 z
    ⟨(hcrit.1.trans hφ.1).trans_le hz_Icc.1, hz_Icc.2.trans_lt hb_Ioo.2⟩ hGz, hz_Icc.1, hφ.1]

/-- Strict negativity `deriv (bifurcationF d m) φ < 0` on `(criticalAngle d m, π)`. -/
theorem deriv_bifurcationF_neg_of_criticalAngle_lt {d : ℕ} (hd : 2 ≤ d) {m φ : ℝ} (hm : 2 < m)
    (hφ : φ ∈ Ioo (criticalAngle d m) Real.pi) : deriv (bifurcationF d m) φ < 0 :=
  (deriv_bifurcationF_neg_iff (by omega) (by linarith)
    ⟨(criticalAngle_mem_Ioo hd hm).1.trans hφ.1, hφ.2⟩).mpr
    (bifurcationG_neg_of_criticalAngle_lt hd hm hφ)

/-- Unique critical point `φ̄ ∈ (0, π)` of `bifurcationF d m` and strict derivative signs. -/
theorem prop_bifurcationF_sign_deriv {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    ∃! φBar, φBar ∈ Ioo 0 Real.pi ∧ deriv (bifurcationF d m) φBar = 0 ∧
      (∀ φ ∈ Ioo 0 φBar, 0 < deriv (bifurcationF d m) φ) ∧
      (∀ φ ∈ Ioo φBar Real.pi, deriv (bifurcationF d m) φ < 0) :=
  ⟨criticalAngle d m, ⟨criticalAngle_mem_Ioo hd hm, deriv_bifurcationF_criticalAngle hd hm,
    fun _ hφ ↦ deriv_bifurcationF_pos_of_lt_criticalAngle hd hm hφ,
    fun _ hφ ↦ deriv_bifurcationF_neg_of_criticalAngle_lt hd hm hφ⟩, fun φ ⟨hφ, hd0, _, _⟩ ↦
    (criticalAngle_spec hd hm).2.2 φ hφ
      ((deriv_bifurcationF_eq_zero_iff (by omega) (by linarith) hφ).mp hd0)⟩

/-- Unique interior critical point characterization of `deriv (bifurcationF d m)` on `(0, π)`. -/
theorem existsUnique_deriv_bifurcationF_eq_zero {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    ∃! φBar, φBar ∈ Ioo 0 Real.pi ∧ deriv (bifurcationF d m) φBar = 0 :=
  ⟨criticalAngle d m, ⟨criticalAngle_mem_Ioo hd hm, deriv_bifurcationF_criticalAngle hd hm⟩,
    fun φ ⟨hφ, hd0⟩ ↦ (criticalAngle_spec hd hm).2.2 φ hφ
      ((deriv_bifurcationF_eq_zero_iff (by omega) (by linarith) hφ).mp hd0)⟩

/-- Strict monotonicity of `bifurcationF d m` on `[0, criticalAngle d m]` (`2 ≤ d`, `2 < m`). -/
theorem strictMonoOn_bifurcationF_Icc_criticalAngle {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (bifurcationF d m) (Icc 0 (criticalAngle d m)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (criticalAngle d m))
    ((continuousOn_bifurcationF d (by linarith)).mono
      (Icc_subset_Icc_right (criticalAngle_mem_Ioo hd hm).2.le)) ?_
  rw [interior_Icc]; exact fun _ hφ ↦ deriv_bifurcationF_pos_of_lt_criticalAngle hd hm hφ

/-- Strict antitonicity of `bifurcationF d m` on `[criticalAngle d m, π]` (`2 ≤ d`, `2 < m`). -/
theorem strictAntiOn_bifurcationF_Icc_criticalAngle_pi {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (bifurcationF d m) (Icc (criticalAngle d m) Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (criticalAngle d m) Real.pi)
    ((continuousOn_bifurcationF d (by linarith)).mono
      (Icc_subset_Icc_left (criticalAngle_mem_Ioo hd hm).1.le)) ?_
  rw [interior_Icc]; exact fun _ hφ ↦ deriv_bifurcationF_neg_of_criticalAngle_lt hd hm hφ

/-- Specialization of unimodal monotonicity of `bifurcationF` to dimension `d = 2` (`2 < m`). -/
theorem lemma_bifurcationF_monotone_dim_two {m : ℝ} (hm : 2 < m) :
    ∃ φBar ∈ Ioo 0 Real.pi, StrictMonoOn (bifurcationF 2 m) (Icc 0 φBar) ∧
      StrictAntiOn (bifurcationF 2 m) (Icc φBar Real.pi) :=
  ⟨criticalAngle 2 m, criticalAngle_mem_Ioo le_rfl hm,
    strictMonoOn_bifurcationF_Icc_criticalAngle le_rfl hm,
    strictAntiOn_bifurcationF_Icc_criticalAngle_pi le_rfl hm⟩

/-- Strict positivity of `kappa3 d m` for `2 ≤ d` and `2 < m`. -/
theorem kappa3_pos {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) : 0 < kappa3 d m :=
  inv_pos.mpr (bifurcationF_pos (by omega) (by linarith) (criticalAngle_mem_Ioo hd hm))

/-- Strict inequality `kappa3 d m < kappa2 d m` for `2 ≤ d` and `2 < m`. -/
theorem kappa3_lt_kappa2 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) : kappa3 d m < kappa2 d m := by
  have hcrit := criticalAngle_mem_Ioo hd hm
  rw [kappa3_def, ← inv_bifurcationF_pi_eq_kappa2]
  exact inv_strictAnti₀ (bifurcationF_pi_eq_bifurcationH_neg_one d m ▸
    bifurcationH_pos (by omega) (by linarith) le_rfl)
    (strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm
      ⟨le_rfl, hcrit.2.le⟩ ⟨hcrit.2.le, le_rfl⟩ hcrit.2)

/-- Strict global maximum of `bifurcationF d m` on `[0, π]` at `criticalAngle d m`. -/
theorem bifurcationF_lt_of_ne_criticalAngle {d : ℕ} (hd : 2 ≤ d) {m φ : ℝ} (hm : 2 < m)
    (hφ : φ ∈ Icc 0 Real.pi) (hne : φ ≠ criticalAngle d m) :
    bifurcationF d m φ < bifurcationF d m (criticalAngle d m) := by
  have hcrit := criticalAngle_mem_Ioo hd hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_bifurcationF_Icc_criticalAngle hd hm ⟨hφ.1, hlt.le⟩
      ⟨hcrit.1.le, le_rfl⟩ hlt
  · exact strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm ⟨le_rfl, hcrit.2.le⟩
      ⟨hgt.le, hφ.2⟩ hgt

/-- Unique root `criticalAngle d m` of `bifurcationF d m φ = (kappa3 d m)⁻¹` in `(0, π)`. -/
theorem existsUnique_phi_bifurcationF_kappa3 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    ∃! φ, φ ∈ Ioo 0 Real.pi ∧ bifurcationF d m φ = (kappa3 d m)⁻¹ := by
  refine ⟨criticalAngle d m, ⟨criticalAngle_mem_Ioo hd hm, by rw [kappa3_def, inv_inv]⟩,
    fun φ ⟨hφ, heq⟩ ↦ ?_⟩; by_contra hne
  have hlt := bifurcationF_lt_of_ne_criticalAngle hd hm ⟨hφ.1.le, hφ.2.le⟩ hne
  rw [heq, kappa3_def, inv_inv] at hlt; exact hlt.false

/-- For `κ ∈ (kappa3 d m, kappa2 d m)`, `bifurcationF d m φ = κ⁻¹` has one root in
`(0, criticalAngle d m)` and one in `(criticalAngle d m, π)`, with no other roots in `(0, π)`. -/
theorem existsUnique_two_roots_bifurcationF_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm : 2 < m) (hκ : κ ∈ Ioo (kappa3 d m) (kappa2 d m)) :
    (∃! φ₁, φ₁ ∈ Ioo 0 (criticalAngle d m) ∧ bifurcationF d m φ₁ = κ⁻¹) ∧
      (∃! φ₂, φ₂ ∈ Ioo (criticalAngle d m) Real.pi ∧ bifurcationF d m φ₂ = κ⁻¹) ∧
      ∀ φ ∈ Ioo 0 Real.pi, bifurcationF d m φ = κ⁻¹ →
        φ ∈ Ioo 0 (criticalAngle d m) ∨ φ ∈ Ioo (criticalAngle d m) Real.pi := by
  have hcrit := criticalAngle_mem_Ioo hd hm; have hm1 : 1 < m := by linarith
  have hk3_pos := kappa3_pos hd hm
  have hinv_lt_max : κ⁻¹ < bifurcationF d m (criticalAngle d m) := by
    simpa only [kappa3_def, inv_inv] using inv_strictAnti₀ hk3_pos hκ.1
  have hmin_lt_inv : bifurcationF d m Real.pi < κ⁻¹ := by
    simpa only [← inv_bifurcationF_pi_eq_kappa2, inv_inv] using
      inv_strictAnti₀ (hk3_pos.trans hκ.1) hκ.2
  obtain ⟨φ₁, hφ₁, hF₁⟩ := intermediate_value_Ioo hcrit.1.le
    ((continuousOn_bifurcationF d hm1).mono (Icc_subset_Icc_right hcrit.2.le))
    ⟨by rw [bifurcationF_zero]; exact inv_pos.mpr (hk3_pos.trans hκ.1), hinv_lt_max⟩
  obtain ⟨φ₂, hφ₂, hF₂⟩ := intermediate_value_Ioo' hcrit.2.le
    ((continuousOn_bifurcationF d hm1).mono (Icc_subset_Icc_left hcrit.1.le))
    ⟨hmin_lt_inv, hinv_lt_max⟩
  refine ⟨⟨φ₁, ⟨hφ₁, hF₁⟩, fun y ⟨hy, hFy⟩ ↦
      ((strictMonoOn_bifurcationF_Icc_criticalAngle hd hm).mono Ioo_subset_Icc_self).injOn hy hφ₁
        (hFy.trans hF₁.symm)⟩,
    ⟨φ₂, ⟨hφ₂, hF₂⟩, fun y ⟨hy, hFy⟩ ↦
      ((strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm).mono Ioo_subset_Icc_self).injOn
        hy hφ₂ (hFy.trans hF₂.symm)⟩, fun φ hφ hFφ ↦ ?_⟩
  exact (lt_trichotomy φ (criticalAngle d m)).elim (fun h ↦ Or.inl ⟨hφ.1, h⟩) fun h ↦
    h.elim (fun h0 ↦ by subst h0; linarith) fun h ↦ Or.inr ⟨h, hφ.2⟩

/-- Unique root in `(0, criticalAngle d m)` (none in `[criticalAngle d m, π)`) for `κ ≥ κ₂`. -/
theorem existsUnique_phi_bifurcationF_of_kappa2_le {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm : 2 < m) (hκ : kappa2 d m ≤ κ) :
    (∃! φ₁, φ₁ ∈ Ioo 0 (criticalAngle d m) ∧ bifurcationF d m φ₁ = κ⁻¹) ∧
      ∀ φ ∈ Ico (criticalAngle d m) Real.pi, bifurcationF d m φ ≠ κ⁻¹ := by
  have hcrit := criticalAngle_mem_Ioo hd hm; have hm1 : 1 < m := by linarith
  have hk2_pos : 0 < kappa2 d m := kappa2_pos (by omega) hm1
  have hinv_le_pi : κ⁻¹ ≤ bifurcationF d m Real.pi := by
    simpa only [← inv_bifurcationF_pi_eq_kappa2, inv_inv] using
      (inv_le_inv₀ (hk2_pos.trans_le hκ) hk2_pos).mpr hκ
  have hanti := strictAntiOn_bifurcationF_Icc_criticalAngle_pi hd hm
  obtain ⟨φ₁, hφ₁, hF₁⟩ := intermediate_value_Ioo hcrit.1.le
    ((continuousOn_bifurcationF d hm1).mono (Icc_subset_Icc_right hcrit.2.le))
    ⟨by rw [bifurcationF_zero]; exact inv_pos.mpr (hk2_pos.trans_le hκ),
      hinv_le_pi.trans_lt (hanti ⟨le_rfl, hcrit.2.le⟩ ⟨hcrit.2.le, le_rfl⟩ hcrit.2)⟩
  exact ⟨⟨φ₁, ⟨hφ₁, hF₁⟩, fun y ⟨hy, hFy⟩ ↦
      ((strictMonoOn_bifurcationF_Icc_criticalAngle hd hm).mono Ioo_subset_Icc_self).injOn hy hφ₁
        (hFy.trans hF₁.symm)⟩,
    fun φ hφ ↦ (hinv_le_pi.trans_lt (hanti ⟨hφ.1, hφ.2.le⟩ ⟨hcrit.2.le, le_rfl⟩ hφ.2)).ne'⟩

/-- For `1 < m < 2`, `0 < bifurcationG d m φ` across all `φ ∈ (0, π)` (`1 ≤ d`). -/
theorem bifurcationG_pos_of_lt_two {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hφ : φ ∈ Ioo 0 Real.pi) : 0 < bifurcationG d m φ := by
  by_contra hle; push Not at hle
  obtain ⟨a, ha_Ioo, ha_val⟩ := exists_lt_bifurcationG_pos d hm1 hφ.1
  have hsub : Icc a φ ⊆ Ioo 0 Real.pi := fun x hx ↦ ⟨ha_Ioo.1.trans_le hx.1, hx.2.trans_lt hφ.2⟩
  obtain ⟨c, hc_Ioc, hGc_neg, hc_neg⟩ := first_zero_crossing_from_neg
    (f := fun x ↦ -bifurcationG d m x) ha_Ioo.2 (((continuousOn_bifurcationG_Ioo hd hm1).mono
      hsub).neg) (neg_neg_of_pos ha_val) (neg_nonneg.mpr hle)
  have hc_Ioo : c ∈ Ioo 0 Real.pi := ⟨ha_Ioo.1.trans hc_Ioc.1, hc_Ioc.2.trans_lt hφ.2⟩
  have hge := deriv_nonneg_of_neg_left hc_Ioc.1 ((hasDerivAt_bifurcationG hd hm1 hc_Ioo).neg)
    hGc_neg hc_neg
  rw [← (hasDerivAt_bifurcationG hd hm1 hc_Ioo).deriv] at hge
  linarith [lemma_bifurcationG_deriv_pos_of_eq_zero hd hm1 hm2 hc_Ioo (neg_eq_zero.mp hGc_neg)]

/-- For `1 < m < 2`, `0 < deriv (bifurcationF d m) φ` across all `φ ∈ (0, π)` (`1 ≤ d`). -/
theorem deriv_bifurcationF_pos_of_lt_two {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hφ : φ ∈ Ioo 0 Real.pi) : 0 < deriv (bifurcationF d m) φ :=
  (deriv_bifurcationF_pos_iff hd hm1 hφ).mpr (bifurcationG_pos_of_lt_two hd hm1 hm2 hφ)

/-- For `1 < m < 2`, `bifurcationF d m` is strictly increasing on `[0, π]` (`1 ≤ d`). -/
theorem strictMonoOn_bifurcationF_of_lt_two {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : StrictMonoOn (bifurcationF d m) (Icc 0 Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (continuousOn_bifurcationF d hm1) ?_
  rw [interior_Icc]; exact fun _ hφ ↦ deriv_bifurcationF_pos_of_lt_two hd hm1 hm2 hφ

/-- Unique root `φ ∈ (0, π)` of `bifurcationF d m φ = κ⁻¹` (`1 < m < 2`, `kappa2 d m < κ`). -/
theorem existsUnique_phi_bifurcationF_of_lt_two {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m < κ) :
    ∃! φ, φ ∈ Ioo 0 Real.pi ∧ bifurcationF d m φ = κ⁻¹ := by
  have hk2_pos : 0 < kappa2 d m := kappa2_pos hd hm1
  have hinv_lt_pi : κ⁻¹ < bifurcationF d m Real.pi := by
    simpa only [← inv_bifurcationF_pi_eq_kappa2, inv_inv] using inv_strictAnti₀ hk2_pos hκ
  obtain ⟨φ, hφ, hFφ⟩ := intermediate_value_Ioo Real.pi_pos.le (continuousOn_bifurcationF d hm1)
    ⟨by rw [bifurcationF_zero]; exact inv_pos.mpr (hk2_pos.trans hκ), hinv_lt_pi⟩
  exact ⟨φ, ⟨hφ, hFφ⟩, fun y ⟨hy, hFy⟩ ↦
    ((strictMonoOn_bifurcationF_of_lt_two hd hm1 hm2).mono Ioo_subset_Icc_self).injOn hy hφ
      (hFy.trans hFφ.symm)⟩

end Papers.arxiv_2608_26415
