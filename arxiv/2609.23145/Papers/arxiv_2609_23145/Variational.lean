module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23145.NullStructure
public import TauCeti.Analysis.Sobolev.Circle.Slobodeckij

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Variational Energy Space, Compact $W^{1/4,4}$ Embeddings, and Euler–Lagrange Equivalence

Formalization of the variational energy space remark in Section 2 (`sec:functional`) and the
Hamiltonian energy `\eqref{eq:energy}` in Section 1.3 of *"Local Bifurcations from Single-Mode
Traveling Waves in the Filamentation Equation"* (`arXiv:2609.23145`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Hamiltonian variational energy `variationalEnergy`, Gagliardo seminorm `gagliardoEnergyW14`,
  and $W^{1/4,4}(\mathbb{T})$ norm power `w14NormPow4`;
- Integrability and continuous $H^s(\mathbb{T}) \hookrightarrow W^{1/4,4}(\mathbb{T})$ bounds
  for $s > 1/2$ (`exists_gagliardoEnergyW14_le`, `exists_w14NormPow4_le`,
  `exists_variationalEnergy_le`);
- Compact Rellich–Kondrachov embeddings $X^s \hookrightarrow\hookrightarrow X^t$ ($t < s$),
  $H^s(\mathbb{T}) \hookrightarrow\hookrightarrow W^{1/4,4}(\mathbb{T})$ ($s > 1/2$), and
  $X^s \hookrightarrow\hookrightarrow W^{1/4,4}(\mathbb{T})$ ($s > 3/2$)
  (`isCompactOperator_inclusionXs`, `exists_seq_compact_w14_circleSobolev`,
  `exists_seq_compact_w14_Xs`);
- Equivalence between the constrained energy Euler–Lagrange equation and $\mathcal{F}(u, \lambda)
  = 0$ on $X^s$ (`travelingWaveMap_eq_zero_iff_eulerLagrange`,
  `eulerLagrange_iff_travelingWaveMap`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology TauCeti
open scoped ENNReal

namespace Papers.arxiv_2609_23145

noncomputable section

local instance instFactTwoPiPosVar : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "e𝕋" => fourier (T := 2 * Real.pi)
local notation "toC" => CircleSobolev.toContinuousMap (2 * Real.pi)
local notation "wS" => CircleSobolev.weight
local notation "μ𝕋" => AddCircle.haarAddCircle
local notation "ofR" => ENNReal.ofReal
local notation "Hs" => fun s ↦ CircleSobolev s ℂ

/-- The Hamiltonian variational energy $E_\sigma(u)$ on `CircleSobolev s ℂ` for $s > 1/2$. -/
def variationalEnergy {s : ℝ} (hs : 1 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) : ℝ :=
  let U := CircleSobolev.toContinuousMap (2 * Real.pi) hs u
  (1 / (4 * Real.pi ^ 2)) * (∫ x : AddCircle (2 * Real.pi), ∫ y : AddCircle (2 * Real.pi),
    ‖U x - U y‖ ^ 4 / (1 - (fourier (T := 2 * Real.pi) 1 (x - y)).re)) -
    (2 * σ / Real.pi) * ∫ x : AddCircle (2 * Real.pi), ‖U x‖ ^ 4

theorem variationalEnergy_def {s : ℝ} (hs : 1 / 2 < s) (σ : ℝ) (u : CircleSobolev s ℂ) :
    variationalEnergy hs σ u = let U := toC hs u
      (1 / (4 * Real.pi ^ 2)) * (∫ x : 𝕋, ∫ y : 𝕋, ‖U x - U y‖ ^ 4 / (1 - (e𝕋 1 (x - y)).re)) -
        (2 * σ / Real.pi) * ∫ x : 𝕋, ‖U x‖ ^ 4 := (rfl)

/-- The fourth power $[u]_{W^{1/4,4}}^4$ of the $W^{1/4,4}(\mathbb{T})$ Gagliardo seminorm. -/
def gagliardoEnergyW14 {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) : ℝ :=
  let U := CircleSobolev.toContinuousMap (2 * Real.pi) hs u
  ∫ x : AddCircle (2 * Real.pi), ∫ y : AddCircle (2 * Real.pi), ‖U x - U y‖ ^ 4 / ‖x - y‖ ^ 2

theorem gagliardoEnergyW14_def {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    gagliardoEnergyW14 hs u =
      let U := toC hs u; ∫ x : 𝕋, ∫ y : 𝕋, ‖U x - U y‖ ^ 4 / ‖x - y‖ ^ 2 := (rfl)

/-- Fourth power $\int_{\mathbb{T}} |u|^4 + [u]_{W^{1/4,4}}^4$ of the $W^{1/4,4}$ norm. -/
def w14NormPow4 {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) : ℝ :=
  (∫ x : AddCircle (2 * Real.pi), ‖CircleSobolev.toContinuousMap (2 * Real.pi) hs u x‖ ^ 4) +
    gagliardoEnergyW14 hs u

theorem w14NormPow4_def {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    w14NormPow4 hs u = (∫ x : 𝕋, ‖toC hs u x‖ ^ 4) + gagliardoEnergyW14 hs u := (rfl)

theorem w14NormPow4_inclusion {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t) (hts : t ≤ s)
    (u : CircleSobolev s ℂ) :
    w14NormPow4 hs u = w14NormPow4 ht (CircleSobolev.inclusion hts u) := by
  have htoC : toC hs u = toC ht (CircleSobolev.inclusion hts u) := by
    ext x
    simp [CircleSobolev.toContinuousMap_apply]
  rw [w14NormPow4_def, w14NormPow4_def, gagliardoEnergyW14_def, gagliardoEnergyW14_def, htoC]

/-- Compact Sobolev embedding $X^s \hookrightarrow\hookrightarrow X^t$ for $t < s$. -/
theorem isCompactOperator_inclusionXs {s t : ℝ} (h : t < s) :
    IsCompactOperator (inclusionXs h.le) := by
  rw [show ⇑(inclusionXs h.le) = Set.codRestrict
      (⇑(CircleSobolev.inclusion h.le) ∘ ⇑(Xs s).subtypeL) (Xs t)
      (fun u ↦ by simpa [coe_inclusionXs] using (inclusionXs h.le u).2) from
    funext fun u ↦ Subtype.ext (coe_inclusionXs h.le u)]
  exact ((CircleSobolev.isCompactOperator_inclusion h).comp_clm (Xs s).subtypeL).codRestrict
    _ (isClosed_Xs t)

private lemma slobodeckijEnergy_half_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Hs s, CircleSobolev.slobodeckijEnergy (2 * Real.pi) (1 / 2)
      (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) ≤ ofR (C * ‖u‖ ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := CircleSobolev.exists_slobodeckijEnergy_le (E := ℂ) (2 * Real.pi)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨C, hC, fun u ↦ ?_⟩
  let u12 : Hs (1 / 2) := CircleSobolev.inclusion (by linarith : 1 / 2 ≤ s) u
  rw [show CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u =
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) u12 by simp [u12]]
  exact (hbd u12).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (CircleSobolev.norm_inclusion_le _ u) 2) hC))

private lemma lintegral_gagliardoW14_le {s : ℝ} (hs : 1 / 2 < s) (C₀ : ℝ)
    (hbd : ∀ u : Hs s, CircleSobolev.slobodeckijEnergy (2 * Real.pi) (1 / 2)
      (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) ≤ ofR (C₀ * ‖u‖ ^ 2)) (u : Hs s) :
    (∫⁻ x : 𝕋, ∫⁻ y : 𝕋, ofR (‖toC hs u x - toC hs u y‖ ^ 4 / ‖x - y‖ ^ 2) ∂volume ∂volume) ≤
      ofR (8 * Real.pi * (∑' n : ℤ, wS (-(2 * s)) n) * C₀ * ‖u‖ ^ 4) := by
  let U := toC hs u; let K := ∑' n : ℤ, wS (-(2 * s)) n
  have hK : 0 ≤ K := tsum_nonneg fun n ↦ CircleSobolev.weight_nonneg _ n
  let M : ℝ := 4 * K * ‖u‖ ^ 2; have hM : 0 ≤ M := by positivity
  have hpt (x y : 𝕋) : ‖U x - U y‖ ^ 4 / ‖x - y‖ ^ 2 ≤ M * (‖U x - U y‖ ^ 2 / ‖x - y‖ ^ 2) := by
    have hU := CircleSobolev.norm_toContinuousMap_le (2 * Real.pi) hs u
    have hdiff : ‖U x - U y‖ ≤ 2 * √K * ‖u‖ :=
      (norm_sub_le _ _).trans (by linarith [U.norm_coe_le_norm x, U.norm_coe_le_norm y])
    have hsq : ‖U x - U y‖ ^ 2 ≤ M := (pow_le_pow_left₀ (norm_nonneg _) hdiff 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hK]; dsimp only [M]; ring)
    exact (by ring : _ = ‖U x - U y‖ ^ 2 * (‖U x - U y‖ ^ 2 / ‖x - y‖ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_right hsq (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hslob : (∫⁻ x : 𝕋, ∫⁻ y : 𝕋, ofR (‖U x - U y‖ ^ 2 / ‖x - y‖ ^ 2) ∂volume ∂volume) =
      ofR (2 * Real.pi) * CircleSobolev.slobodeckijEnergy (2 * Real.pi) (1 / 2)
        (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) := by
    have hU_ae : CircleSobolev.toLpₗᵢ (2 * Real.pi)
        (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) =ᵐ[μ𝕋] U :=
      (CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) hs u).symm ▸
        ContinuousMap.coeFn_toLp μ𝕋 U
    rw [CircleSobolev.slobodeckijEnergy_eq_lintegral_lintegral (2 * Real.pi)
        U.continuous.measurable hU_ae (1 / 2),
      AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), lintegral_smul_measure]
    congr 1; refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two, div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _),
      norm_sub_rev (U x) (U y), norm_sub_rev x y]
  calc _ ≤ ∫⁻ x, ∫⁻ y, ofR M * ofR (‖U x - U y‖ ^ 2 / ‖x - y‖ ^ 2) ∂volume ∂volume :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦
          (ENNReal.ofReal_mul hM).symm ▸ ENNReal.ofReal_le_ofReal (hpt x y)
    _ ≤ ofR M * (ofR (2 * Real.pi) * ofR (C₀ * ‖u‖ ^ 2)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rw [hslob]; gcongr; exact hbd u
    _ = ofR (8 * Real.pi * K * C₀ * ‖u‖ ^ 4) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
        congr 1; dsimp [M]; ring

private lemma variational_pointwise_le {s : ℝ} (hs : 1 / 2 < s) (u : Hs s) (x y : 𝕋) :
    ‖toC hs u x - toC hs u y‖ ^ 4 / (1 - (e𝕋 1 (x - y)).re) ≤
      (Real.pi ^ 2 / 2) * (‖toC hs u x - toC hs u y‖ ^ 4 / ‖x - y‖ ^ 2) := by
  by_cases hxy : x - y = 0; · obtain rfl : x = y := sub_eq_zero.mp hxy; simp
  have := norm_pos_iff.mpr hxy
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (two_div_pi_sq_mul_norm_sq_le_one_sub_cos (x - y))).trans_eq (by field_simp [Real.pi_ne_zero])

theorem integrable_gagliardoW14_integrand {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖CircleSobolev.toContinuousMap (2 * Real.pi) hs u p.1 -
        CircleSobolev.toContinuousMap (2 * Real.pi) hs u p.2‖ ^ 4 / ‖p.1 - p.2‖ ^ 2)
      (volume.prod volume) := by
  let U := toC hs u; obtain ⟨C₀, _, hbd⟩ := slobodeckijEnergy_half_le hs
  have hm : Measurable fun p : 𝕋 × 𝕋 ↦ ‖U p.1 - U p.2‖ ^ 4 / ‖p.1 - p.2‖ ^ 2 :=
    ((by fun_prop : Measurable fun p : 𝕋 × 𝕋 ↦ ‖U p.1 - U p.2‖ ^ 4)).div (by fun_prop)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable,
    show (fun x ↦ ∫⁻ y, ‖‖U x - U y‖ ^ 4 / ‖x - y‖ ^ 2‖ₑ ∂volume) =
      fun x ↦ ∫⁻ y, ofR (‖U x - U y‖ ^ 4 / ‖x - y‖ ^ 2) ∂volume from funext fun _ ↦
        lintegral_congr fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]]
  exact (lintegral_gagliardoW14_le hs C₀ hbd u).trans_lt ENNReal.ofReal_lt_top

theorem integrable_variationalEnergy_integrand {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖CircleSobolev.toContinuousMap (2 * Real.pi) hs u p.1 -
        CircleSobolev.toContinuousMap (2 * Real.pi) hs u p.2‖ ^ 4 /
        (1 - (fourier (T := 2 * Real.pi) 1 (p.1 - p.2)).re)) (volume.prod volume) := by
  refine Integrable.mono' ((integrable_gagliardoW14_integrand hs u).const_mul (Real.pi ^ 2 / 2))
    (((by fun_prop : Measurable fun p : 𝕋 × 𝕋 ↦ ‖toC hs u p.1 - toC hs u p.2‖ ^ 4)).div
      (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by
    linarith [two_div_pi_sq_mul_norm_sq_le_one_sub_cos (p.1 - p.2),
      show (0 : ℝ) ≤ 2 / Real.pi ^ 2 * ‖p.1 - p.2‖ ^ 2 by positivity]))]
  exact variational_pointwise_le hs u p.1 p.2

/-- Continuous $W^{1/4,4}$ Gagliardo double-integral bound for $s > 1/2$. -/
theorem exists_gagliardoEnergyW14_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : CircleSobolev s ℂ,
      0 ≤ gagliardoEnergyW14 hs u ∧ gagliardoEnergyW14 hs u ≤ C * ‖u‖ ^ 4 := by
  obtain ⟨C₀, hC₀, hbd⟩ := slobodeckijEnergy_half_le hs; let K := ∑' n : ℤ, wS (-(2 * s)) n
  have hK : 0 ≤ K := tsum_nonneg fun n ↦ CircleSobolev.weight_nonneg _ n
  refine ⟨8 * Real.pi * K * C₀, by positivity, fun u ↦ ?_⟩
  have hint := integrable_gagliardoW14_integrand hs u
  refine ⟨by rw [gagliardoEnergyW14_def, ← integral_prod _ hint]; exact integral_nonneg fun _ ↦
      div_nonneg (by positivity) (sq_nonneg _), ?_⟩
  rw [gagliardoEnergyW14_def, ← integral_prod _ hint,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hint.aestronglyMeasurable,
    lintegral_prod _ hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_gagliardoW14_le hs C₀ hbd u)

private lemma l4_integral_le {s : ℝ} (hs : 1 / 2 < s) (u : Hs s) :
    0 ≤ (∫ x : 𝕋, ‖toC hs u x‖ ^ 4) ∧
      (∫ x : 𝕋, ‖toC hs u x‖ ^ 4) ≤ 2 * Real.pi * (∑' n : ℤ, wS (-(2 * s)) n) ^ 2 * ‖u‖ ^ 4 := by
  let U := toC hs u; let K := ∑' n : ℤ, wS (-(2 * s)) n
  have hK : 0 ≤ K := tsum_nonneg fun n ↦ CircleSobolev.weight_nonneg _ n
  have hint : Integrable (fun x : 𝕋 ↦ ‖U x‖ ^ 4) := (by fun_prop : Continuous fun x : 𝕋 ↦
    ‖U x‖ ^ 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨integral_nonneg fun _ ↦ by positivity,
    (integral_mono hint (integrable_const (K ^ 2 * ‖u‖ ^ 4)) fun x ↦
      (pow_le_pow_left₀ (norm_nonneg _) ((U.norm_coe_le_norm x).trans
        (CircleSobolev.norm_toContinuousMap_le (2 * Real.pi) hs u)) 4).trans_eq (by
          rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hK])).trans_eq (by
      rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring)⟩

/-- Continuous embedding $H^s(\mathbb{T}) \hookrightarrow W^{1/4,4}(\mathbb{T})$ for $s > 1/2$. -/
theorem exists_w14NormPow4_le {s : ℝ} (hs : 1 / 2 < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : CircleSobolev s ℂ,
      0 ≤ w14NormPow4 hs u ∧ w14NormPow4 hs u ≤ C * ‖u‖ ^ 4 := by
  obtain ⟨C₁, hC₁, hgag⟩ := exists_gagliardoEnergyW14_le hs; let K := ∑' n : ℤ, wS (-(2 * s)) n
  have hK : 0 ≤ K := tsum_nonneg fun n ↦ CircleSobolev.weight_nonneg _ n
  refine ⟨2 * Real.pi * K ^ 2 + C₁, by positivity, fun u ↦ ?_⟩
  obtain ⟨hL4_nn, hL4_le⟩ := l4_integral_le hs u; exact ⟨add_nonneg hL4_nn (hgag u).1, by
    rw [w14NormPow4_def]; exact (add_le_add hL4_le (hgag u).2).trans_eq (by ring)⟩

private lemma exists_subseq_tendsto_of_isCompactOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T) {u : ℕ → E}
    (hub : ∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) :
    ∃ (v : F) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 v) := by
  obtain ⟨B, hB⟩ := hub
  obtain ⟨K, hK_comp, hK_sub⟩ := hT.image_closedBall_subset_compact (max B 1)
  have hmem : ∀ n : ℕ, T (u n) ∈ K := fun n ↦ by
    refine hK_sub ⟨u n, Metric.mem_closedBall.mpr ?_, rfl⟩
    simpa [dist_zero_right] using (hB n).trans (le_max_left B 1)
  obtain ⟨v, -, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact hmem
  exact ⟨v, φ, hφ_mono, hφ_lim⟩

private lemma exists_cauchy_w14_of_tendsto {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t)
    (hts : t ≤ s) {u : ℕ → Hs s} {v : Hs t} {φ : ℕ → ℕ}
    (hlim : Tendsto (fun n ↦ CircleSobolev.inclusion hts (u (φ n))) atTop (𝓝 v)) :
    Tendsto (fun n ↦ w14NormPow4 ht (CircleSobolev.inclusion hts (u (φ n)) - v)) atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, w14NormPow4 hs (u (φ m) - u (φ n)) < ε) := by
  obtain ⟨C, hC, hbd⟩ := exists_w14NormPow4_le ht
  have hnorm0 : Tendsto (fun n ↦ ‖CircleSobolev.inclusion hts (u (φ n)) - v‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (sub_self v ▸ hlim.sub_const v)
  refine ⟨squeeze_zero (fun n ↦ (hbd _).1) (fun n ↦ (hbd _).2)
    (by simpa using tendsto_const_nhds.mul (hnorm0.pow 4)), fun ε hε ↦ ?_⟩
  have hC1 : 0 < C + 1 := by linarith
  let δ : ℝ := min 1 ((ε / (32 * (C + 1))) ^ (1 / 4 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_bd : (C + 1) * (2 * δ) ^ 4 < ε := by
    have hpow : (2 * δ) ^ 4 ≤ (2 * (ε / (32 * (C + 1))) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by gcongr; exact min_le_right _ _) 4
    have hpow2 : (2 * (ε / (32 * (C + 1))) ^ (1 / 4 : ℝ)) ^ 4 = ε / (2 * (C + 1)) := by
      rw [mul_pow, ← Real.rpow_natCast ((ε / (32 * (C + 1))) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
      have hne : C + 1 ≠ 0 := hC1.ne'
      field_simp
      norm_num
    calc (C + 1) * (2 * δ) ^ 4
        ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (hpow.trans_eq hpow2) hC1.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm0.eventually (Metric.ball_mem_nhds 0 hδ_pos))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm' : ‖CircleSobolev.inclusion hts (u (φ m)) - v‖ < δ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN m hm
  have hn' : ‖CircleSobolev.inclusion hts (u (φ n)) - v‖ < δ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN n hn
  have hdiff : ‖CircleSobolev.inclusion hts (u (φ m) - u (φ n))‖ ≤ 2 * δ := by
    rw [map_sub, show CircleSobolev.inclusion hts (u (φ m)) -
        CircleSobolev.inclusion hts (u (φ n)) = (CircleSobolev.inclusion hts (u (φ m)) - v) -
          (CircleSobolev.inclusion hts (u (φ n)) - v) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  calc w14NormPow4 hs (u (φ m) - u (φ n))
      = w14NormPow4 ht (CircleSobolev.inclusion hts (u (φ m) - u (φ n))) :=
        w14NormPow4_inclusion hs ht hts _
    _ ≤ C * ‖CircleSobolev.inclusion hts (u (φ m) - u (φ n))‖ ^ 4 := (hbd _).2
    _ ≤ (C + 1) * (2 * δ) ^ 4 := by gcongr; linarith
    _ < ε := hδ_bd

/-- Compact Rellich–Kondrachov embedding
$H^s(\mathbb{T}) \hookrightarrow\hookrightarrow W^{1/4,4}(\mathbb{T})$ for every $s > 1/2$:
every norm-bounded sequence in $H^s(\mathbb{T})$ has a subsequence converging in
$W^{1/4,4}(\mathbb{T})$ to a limit $v \in H^{(1/2+s)/2}(\mathbb{T}) \subseteq
W^{1/4,4}(\mathbb{T})$ (and in particular is Cauchy in $W^{1/4,4}(\mathbb{T})$). -/
theorem exists_seq_compact_w14_circleSobolev {s : ℝ} (hs : 1 / 2 < s)
    {u : ℕ → CircleSobolev s ℂ} (hub : ∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) :
    ∃ (v : CircleSobolev ((1 / 2 + s) / 2) ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ w14NormPow4 (by linarith : 1 / 2 < (1 / 2 + s) / 2)
        (CircleSobolev.inclusion (by linarith : (1 / 2 + s) / 2 ≤ s) (u (φ n)) - v))
        atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, w14NormPow4 hs (u (φ m) - u (φ n)) < ε) := by
  have ht : 1 / 2 < (1 / 2 + s) / 2 := by linarith
  have hlt : (1 / 2 + s) / 2 < s := by linarith
  have hcomp : IsCompactOperator (((CircleSobolev.inclusion hlt.le).restrictScalars ℝ :
      Hs s →L[ℝ] Hs ((1 / 2 + s) / 2))) :=
    CircleSobolev.isCompactOperator_inclusion (E := ℂ) hlt
  obtain ⟨v, φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_of_isCompactOperator hcomp hub
  obtain ⟨htend, hcauchy⟩ := exists_cauchy_w14_of_tendsto hs ht hlt.le hφ_lim
  exact ⟨v, φ, hφ_mono, htend, hcauchy⟩

/-- Compact Rellich–Kondrachov embedding $X^s \hookrightarrow\hookrightarrow
W^{1/4,4}(\mathbb{T})$ for every $s > 3/2$ (`rmk` variational space). -/
theorem exists_seq_compact_w14_Xs {s : ℝ} (hs : 3 / 2 < s)
    {u : ℕ → Xs s} (hub : ∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) :
    ∃ (v : Xs ((1 / 2 + s) / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ w14NormPow4 (by linarith : 1 / 2 < (1 / 2 + s) / 2)
        (((inclusionXs (by linarith : (1 / 2 + s) / 2 ≤ s) (u (φ n)) -
          v : Xs ((1 / 2 + s) / 2)) : CircleSobolev ((1 / 2 + s) / 2) ℂ)))
        atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        w14NormPow4 (by linarith) ((u (φ m) - u (φ n) : Xs s) : CircleSobolev s ℂ) < ε) := by
  have ht : 1 / 2 < (1 / 2 + s) / 2 := by linarith
  have hlt : (1 / 2 + s) / 2 < s := by linarith
  obtain ⟨v, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_of_isCompactOperator (isCompactOperator_inclusionXs hlt) hub
  have hlim_coe : Tendsto (fun n ↦ CircleSobolev.inclusion hlt.le ((u (φ n) : Xs s) : Hs s))
      atTop (𝓝 (v : Hs ((1 / 2 + s) / 2))) :=
    ((Xs _).subtypeL.continuous.continuousAt.tendsto.comp hφ_lim).congr fun n ↦
      coe_inclusionXs hlt.le (u (φ n))
  obtain ⟨htend, hcauchy⟩ := exists_cauchy_w14_of_tendsto (u := fun n ↦ (u n : Hs s))
    (by linarith) ht hlt.le hlim_coe
  exact ⟨v, φ, hφ_mono, htend.congr fun n ↦ by rw [Submodule.coe_sub, coe_inclusionXs],
    fun ε hε ↦ by simpa only [Submodule.coe_sub] using hcauchy ε hε⟩

/-- Quartic $H^s$ bound for the Hamiltonian variational energy $E_\sigma(u)$ ($s > 1/2$). -/
theorem exists_variationalEnergy_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (σ : ℝ) (u : CircleSobolev s ℂ),
      |variationalEnergy hs σ u| ≤ (C₁ + |σ| * C₂) * ‖u‖ ^ 4 := by
  obtain ⟨Cg, hCg, hgag⟩ := exists_gagliardoEnergyW14_le hs; let K := ∑' n : ℤ, wS (-(2 * s)) n
  have hK : 0 ≤ K := tsum_nonneg fun n ↦ CircleSobolev.weight_nonneg _ n
  refine ⟨(1 / (4 * Real.pi ^ 2)) * (Real.pi ^ 2 / 2 * Cg), (2 / Real.pi) * (2 * Real.pi * K ^ 2),
    by positivity, by positivity, fun σ u ↦ ?_⟩
  have hint_var := integrable_variationalEnergy_integrand hs u
  have hint_gag := integrable_gagliardoW14_integrand hs u
  set I₁ : ℝ := ∫ x : 𝕋, ∫ y : 𝕋, ‖toC hs u x - toC hs u y‖ ^ 4 / (1 - (e𝕋 1 (x - y)).re)
  have hvar_nn : 0 ≤ I₁ := by
    dsimp only [I₁]; rw [← integral_prod _ hint_var]; refine integral_nonneg fun p ↦
      div_nonneg (by positivity) ?_
    linarith [two_div_pi_sq_mul_norm_sq_le_one_sub_cos (p.1 - p.2),
      show (0 : ℝ) ≤ 2 / Real.pi ^ 2 * ‖p.1 - p.2‖ ^ 2 by positivity]
  have hvar_le : I₁ ≤ Real.pi ^ 2 / 2 * (Cg * ‖u‖ ^ 4) := by
    dsimp only [I₁]; rw [← integral_prod _ hint_var]
    refine (integral_mono hint_var (hint_gag.const_mul _) fun p ↦
      variational_pointwise_le hs u p.1 p.2).trans ?_
    rw [integral_const_mul, integral_prod _ hint_gag, ← gagliardoEnergyW14_def hs u]
    gcongr; exact (hgag u).2
  obtain ⟨hL4_nn, hL4_le⟩ := l4_integral_le hs u; rw [variationalEnergy_def]; dsimp only
  calc |1 / (4 * Real.pi ^ 2) * I₁ - 2 * σ / Real.pi * ∫ x : 𝕋, ‖toC hs u x‖ ^ 4|
      ≤ 1 / (4 * Real.pi ^ 2) * I₁ + |σ| * (2 / Real.pi) * ∫ x : 𝕋, ‖toC hs u x‖ ^ 4 :=
        (abs_sub _ _).trans_eq (by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hvar_nn, abs_mul,
            abs_of_nonneg hL4_nn, abs_div, abs_mul, abs_of_pos zero_lt_two,
            abs_of_pos Real.pi_pos]; ring)
    _ ≤ 1 / (4 * Real.pi ^ 2) * (Real.pi ^ 2 / 2 * (Cg * ‖u‖ ^ 4)) +
          |σ| * (2 / Real.pi) * (2 * Real.pi * K ^ 2 * ‖u‖ ^ 4) := by gcongr
    _ = _ := by ring

/-- Euler–Lagrange equivalence: $\mathcal{F}(u, \lambda) = 0$ iff
$\frac{4}{\pi}\mathcal{C}_\sigma[u] = \frac{4\omega}{\pi}\Lambda^{-1}u -
\frac{4c(\lambda)}{\pi}u$. -/
theorem travelingWaveMap_eq_zero_iff_eulerLagrange {s : ℝ} (hs : 3 / 2 < s) (ω σ : ℝ)
    (k : ℕ) (u : Xs s) (lam : ℝ) : travelingWaveMap hs ω σ k u lam = 0 ↔
      (4 / Real.pi) • ((cubicOpXs hs σ u : Xs s) : CircleSobolev s ℂ) =
        (4 * ω / Real.pi) • lambdaInvOp s (u : CircleSobolev s ℂ) +
          (-4 * waveSpeed ω σ k lam / Real.pi) • (u : CircleSobolev s ℂ) := by
  have hpi : (4 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have hrhs : (4 / Real.pi) • ((-waveSpeed ω σ k lam • u + ω • lambdaInvXs s u : Xs s) : Hs s) =
      (4 * ω / Real.pi) • lambdaInvOp s (u : Hs s) +
        (-4 * waveSpeed ω σ k lam / Real.pi) • (u : Hs s) := by
    simp only [Submodule.coe_add, Submodule.coe_smul, coe_lambdaInvXs, smul_add, smul_smul]
    rw [add_comm, show (4 / Real.pi) * ω = 4 * ω / Real.pi by ring,
      show (4 / Real.pi) * (-waveSpeed ω σ k lam) = -4 * waveSpeed ω σ k lam / Real.pi by ring]
  rw [travelingWaveMap_def, sub_eq_zero, ← hrhs]
  exact ⟨fun h ↦ congrArg (fun x : Xs s ↦ (4 / Real.pi) • (x : Hs s)) h.symm,
    fun h ↦ Subtype.ext (smul_right_injective (Hs s) hpi h).symm⟩

theorem eulerLagrange_iff_travelingWaveMap {s : ℝ} (hs : 3 / 2 < s) (ω σ a b : ℝ) (k : ℕ)
    (u : Xs s) (lam : ℝ) (ha : a = 4 * ω / Real.pi)
    (hb : b = -4 * waveSpeed ω σ k lam / Real.pi) :
    (4 / Real.pi) • ((cubicOpXs hs σ u : Xs s) : CircleSobolev s ℂ) =
        a • lambdaInvOp s (u : CircleSobolev s ℂ) + b • (u : CircleSobolev s ℂ) ↔
      travelingWaveMap hs ω σ k u lam = 0 := by
  subst ha hb; exact (travelingWaveMap_eq_zero_iff_eulerLagrange hs ω σ k u lam).symm

end

end Papers.arxiv_2609_23145
end
