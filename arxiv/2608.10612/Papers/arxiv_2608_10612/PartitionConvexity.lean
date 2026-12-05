module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2608_10612.PartitionIntegrals
public import Papers.arxiv_2608_10612.PartitionLowerBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Partition Integral Convexity and b-Derivative Identities (Lemma 6.2b)

Formalization of the convexity and `b`-derivative portion of Lemma 6.2b (`(6.17a)`–`(6.18)`) of
*Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612`, Section 6.1, lines 1988–2082) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».convexOn_C_Nkl`, `Papers.«arxiv-2608.10612».convexOn_D_Nkl`:
  convexity of `C_{Nkl}` and `D_{Nkl}` in `b` on `[0, ∞)` via Minkowski's inequality on `Lp`.
* `Papers.«arxiv-2608.10612».hasDerivAt_C_Nkl_pow`,
  `Papers.«arxiv-2608.10612».hasDerivAt_D_Nkl_pow`,
  `Papers.«arxiv-2608.10612».hasDerivAt_C_Nkl_pow_sub`,
  `Papers.«arxiv-2608.10612».hasDerivAt_D_Nkl_pow_sub`,
  `Papers.«arxiv-2608.10612».hasDerivAt_C_Nkl`, `Papers.«arxiv-2608.10612».hasDerivAt_D_Nkl`,
  `Papers.«arxiv-2608.10612».C_Nkl_pow_sub_one_mul_deriv_eq`: parametric `b`-differentiation
  `(6.18)`.
* `Papers.«arxiv-2608.10612».b_mul_inv_C_Nkl_deriv_eq`,
  `Papers.«arxiv-2608.10612».b_mul_inv_D_Nkl_deriv_eq`,
  `Papers.«arxiv-2608.10612».errata_6_17_exponent_counterexample`: repaired logarithmic
  `b`-derivative identities `(6.17a)`–`(6.17b)` with exponent `-(3 N / 2 - k)` and counterexample
  to the printed exponent `n + k`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 6.1, lines 1988–2082):
  - `(6.17a)`–`(6.18)` and convexity: `convexOn_C_Nkl` through
    `errata_6_17_exponent_counterexample`.

## Formalization notes

* Lemma 6.2b `(6.17a)`–`(6.17b)` (lines 1993, 1997) write exponent `n + k` instead of `-(n - k)`
  (`errata_6_17_exponent_counterexample`); see `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Lemma 6.2b: Convexity in `b` and `b`-Derivative Identities `(6.17a)`–`(6.18)` -/

private lemma convexOn_posPart_energy_rpow_inv {m : ℕ} {R : Set Space3} {W : Config3 m → ℝ}
    {M n p : ℝ}
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))))
    (hW_lb : ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))), -M ≤ W y)
    (hM : 0 ≤ M) (hn : 0 ≤ n) (hp1 : 1 ≤ p) (hR_pos : 0 < volume.real R) :
    ConvexOn ℝ (Ici 0) (fun b ↦
      (volume.real R ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
          posPart (1 - (b / n) * W y) ^ p) ^ p⁻¹) := by
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let μ : Measure (Config3 m) := volume.restrict S
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp1
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  let F : ℝ → Config3 m → ℝ := fun b y ↦ posPart (1 - (b / n) * W y)
  have hF_meas : ∀ b : ℝ, AEStronglyMeasurable (F b) μ := fun b ↦
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul (b / n)))).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hF_memLp : ∀ {b : ℝ}, 0 ≤ b → MemLp (F b) q μ := fun {b} hb ↦ by
    refine MemLp.of_bound (hF_meas b) (1 + (b / n) * M) ?_
    filter_upwards [hW_lb] with y hy
    have hbn : 0 ≤ b / n := div_nonneg hb hn
    have hmul : (b / n) * (-M) ≤ (b / n) * W y := mul_le_mul_of_nonneg_left hy hbn
    dsimp only [F]; rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact max_le (by linarith) (by positivity)
  have h_eq_eLp : ∀ {b : ℝ}, 0 ≤ b →
      (volume.real R ^ (-(m : ℝ)) * ∫ y, (F b y) ^ p ∂μ) ^ p⁻¹ =
        (volume.real R ^ (-(m : ℝ))) ^ p⁻¹ * (eLpNorm (F b) q μ).toReal := fun {b} hb ↦ by
    have heq := (hF_memLp hb).eLpNorm_eq_integral_rpow_norm hq0 hq_top
    rw [hq_toReal] at heq
    have hcongr : (∫ y, ‖F b y‖ ^ p ∂μ) = ∫ y, (F b y) ^ p ∂μ :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only [F]; rw [Real.norm_of_nonneg (posPart_nonneg _)])
    rw [hcongr] at heq
    have hint_nn : 0 ≤ ∫ y, (F b y) ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _
    rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _),
      Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) hint_nn]
  refine ⟨convex_Ici 0, fun b₁ hb₁ b₂ hb₂ α β hα hβ hαβ ↦ ?_⟩
  have hb_comb : 0 ≤ α * b₁ + β * b₂ := add_nonneg (mul_nonneg hα hb₁) (mul_nonneg hβ hb₂)
  change (volume.real R ^ (-(m : ℝ)) * ∫ y, (F (α * b₁ + β * b₂) y) ^ p ∂μ) ^ p⁻¹ ≤
    α * (volume.real R ^ (-(m : ℝ)) * ∫ y, (F b₁ y) ^ p ∂μ) ^ p⁻¹ +
      β * (volume.real R ^ (-(m : ℝ)) * ∫ y, (F b₂ y) ^ p ∂μ) ^ p⁻¹
  rw [h_eq_eLp hb_comb, h_eq_eLp hb₁, h_eq_eLp hb₂]
  have hpt : ∀ y : Config3 m, ‖F (α * b₁ + β * b₂) y‖ ≤ ‖(α • F b₁ + β • F b₂) y‖ := fun y ↦ by
    have hlin : 1 - ((α * b₁ + β * b₂) / n) * W y =
        α * (1 - (b₁ / n) * W y) + β * (1 - (b₂ / n) * W y) := by
      calc 1 - ((α * b₁ + β * b₂) / n) * W y
          = (α + β) - (α * (b₁ / n) + β * (b₂ / n)) * W y := by rw [hαβ, add_div, mul_div_assoc,
              mul_div_assoc]
        _ = α * (1 - (b₁ / n) * W y) + β * (1 - (b₂ / n) * W y) := by ring
    have hle : F (α * b₁ + β * b₂) y ≤ α * F b₁ y + β * F b₂ y := by
      dsimp only [F]; rw [hlin, posPart_def, posPart_def, posPart_def]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
        (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
    have hrhs_nn : 0 ≤ (α • F b₁ + β • F b₂) y :=
      add_nonneg (mul_nonneg hα (posPart_nonneg _)) (mul_nonneg hβ (posPart_nonneg _))
    rw [Real.norm_of_nonneg (posPart_nonneg _), Real.norm_of_nonneg hrhs_nn]
    exact hle
  have heLp_le : eLpNorm (F (α * b₁ + β * b₂)) q μ ≤
      ENNReal.ofReal α * eLpNorm (F b₁) q μ + ENNReal.ofReal β * eLpNorm (F b₂) q μ := by
    calc eLpNorm (F (α * b₁ + β * b₂)) q μ
        ≤ eLpNorm (α • F b₁ + β • F b₂) q μ := eLpNorm_mono (hF_meas _) hpt
      _ ≤ eLpNorm (α • F b₁) q μ + eLpNorm (β • F b₂) q μ := eLpNorm_add_le hq1
      _ = ENNReal.ofReal α * eLpNorm (F b₁) q μ + ENNReal.ofReal β * eLpNorm (F b₂) q μ := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hα,
            Real.eNorm_eq_ofReal hβ]
  have hne1 : ENNReal.ofReal α * eLpNorm (F b₁) q μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF_memLp hb₁).eLpNorm_lt_top.ne
  have hne2 : ENNReal.ofReal β * eLpNorm (F b₂) q μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF_memLp hb₂).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) heLp_le
  rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hβ] at htoReal
  have hfac_nn : 0 ≤ (volume.real R ^ (-(m : ℝ))) ^ p⁻¹ :=
    Real.rpow_nonneg (Real.rpow_nonneg hR_pos.le _) _
  nlinarith [mul_le_mul_of_nonneg_left htoReal hfac_nn]

/-- Almost-everywhere lower bound on `W_Nl_free K ε Φ` from a rescaled pair-potential bound `L`. -/
theorem wFree_bddBelow_ae_of_bound {Φ : ℝ → ℝ} {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ {ε' : ℝ}, 0 < ε' → ∀ (m : ℕ) (y : Config3 m), Function.Injective y →
      -((m : ℝ) * L) ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε'))
    (N l : ℕ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (R : Set Space3) :
    ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin (N - l) ↦ R))),
      -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y := by
  filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l))] with y hy
  rw [W_Nl_free_def]
  have h1 := mul_le_mul_of_nonneg_left (hL hε (N - l) y hy) hK
  have hNl : ((N - l : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N l
  nlinarith [mul_nonneg hK hL_nn]

/-- Almost-everywhere lower bound on `W_Nl_free K ε Φ` over `R ^ (N - l)` from
`HasMorreyPairPotential`. -/
theorem wFree_bddBelow_ae {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    (N l : ℕ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (R : Set Space3) :
    ∃ L ≥ 0, ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin (N - l) ↦ R))),
      -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y := by
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  refine ⟨L, hL_nn, wFree_bddBelow_ae_of_bound hL_nn (fun {ε'} hε' m y hy ↦ ?_) N l hK hε R⟩
  simpa only [neg_mul] using hL hε' m y hy

/-- Convexity of `b ↦ C_{Nkl}(b)` on `[0, ∞)` when `1 ≤ 3 N / 2 - k` (Lemma 6.2b). -/
theorem convexOn_C_Nkl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} {k K ε : ℝ} (hp : 1 ≤ 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    ConvexOn ℝ (Ici 0) (C_Nkl N k l K ε Φ R) := by
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  obtain ⟨L, hL_nn, hW_lb⟩ := wFree_bddBelow_ae hΦ N l hK hε R
  have hconv := convexOn_posPart_energy_rpow_inv
    (aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S)
    hW_lb (by positivity) (by positivity : 0 ≤ 3 * (N : ℝ) / 2) hp hR_pos
  exact hconv.congr fun b _ ↦ by rw [C_Nkl_def, C_Nkl_pow_def]

/-- Convexity of `b ↦ D_{Nkl}(x₀; b)` on `[0, ∞)` when `1 ≤ 3 N / 2 - k` (Lemma 6.2b). -/
theorem convexOn_D_Nkl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} {k K ε : ℝ} (hp : 1 ≤ 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (x₀ : Config3 l) :
    ConvexOn ℝ (Ici 0) (D_Nkl N k l K ε Φ R x₀) := by
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := N - l)
  have hconv := convexOn_posPart_energy_rpow_inv
    ((aestronglyMeasurable_wFree K ε hcont hε S).add
      (aestronglyMeasurable_wCross K ε hcont hε x₀ S))
    hW_lb hM_nn (by positivity : 0 ≤ 3 * (N : ℝ) / 2) hp hR_pos
  refine hconv.congr fun b _ ↦ ?_
  rw [D_Nkl_def, D_Nkl_pow_def]; dsimp only
  have hint : (∫ y : Config3 (N - l) in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
      posPart (1 - (b / (3 * (N : ℝ) / 2)) *
        ((W_Nl_free K ε Φ + W_Nl_cross K ε Φ x₀ : Config3 (N - l) → ℝ) y)) ^
        (3 * (N : ℝ) / 2 - k)) =
      ∫ y : Config3 (N - l) in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
        posPart (1 - (b / (3 * (N : ℝ) / 2)) * W_Nl_free K ε Φ y -
          (b / (3 * (N : ℝ) / 2)) * W_Nl_cross K ε Φ x₀ y) ^ (3 * (N : ℝ) / 2 - k) :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Pi.add_apply, mul_add, ← sub_sub])
  rw [hint]

/-- Derivative of `u ↦ (posPart u) ^ p` for `p > 1`. -/
theorem hasDerivAt_posPart_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ posPart u ^ p) (p * posPart t ^ (p - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [posPart_of_nonpos ht.le, Real.zero_rpow (by linarith), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    rw [posPart_of_nonpos hu.le, Real.zero_rpow (by linarith)]
  · rw [posPart_of_nonpos le_rfl, Real.zero_rpow (by linarith), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous fun h : ℝ ↦ |h| ^ (p - 1) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun h ↦ ?_) hlim
    rw [zero_add, posPart_of_nonpos le_rfl, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul]
    rcases le_or_gt h 0 with hh | hh
    · rw [posPart_of_nonpos hh, Real.zero_rpow (by linarith), mul_zero, norm_zero]
      exact Real.rpow_nonneg (abs_nonneg h) _
    · rw [posPart_of_nonneg hh.le, Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one h,
        ← Real.rpow_add hh, abs_of_pos hh]
      exact le_of_eq (congrArg (h ^ ·) (by ring))
  · rw [posPart_of_nonneg ht.le]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [posPart_of_nonneg hu.le]

private lemma posPart_rpow_sub_one_mul_eq {p b n w : ℝ} (hp : 1 < p) (hb : b ≠ 0) :
    posPart (1 - (b / n) * w) ^ (p - 1) * (-(1 / n) * w) =
      b⁻¹ * (posPart (1 - (b / n) * w) ^ p - posPart (1 - (b / n) * w) ^ (p - 1)) := by
  let u : ℝ := 1 - (b / n) * w
  have hu_sub : -(1 / n) * w = b⁻¹ * (u - 1) := by
    dsimp only [u]; field_simp [hb]; ring
  rw [hu_sub, ← mul_assoc, mul_comm (posPart u ^ (p - 1)) b⁻¹, mul_assoc]
  congr 1
  rcases le_or_gt u 0 with hu | hu
  · rw [posPart_of_nonpos hu, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
      zero_mul, sub_zero]
  · rw [posPart_of_nonneg hu.le, mul_sub, mul_one, ← Real.rpow_add_one hu.ne' (p - 1),
      sub_add_cancel]

private lemma hasDerivAt_posPart_energy_b {m : ℕ} {R : Set Space3} {W : Config3 m → ℝ}
    {M n p b : ℝ}
    (hW_meas : AEStronglyMeasurable W (volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))))
    (hW_lb : ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))), -M ≤ W y)
    (hM : 0 ≤ M) (hn : 0 < n) (hp : 1 < p) (hb : 0 < b) (hR_pos : 0 < volume.real R) :
    HasDerivAt
      (fun b' ↦ volume.real R ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R), posPart (1 - (b' / n) * W y) ^ p)
      (p * volume.real R ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
          posPart (1 - (b / n) * W y) ^ (p - 1) * (-(1 / n) * W y)) b := by
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let μ : Measure (Config3 m) := volume.restrict S
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let F : ℝ → Config3 m → ℝ := fun x y ↦ posPart (1 - (x / n) * W y) ^ p
  let F' : ℝ → Config3 m → ℝ :=
    fun x y ↦ p * posPart (1 - (x / n) * W y) ^ (p - 1) * (-(1 / n) * W y)
  let B_dom : ℝ := p * max ((1 + (2 * b / n) * M) ^ (p - 1) * (M / n)) (2 / b)
  have hs_nhds : Metric.ball b (b / 2) ∈ 𝓝 b := Metric.ball_mem_nhds b (half_pos hb)
  have hF_meas : ∀ᶠ x in 𝓝 b, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun x ↦
      (continuous_posPart_rpow (by linarith)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub (hW_meas.const_mul (x / n)))
  have hF_int : Integrable (F b) μ :=
    integrableOn_posPart_energy hW_meas hW_lb hM (div_nonneg hb.le hn.le) (by linarith) hR_pos
  have hF'_meas : AEStronglyMeasurable (F' b) μ :=
    (((continuous_posPart_rpow (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul (b / n)))).const_mul p).mul
      (hW_meas.const_mul (-(1 / n)))
  have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball b (b / 2), ‖F' x y‖ ≤ B_dom := by
    filter_upwards [hW_lb] with y hy x hx
    have hx_abs : |x - b| < b / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hx_ge : b / 2 ≤ x := by linarith [(abs_lt.mp hx_abs).1]
    have hx_le : x ≤ 2 * b := by linarith [(abs_lt.mp hx_abs).2]
    dsimp only [F', B_dom]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ p),
      Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rcases le_or_gt (W y) 0 with hW0 | hW0
    · have h_absW : ‖-(1 / n) * W y‖ ≤ M / n := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hn),
          abs_of_nonpos hW0]
        exact (mul_le_mul_of_nonneg_left (by linarith : -W y ≤ M) (by positivity)).trans_eq
          (by ring)
      have h_pos : posPart (1 - (x / n) * W y) ≤ 1 + (2 * b / n) * M := by
        have h1 : (x / n) * (-W y) ≤ (2 * b / n) * M :=
          mul_le_mul (div_le_div_of_nonneg_right hx_le hn.le) (by linarith)
            (by linarith) (by positivity)
        rw [posPart_def]; exact max_le (by linarith) (by positivity)
      exact (mul_le_mul (Real.rpow_le_rpow (posPart_nonneg _) h_pos (by linarith)) h_absW
        (norm_nonneg _) (by positivity)).trans (le_max_left _ _)
    · rcases le_or_gt 1 ((x / n) * W y) with h1 | h1
      · rw [posPart_of_nonpos (by linarith), Real.zero_rpow (by linarith), zero_mul]
        exact le_trans (by positivity : (0 : ℝ) ≤ 2 / b) (le_max_right _ _)
      · have hw_lt : (1 / n) * W y < 2 / b := by
          have hbx : (b / 2) * ((1 / n) * W y) ≤ (x / n) * W y := by
            calc (b / 2) * ((1 / n) * W y) ≤ x * ((1 / n) * W y) :=
                  mul_le_mul_of_nonneg_right hx_ge (by positivity)
              _ = (x / n) * W y := by ring
          exact ((lt_div_iff₀' (half_pos hb)).mpr
            (by linarith : (b / 2) * ((1 / n) * W y) < 1)).trans_eq (by field_simp [hb.ne'])
        have h_absW : ‖-(1 / n) * W y‖ ≤ 2 / b := by
          rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_pos (by positivity)]
          exact hw_lt.le
        have hx_pos : 0 < x := by linarith
        have h_xW_nn : 0 ≤ (x / n) * W y := by positivity
        have h_pos : posPart (1 - (x / n) * W y) ^ (p - 1) ≤ 1 :=
          Real.rpow_le_one (posPart_nonneg _)
            (by rw [posPart_def]; exact max_le (by linarith) zero_le_one)
            (by linarith)
        exact ((mul_le_mul h_pos h_absW (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)).trans (le_max_right _ _)
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball b (b / 2), HasDerivAt (F · y) (F' x y) x :=
    Eventually.of_forall fun y x _ ↦ by
      have hinner : HasDerivAt (fun x' : ℝ ↦ 1 - (x' / n) * W y) (-(1 / n) * W y) x := by
        have h1 := (hasDerivAt_const x (1 : ℝ)).sub
          (((hasDerivAt_id x).div_const n).mul_const (W y))
        exact h1.congr_deriv (by ring)
      exact (hasDerivAt_posPart_rpow hp _).comp x hinner
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound (integrable_const B_dom) h_diff).2.const_mul (volume.real R ^ (-(m : ℝ)))
  refine hd.congr_deriv ?_
  have heq : (∫ y, F' b y ∂μ) =
      p * ∫ y, posPart (1 - (b / n) * W y) ^ (p - 1) * (-(1 / n) * W y) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F']; ring
  rw [heq]; ring

/-- Parametric `b`-derivative `(6.18)` of `C_{Nkl}^{n-k}` in integral form (`b > 0`). -/
theorem hasDerivAt_C_Nkl_pow {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (C_Nkl_pow N k l K ε Φ R)
      ((n - k) * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) *
            (-(1 / n) * W_Nl_free K ε Φ y)) b := by
  intro n
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  obtain ⟨L, hL_nn, hW_lb⟩ := wFree_bddBelow_ae hΦ N l hK hε R
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hd := hasDerivAt_posPart_energy_b
    (aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S)
    hW_lb (by positivity) hn_pos hp hb hR_pos
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦ by rw [C_Nkl_pow_def])

/-- Parametric `b`-derivative `(6.18)` of `D_{Nkl}^{n-k}` in integral form (`b > 0`). -/
theorem hasDerivAt_D_Nkl_pow {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (x₀ : Config3 l) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (D_Nkl_pow N k l K ε Φ R x₀)
      ((n - k) * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^
            (n - k - 1) *
            (-(1 / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y))) b := by
  intro n
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := N - l)
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hd := hasDerivAt_posPart_energy_b
    ((aestronglyMeasurable_wFree K ε hcont hε S).add
      (aestronglyMeasurable_wCross K ε hcont hε x₀ S))
    hW_lb hM_nn hn_pos hp hb hR_pos
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦ ?_)).congr_deriv ?_
  · rw [D_Nkl_pow_def]; dsimp only; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Pi.add_apply, mul_add, ← sub_sub]
  · congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Pi.add_apply, mul_add, ← sub_sub]

/-- Difference-identity form of `hasDerivAt_C_Nkl_pow` (`(6.18)` second display). -/
theorem hasDerivAt_C_Nkl_pow_sub {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (C_Nkl_pow N k l K ε Φ R)
      ((n - k) * b⁻¹ * (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b)) b := by
  intro n
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  obtain ⟨L, hL_nn, hW_lb⟩ := wFree_bddBelow_ae hΦ N l hK hε R
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hW_meas := aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S
  have hint1 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
    (div_nonneg hb.le hn_pos.le) (p := n - k) (by dsimp only [n]; linarith) hR_pos
  have hint2 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
    (div_nonneg hb.le hn_pos.le) (p := n - k - 1) (by dsimp only [n]; linarith) hR_pos
  refine (hasDerivAt_C_Nkl_pow hΦ hN hp hK hε hb hR_pos).congr_deriv ?_
  simp_rw [posPart_rpow_sub_one_mul_eq hp hb.ne', integral_const_mul]
  rw [integral_sub hint1 hint2, C_Nkl_pow_def, C_Nkl_pow_def]
  dsimp only; dsimp only [n]
  rw [show 3 * (N : ℝ) / 2 - (k + 1) = 3 * (N : ℝ) / 2 - k - 1 by ring]; ring

/-- Difference-identity form of `hasDerivAt_D_Nkl_pow` (`(6.18)` second display for `D_{Nkl}`). -/
theorem hasDerivAt_D_Nkl_pow_sub {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (x₀ : Config3 l) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (D_Nkl_pow N k l K ε Φ R x₀)
      ((n - k) * b⁻¹ *
        (D_Nkl_pow N k l K ε Φ R x₀ b - D_Nkl_pow N (k + 1) l K ε Φ R x₀ b)) b := by
  intro n
  let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := N - l)
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hW_meas := (aestronglyMeasurable_wFree K ε hcont hε S).add
    (aestronglyMeasurable_wCross K ε hcont hε x₀ S)
  have hint1 : IntegrableOn (fun y ↦
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k)) S :=
    (integrableOn_posPart_energy hW_meas hW_lb hM_nn
      (div_nonneg hb.le hn_pos.le) (p := n - k) (by dsimp only [n]; linarith) hR_pos).congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [Pi.add_apply, mul_add, sub_sub])
  have hint2 : IntegrableOn (fun y ↦
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^
        (n - k - 1)) S :=
    (integrableOn_posPart_energy hW_meas hW_lb hM_nn
      (div_nonneg hb.le hn_pos.le) (p := n - k - 1) (by dsimp only [n]; linarith) hR_pos).congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [Pi.add_apply, mul_add, ← sub_sub])
  refine (hasDerivAt_D_Nkl_pow hΦ hN hp hK hε hb hR_pos x₀).congr_deriv ?_
  have hpt : ∀ y : Config3 (N - l),
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k - 1) *
        (-(1 / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)) =
      b⁻¹ * (posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^
          (n - k) -
        posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^
          (n - k - 1)) := fun y ↦ by
    have h := posPart_rpow_sub_one_mul_eq (w := W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)
      (n := n) hp hb.ne'
    simpa only [mul_add, sub_sub] using h
  dsimp only [n] at hpt ⊢
  simp_rw [hpt, integral_const_mul]
  rw [integral_sub hint1 hint2, D_Nkl_pow_def, D_Nkl_pow_def]
  dsimp only; dsimp only [n]
  rw [show 3 * (N : ℝ) / 2 - (k + 1) = 3 * (N : ℝ) / 2 - k - 1 by ring]; ring

/-- Positivity equivalence between `C_{Nkl}` and `C_{Nkl}^{3N/2 - k}`. -/
theorem c_nkl_pos_iff_pow_pos {N l : ℕ} {k K ε b : ℝ} {Φ : ℝ → ℝ} {R : Set Space3}
    (hp : 0 < 3 * (N : ℝ) / 2 - k) :
    0 < C_Nkl N k l K ε Φ R b ↔ 0 < C_Nkl_pow N k l K ε Φ R b := by
  rw [C_Nkl_def]
  refine ⟨fun h ↦ lt_of_le_of_ne (C_Nkl_pow_nonneg N k l K ε Φ R b) fun h0 ↦ ?_,
    fun h ↦ Real.rpow_pos_of_pos h _⟩
  rw [← h0, Real.zero_rpow (inv_pos.mpr hp).ne'] at h
  exact h.false

private lemma d_nkl_pos_iff_pow_pos {N l : ℕ} {k K ε b : ℝ} {Φ : ℝ → ℝ} {R : Set Space3}
    {x₀ : Config3 l} (hp : 0 < 3 * (N : ℝ) / 2 - k) :
    0 < D_Nkl N k l K ε Φ R x₀ b ↔ 0 < D_Nkl_pow N k l K ε Φ R x₀ b := by
  rw [D_Nkl_def]
  refine ⟨fun h ↦ lt_of_le_of_ne (D_Nkl_pow_nonneg N k l K ε Φ R x₀ b) fun h0 ↦ ?_,
    fun h ↦ Real.rpow_pos_of_pos h _⟩
  rw [← h0, Real.zero_rpow (inv_pos.mpr hp).ne'] at h
  exact h.false

/-- Differentiability of `C_{Nkl}` in `b > 0` when `0 < C_{Nkl}` and `1 < 3 N / 2 - k`. -/
theorem hasDerivAt_C_Nkl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hC_pos : 0 < C_Nkl N k l K ε Φ R b) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (C_Nkl N k l K ε Φ R)
      (b⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k)) *
        (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b)) b := by
  intro n
  have hp0 : 0 < n - k := by dsimp only [n]; linarith
  have hpow_pos : 0 < C_Nkl_pow N k l K ε Φ R b := (c_nkl_pos_iff_pow_pos hp0).mp hC_pos
  have hd := (hasDerivAt_C_Nkl_pow_sub hΦ hN hp hK hε hb hR_pos).rpow_const (p := (n - k)⁻¹)
    (Or.inl hpow_pos.ne')
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦ (C_Nkl_def ..).symm)).congr_deriv
    ?_
  have hp_ne : 3 * (N : ℝ) / 2 - k ≠ 0 := by linarith
  have hrpow_eq : (C_Nkl_pow N k l K ε Φ R b) ^ ((n - k)⁻¹ - 1) =
      (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k)) := by
    rw [C_Nkl_def, ← Real.rpow_mul hpow_pos.le]
    congr 1; dsimp only [n]
    rw [mul_sub, mul_one, inv_mul_cancel₀ hp_ne]
  rw [hrpow_eq]; dsimp only [n]
  rw [show (3 * (N : ℝ) / 2 - k) * b⁻¹ *
      (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b) *
      (3 * (N : ℝ) / 2 - k)⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (3 * (N : ℝ) / 2 - k)) =
      ((3 * (N : ℝ) / 2 - k) * (3 * (N : ℝ) / 2 - k)⁻¹) *
        (b⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (3 * (N : ℝ) / 2 - k)) *
          (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b)) by ring,
    mul_inv_cancel₀ hp_ne, one_mul]

/-- Differentiability of `D_{Nkl}` in `b > 0` when `0 < D_{Nkl}` and `1 < 3 N / 2 - k`. -/
theorem hasDerivAt_D_Nkl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {x₀ : Config3 l} (hD_pos : 0 < D_Nkl N k l K ε Φ R x₀ b) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (D_Nkl N k l K ε Φ R x₀)
      (b⁻¹ * (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (n - k)) *
        (D_Nkl_pow N k l K ε Φ R x₀ b - D_Nkl_pow N (k + 1) l K ε Φ R x₀ b)) b := by
  intro n
  have hp0 : 0 < n - k := by dsimp only [n]; linarith
  have hpow_pos : 0 < D_Nkl_pow N k l K ε Φ R x₀ b := (d_nkl_pos_iff_pow_pos hp0).mp hD_pos
  have hd := (hasDerivAt_D_Nkl_pow_sub hΦ hN hp hK hε hb hR_pos x₀).rpow_const (p := (n - k)⁻¹)
    (Or.inl hpow_pos.ne')
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦ (D_Nkl_def ..).symm)).congr_deriv
    ?_
  have hp_ne : 3 * (N : ℝ) / 2 - k ≠ 0 := by linarith
  have hrpow_eq : (D_Nkl_pow N k l K ε Φ R x₀ b) ^ ((n - k)⁻¹ - 1) =
      (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (n - k)) := by
    rw [D_Nkl_def, ← Real.rpow_mul hpow_pos.le]
    congr 1; dsimp only [n]
    rw [mul_sub, mul_one, inv_mul_cancel₀ hp_ne]
  rw [hrpow_eq]; dsimp only [n]
  rw [show (3 * (N : ℝ) / 2 - k) * b⁻¹ *
      (D_Nkl_pow N k l K ε Φ R x₀ b - D_Nkl_pow N (k + 1) l K ε Φ R x₀ b) *
      (3 * (N : ℝ) / 2 - k)⁻¹ * (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (3 * (N : ℝ) / 2 - k)) =
      ((3 * (N : ℝ) / 2 - k) * (3 * (N : ℝ) / 2 - k)⁻¹) *
        (b⁻¹ * (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (3 * (N : ℝ) / 2 - k)) *
          (D_Nkl_pow N k l K ε Φ R x₀ b - D_Nkl_pow N (k + 1) l K ε Φ R x₀ b)) by ring,
    mul_inv_cancel₀ hp_ne, one_mul]

/-- Exact `(6.18)` identity for `C_{Nkl}^{n-k-1} * ∂_b C_{Nkl}`. -/
theorem C_Nkl_pow_sub_one_mul_deriv_eq {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hC_pos : 0 < C_Nkl N k l K ε Φ R b) :
    let n := 3 * (N : ℝ) / 2
    (C_Nkl N k l K ε Φ R b) ^ (n - k - 1) * deriv (C_Nkl N k l K ε Φ R) b =
      volume.real R ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) *
            (-(1 / n) * W_Nl_free K ε Φ y) := by
  intro n
  have hd_pow1 := (hasDerivAt_C_Nkl_pow (l := l) hΦ hN hp hK hε hb hR_pos).deriv
  have hd_pow2 := (hasDerivAt_C_Nkl_pow_sub (l := l) hΦ hN hp hK hε hb hR_pos).deriv
  have heq_pow := hd_pow1.symm.trans hd_pow2
  have hd_C := (hasDerivAt_C_Nkl hΦ hN hp hK hε hb hR_pos hC_pos).deriv
  rw [hd_C]
  have hcancel : (C_Nkl N k l K ε Φ R b) ^ (n - k - 1) *
      (b⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k)) *
        (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b)) =
      b⁻¹ * (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b) := by
    calc (C_Nkl N k l K ε Φ R b) ^ (n - k - 1) *
          (b⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k)) *
            (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b))
        = ((C_Nkl N k l K ε Φ R b) ^ (n - k - 1) *
            (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k))) *
            (b⁻¹ * (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b)) := by ring
      _ = b⁻¹ * (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b) := by
          rw [← Real.rpow_add hC_pos, show n - k - 1 + (1 - (n - k)) = 0 by ring, Real.rpow_zero,
            one_mul]
  rw [hcancel]
  have hnk_ne : 3 * (N : ℝ) / 2 - k ≠ 0 := by linarith
  dsimp only [n]
  rw [mul_assoc, mul_assoc] at heq_pow
  exact (mul_left_cancel₀ hnk_ne heq_pow).symm

/-- Repaired logarithmic `b`-derivative identity `(6.17b)` of Lemma 6.2b for `C_{Nkl}` with exact
exponent `-(3 N / 2 - k)`. -/
theorem b_mul_inv_C_Nkl_deriv_eq {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hC_pos : 0 < C_Nkl N k l K ε Φ R b) :
    b * (C_Nkl N k l K ε Φ R b)⁻¹ * deriv (C_Nkl N k l K ε Φ R) b =
      1 - (C_Nkl N k l K ε Φ R b) ^ (-(3 * (N : ℝ) / 2 - k)) *
        C_Nkl_pow N (k + 1) l K ε Φ R b := by
  let n : ℝ := 3 * (N : ℝ) / 2
  have hp0 : 0 < n - k := by dsimp only [n]; linarith
  have hpow_pos : 0 < C_Nkl_pow N k l K ε Φ R b := (c_nkl_pos_iff_pow_pos hp0).mp hC_pos
  have hd_C := (hasDerivAt_C_Nkl hΦ hN hp hK hε hb hR_pos hC_pos).deriv
  rw [hd_C]
  have hrpow_inv : (C_Nkl N k l K ε Φ R b)⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k)) =
      (C_Nkl N k l K ε Φ R b) ^ (-(n - k)) := by
    rw [← Real.rpow_neg_one (C_Nkl N k l K ε Φ R b), ← Real.rpow_add hC_pos]
    congr 1; ring
  have hrpow_self : (C_Nkl N k l K ε Φ R b) ^ (-(n - k)) * C_Nkl_pow N k l K ε Φ R b = 1 := by
    rw [C_Nkl_def, ← Real.rpow_mul hpow_pos.le,
      show (3 * (N : ℝ) / 2 - k)⁻¹ * -(n - k) = -1 by
        dsimp only [n]; rw [mul_neg, inv_mul_cancel₀ (by linarith)],
      Real.rpow_neg_one, inv_mul_cancel₀ hpow_pos.ne']
  calc b * (C_Nkl N k l K ε Φ R b)⁻¹ *
        (b⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k)) *
          (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b))
      = (b * b⁻¹) * ((C_Nkl N k l K ε Φ R b)⁻¹ * (C_Nkl N k l K ε Φ R b) ^ (1 - (n - k))) *
          (C_Nkl_pow N k l K ε Φ R b - C_Nkl_pow N (k + 1) l K ε Φ R b) := by ring
    _ = 1 - (C_Nkl N k l K ε Φ R b) ^ (-(n - k)) * C_Nkl_pow N (k + 1) l K ε Φ R b := by
        rw [mul_inv_cancel₀ hb.ne', one_mul, hrpow_inv, mul_sub, hrpow_self]

/-- Repaired logarithmic `b`-derivative identity `(6.17a)` of Lemma 6.2b for `D_{Nkl}` with exact
exponent `-(3 N / 2 - k)`. -/
theorem b_mul_inv_D_Nkl_deriv_eq {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {x₀ : Config3 l} (hD_pos : 0 < D_Nkl N k l K ε Φ R x₀ b) :
    b * (D_Nkl N k l K ε Φ R x₀ b)⁻¹ * deriv (D_Nkl N k l K ε Φ R x₀) b =
      1 - (D_Nkl N k l K ε Φ R x₀ b) ^ (-(3 * (N : ℝ) / 2 - k)) *
        D_Nkl_pow N (k + 1) l K ε Φ R x₀ b := by
  let n : ℝ := 3 * (N : ℝ) / 2
  have hp0 : 0 < n - k := by dsimp only [n]; linarith
  have hpow_pos : 0 < D_Nkl_pow N k l K ε Φ R x₀ b := (d_nkl_pos_iff_pow_pos hp0).mp hD_pos
  have hd_D := (hasDerivAt_D_Nkl hΦ hN hp hK hε hb hR_pos hD_pos).deriv
  rw [hd_D]
  have hrpow_inv : (D_Nkl N k l K ε Φ R x₀ b)⁻¹ * (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (n - k)) =
      (D_Nkl N k l K ε Φ R x₀ b) ^ (-(n - k)) := by
    rw [← Real.rpow_neg_one (D_Nkl N k l K ε Φ R x₀ b), ← Real.rpow_add hD_pos]
    congr 1; ring
  have hrpow_self : (D_Nkl N k l K ε Φ R x₀ b) ^ (-(n - k)) * D_Nkl_pow N k l K ε Φ R x₀ b = 1 := by
    rw [D_Nkl_def, ← Real.rpow_mul hpow_pos.le,
      show (3 * (N : ℝ) / 2 - k)⁻¹ * -(n - k) = -1 by
        dsimp only [n]; rw [mul_neg, inv_mul_cancel₀ (by linarith)],
      Real.rpow_neg_one, inv_mul_cancel₀ hpow_pos.ne']
  calc b * (D_Nkl N k l K ε Φ R x₀ b)⁻¹ *
        (b⁻¹ * (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (n - k)) *
          (D_Nkl_pow N k l K ε Φ R x₀ b - D_Nkl_pow N (k + 1) l K ε Φ R x₀ b))
      = (b * b⁻¹) * ((D_Nkl N k l K ε Φ R x₀ b)⁻¹ * (D_Nkl N k l K ε Φ R x₀ b) ^ (1 - (n - k))) *
          (D_Nkl_pow N k l K ε Φ R x₀ b - D_Nkl_pow N (k + 1) l K ε Φ R x₀ b) := by ring
    _ = 1 - (D_Nkl N k l K ε Φ R x₀ b) ^ (-(n - k)) * D_Nkl_pow N (k + 1) l K ε Φ R x₀ b := by
        rw [mul_inv_cancel₀ hb.ne', one_mul, hrpow_inv, mul_sub, hrpow_self]

/-- Counterexample showing that the printed positive exponent `n + k` in `(6.17a)`–`(6.17b)` fails
on `Φ(r) = r^(-4)` (`N = 2`, `n = 3`, `k = 0`, `l = 0`, `K = 1`, `ε = 1`, `b = 1`,
`R = ball 0 2`), where `b * C⁻¹ * ∂_b C < 0 < 1 - C^(n + k) * C_{k+1}^{n-k-1}`. -/
theorem errata_6_17_exponent_counterexample :
    let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
    let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
    let R : Set Space3 := Metric.ball (0 : Space3) 2
    HasMorreyPairPotential Φ Φ' (7 / 2) 4 ∧
      0 < C_Nkl 2 0 0 1 1 Φ R 1 ∧
      1 * (C_Nkl 2 0 0 1 1 Φ R 1)⁻¹ * deriv (C_Nkl 2 0 0 1 1 Φ R) 1 < 0 ∧
      0 < 1 - (C_Nkl 2 0 0 1 1 Φ R 1) ^ (3 * (2 : ℝ) / 2 + 0) * C_Nkl_pow 2 (0 + 1) 0 1 1 Φ R 1 ∧
      1 * (D_Nkl 2 0 0 1 1 Φ R Fin.elim0 1)⁻¹ * deriv (D_Nkl 2 0 0 1 1 Φ R Fin.elim0) 1 < 0 ∧
      0 < 1 - (D_Nkl 2 0 0 1 1 Φ R Fin.elim0 1) ^ (3 * (2 : ℝ) / 2 + 0) *
        D_Nkl_pow 2 (0 + 1) 0 1 1 Φ R Fin.elim0 1 := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  let R : Set Space3 := Metric.ball (0 : Space3) 2
  have hΦ : HasMorreyPairPotential Φ Φ' (7 / 2) 4 := by
    simpa only [Φ, Φ', show (7 / 2 : ℝ) = (3 + 4) / 2 by norm_num,
      show (fun r : ℝ ↦ -4 * r ^ (-5 : ℝ)) = fun r ↦ -(4 : ℝ) * r ^ (-(4 : ℝ) - 1) by
        ext r; norm_num] using hasMorreyPairPotential_rpow_neg (σ := 4) (by norm_num)
  have hR_pos : 0 < volume.real R := volume_real_ball_pos (by norm_num) 0
  let S : Set (Config3 2) := Set.pi Set.univ (fun _ : Fin 2 ↦ R)
  have h_fin_S := fact_volume_pi_lt_top 2 hR_pos
  let e1 : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  let c0 : Space3 := -(3 / 2 : ℝ) • e1
  let c1 : Space3 := (3 / 2 : ℝ) • e1
  let U : Set (Config3 2) := Set.pi Set.univ fun i : Fin 2 ↦
    if i = 0 then Metric.ball c0 (1 / 4) else Metric.ball c1 (1 / 4)
  have hc0 : ‖c0‖ = 3 / 2 := by simp [c0, norm_smul, he1]
  have hc1 : ‖c1‖ = 3 / 2 := by simp [c1, norm_smul, he1]
  have hU_sub : U ⊆ S := fun y hy i _ ↦ by
    have hbd (a b : Space3) (hab : ‖a - b‖ < 1 / 4) (hb : ‖b‖ = 3 / 2) : ‖a‖ < 2 := by
      have hna := norm_add_le (a - b) b; rw [sub_add_cancel] at hna; linarith
    have hyi := hy i (mem_univ i); fin_cases i
    · simpa [R, Metric.mem_ball] using hbd (y 0) c0
        (by simpa [U, Metric.mem_ball, dist_eq_norm] using hyi) hc0
    · simpa [R, Metric.mem_ball] using hbd (y 1) c1
        (by simpa [U, Metric.mem_ball, dist_eq_norm] using hyi) hc1
  have hU_meas : MeasurableSet U :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_ball
  have hU_pos : 0 < volume.real U := by
    rw [Measure.real_def, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.reduceEq, ENNReal.toReal_mul, ← Measure.real_def]
    exact mul_pos (volume_real_ball_pos (by norm_num) c0) (volume_real_ball_pos (by norm_num) c1)
  let t_fn : Config3 2 → ℝ :=
    fun y ↦ posPart (1 - (1 / (3 * ((2 : ℕ) : ℝ) / 2)) * W_Nl_free 1 1 Φ y)
  have ht_U : ∀ y ∈ U, (1 / 2 : ℝ) ≤ t_fn y ∧ t_fn y ≤ 383 / 384 := fun y hy ↦ by
    have h0 : ‖y 0 - c0‖ < 1 / 4 := by simpa [U, dist_eq_norm] using hy 0 (mem_univ 0)
    have h1 : ‖y 1 - c1‖ < 1 / 4 := by simpa [U, dist_eq_norm] using hy 1 (mem_univ 1)
    have h3 : ‖c1 - c0‖ = 3 := by
      dsimp only [c0, c1]; rw [neg_smul, sub_neg_eq_add, ← add_smul, norm_smul, he1]; norm_num
    have htri1 : ‖c1 - c0‖ ≤ ‖y 1 - c1‖ + ‖y 0 - y 1‖ + ‖y 0 - c0‖ :=
      calc ‖c1 - c0‖ = ‖(c1 - y 1) + (y 1 - y 0) + (y 0 - c0)‖ := congrArg norm (by abel)
        _ ≤ ‖(c1 - y 1) + (y 1 - y 0)‖ + ‖y 0 - c0‖ := norm_add_le _ _
        _ ≤ ‖y 1 - c1‖ + ‖y 0 - y 1‖ + ‖y 0 - c0‖ := by
          gcongr
          exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (y 1) (y 0), norm_sub_rev])
    have hy0 : ‖y 0‖ < 2 := by simpa [S, R, Metric.mem_ball] using hU_sub hy 0 (mem_univ 0)
    have hy1 : ‖y 1‖ < 2 := by simpa [S, R, Metric.mem_ball] using hU_sub hy 1 (mem_univ 1)
    have hd_ge : (5 / 2 : ℝ) ≤ ‖y 0 - y 1‖ := by linarith
    have hd_le : ‖y 0 - y 1‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith)
    have hW_le : W_Nl_free 1 1 Φ y ≤ 2 * (5 / 2 : ℝ) ^ (-4 : ℝ) := by
      rw [wFree_fin_two_eq, div_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hd_ge
        (by norm_num)) (by norm_num)
    have hW_ge : 2 * (4 : ℝ) ^ (-4 : ℝ) ≤ W_Nl_free 1 1 Φ y := by
      rw [wFree_fin_two_eq, div_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hd_le
        (by norm_num)) (by norm_num)
    have hval1 : (5 / 2 : ℝ) ^ (-4 : ℝ) = 16 / 625 := by norm_num
    have hval2 : (4 : ℝ) ^ (-4 : ℝ) = 1 / 256 := by norm_num
    rw [hval1] at hW_le; rw [hval2] at hW_ge
    have hc_eq : (1 : ℝ) / (3 * ((2 : ℕ) : ℝ) / 2) = 1 / 3 := by norm_num
    dsimp only [t_fn]; rw [hc_eq, posPart_of_nonneg (by linarith)]
    constructor <;> linarith
  have hW_meas := aestronglyMeasurable_wFree 1 1 (hasMorreyPairPotential_continuousOn hΦ) one_pos S
  have hW_nn : ∀ᵐ y ∂(volume.restrict S), -(0 : ℝ) ≤ W_Nl_free 1 1 Φ y :=
    Eventually.of_forall fun y ↦ by rw [neg_zero, wFree_fin_two_eq]; dsimp only [Φ]; positivity
  have hint3 := integrableOn_posPart_energy hW_meas hW_nn le_rfl
    (c := 1 / (3 * ((2 : ℕ) : ℝ) / 2)) (by norm_num)
    (p := 3 * ((2 : ℕ) : ℝ) / 2 - 0) (by norm_num) hR_pos
  have hint2 := integrableOn_posPart_energy hW_meas hW_nn le_rfl
    (c := 1 / (3 * ((2 : ℕ) : ℝ) / 2)) (by norm_num)
    (p := 3 * ((2 : ℕ) : ℝ) / 2 - 1) (by norm_num) hR_pos
  have hC0_pos : 0 < C_Nkl_pow 2 0 0 1 1 Φ R 1 := by
    rw [C_Nkl_pow_def]; simp only [Nat.sub_zero]
    have hint_pos := setIntegral_pos_of_open_sub hU_sub hU_meas hU_pos
      (fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _) hint3 (c := (1 / 2 : ℝ) ^ (3 : ℝ))
      (by positivity) fun y hy ↦ by
        rw [show 3 * ((2 : ℕ) : ℝ) / 2 - 0 = 3 by norm_num]
        exact Real.rpow_le_rpow (by norm_num) (ht_U y hy).1 (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos hR_pos _) hint_pos
  have hC_pos : 0 < C_Nkl 2 0 0 1 1 Φ R 1 :=
    (c_nkl_pos_iff_pow_pos (by norm_num)).mpr hC0_pos
  have hdiff_pos : 0 < C_Nkl_pow 2 1 0 1 1 Φ R 1 - C_Nkl_pow 2 0 0 1 1 Φ R 1 := by
    rw [C_Nkl_pow_def, C_Nkl_pow_def, ← mul_sub, ← integral_sub hint2 hint3]
    simp only [Nat.sub_zero]
    have hsub_nn : ∀ y, 0 ≤ t_fn y ^ (3 * ((2 : ℕ) : ℝ) / 2 - 1) -
        t_fn y ^ (3 * ((2 : ℕ) : ℝ) / 2 - 0) := fun y ↦ by
      have ht0 : 0 ≤ t_fn y := posPart_nonneg _
      have ht1 : t_fn y ≤ 1 := by
        dsimp only [t_fn]; rw [posPart_def]
        exact max_le (by
          have : 0 ≤ W_Nl_free 1 1 Φ y := by rw [wFree_fin_two_eq]; dsimp only [Φ]; positivity
          linarith) zero_le_one
      rw [show 3 * ((2 : ℕ) : ℝ) / 2 - 1 = (2 : ℝ) by norm_num,
        show 3 * ((2 : ℕ) : ℝ) / 2 - 0 = (3 : ℝ) by norm_num]
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · rw [← h0]; norm_num
      · exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge hpos ht1 (by norm_num))
    have hint_pos := setIntegral_pos_of_open_sub hU_sub hU_meas hU_pos hsub_nn (hint2.sub hint3)
      (c := (1 / 4 : ℝ) * (1 / 384)) (by norm_num) fun y hy ↦ by
        obtain ⟨hge, hle⟩ := ht_U y hy
        rw [show 3 * ((2 : ℕ) : ℝ) / 2 - 1 = ((2 : ℕ) : ℝ) by norm_num,
          show 3 * ((2 : ℕ) : ℝ) / 2 - 0 = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        nlinarith
    exact mul_pos (Real.rpow_pos_of_pos hR_pos _) hint_pos
  have hC1_le : C_Nkl_pow 2 1 0 1 1 Φ R 1 ≤ (383 / 384 : ℝ) ^ (2 : ℝ) := by
    rw [C_Nkl_pow_def]; simp only [Nat.sub_zero]
    have hae : ∀ᵐ y ∂(volume.restrict S),
        t_fn y ^ (3 * ((2 : ℕ) : ℝ) / 2 - 1) ≤ (383 / 384 : ℝ) ^ (2 : ℝ) := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball),
        ae_restrict_of_ae (ae_injective_config3 2)] with y hy hy_inj
      have hy0 : ‖y 0‖ < 2 := by simpa [S, R, Metric.mem_ball] using hy 0 (mem_univ 0)
      have hy1 : ‖y 1‖ < 2 := by simpa [S, R, Metric.mem_ball] using hy 1 (mem_univ 1)
      have hpos : 0 < ‖y 0 - y 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ Fin.zero_ne_one (hy_inj h))
      have hΦ_ge : (4 : ℝ) ^ (-4 : ℝ) ≤ Φ ‖y 0 - y 1‖ :=
        Real.rpow_le_rpow_of_nonpos hpos ((norm_sub_le _ _).trans (by linarith)) (by norm_num)
      have hW_ge : (1 / 128 : ℝ) ≤ W_Nl_free 1 1 Φ y := by
        rw [wFree_fin_two_eq, div_one, mul_one]
        have h4 : (4 : ℝ) ^ (-4 : ℝ) = 1 / 256 := by norm_num
        rw [h4] at hΦ_ge; linarith
      have ht_le : t_fn y ≤ 383 / 384 := by
        dsimp only [t_fn]; rw [posPart_def, show (1 : ℝ) / (3 * ((2 : ℕ) : ℝ) / 2) = 1 / 3 by
          norm_num]
        exact max_le (by linarith) (by norm_num)
      rw [show 3 * ((2 : ℕ) : ℝ) / 2 - 1 = (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow (posPart_nonneg _) ht_le (by norm_num)
    have hint_le := (integral_mono_ae hint2 (integrable_const _) hae).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
    calc volume.real R ^ (-((2 : ℕ) : ℝ)) * ∫ y in S, _
        ≤ volume.real R ^ (-((2 : ℕ) : ℝ)) * (volume.real S * (383 / 384 : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)
      _ = (383 / 384 : ℝ) ^ (2 : ℝ) := by
          rw [volume_real_pi_config3, ← mul_assoc, ← Real.rpow_natCast (volume.real R) 2,
            ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hC1_lt1 : C_Nkl_pow 2 (0 + 1) 0 1 1 Φ R 1 < 1 := by
    rw [zero_add]; exact hC1_le.trans_lt (by norm_num)
  have hC0_lt1 : C_Nkl_pow 2 0 0 1 1 Φ R 1 < 1 := by
    linarith [hdiff_pos, show C_Nkl_pow 2 1 0 1 1 Φ R 1 < 1 by simpa using hC1_lt1]
  have hlhs_neg : 1 * (C_Nkl 2 0 0 1 1 Φ R 1)⁻¹ * deriv (C_Nkl 2 0 0 1 1 Φ R) 1 < 0 := by
    rw [b_mul_inv_C_Nkl_deriv_eq hΦ (by omega) (by norm_num) zero_le_one one_pos one_pos hR_pos
      hC_pos, zero_add]
    have hpow_inv : (C_Nkl 2 0 0 1 1 Φ R 1) ^ (-(3 * ((2 : ℕ) : ℝ) / 2 - 0)) =
        (C_Nkl_pow 2 0 0 1 1 Φ R 1)⁻¹ := by
      rw [C_Nkl_def, ← Real.rpow_mul hC0_pos.le,
        show (3 * ((2 : ℕ) : ℝ) / 2 - 0)⁻¹ * -(3 * ((2 : ℕ) : ℝ) / 2 - 0) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [hpow_inv]
    have hgt1 : 1 < (C_Nkl_pow 2 0 0 1 1 Φ R 1)⁻¹ * C_Nkl_pow 2 1 0 1 1 Φ R 1 := by
      rw [inv_mul_eq_div, one_lt_div hC0_pos]; linarith
    linarith
  have hrhs_pos : 0 < 1 - (C_Nkl 2 0 0 1 1 Φ R 1) ^ (3 * (2 : ℝ) / 2 + 0) *
      C_Nkl_pow 2 (0 + 1) 0 1 1 Φ R 1 := by
    have hpow3 : (C_Nkl 2 0 0 1 1 Φ R 1) ^ (3 * (2 : ℝ) / 2 + 0) =
        C_Nkl_pow 2 0 0 1 1 Φ R 1 := by
      rw [C_Nkl_def, ← Real.rpow_mul hC0_pos.le]
      have : (3 * ((2 : ℕ) : ℝ) / 2 - 0)⁻¹ * (3 * (2 : ℝ) / 2 + 0) = 1 := by norm_num
      rw [this, Real.rpow_one]
    rw [hpow3]
    have hprod_lt1 : C_Nkl_pow 2 0 0 1 1 Φ R 1 * C_Nkl_pow 2 (0 + 1) 0 1 1 Φ R 1 < 1 :=
      (mul_le_of_le_one_right hC0_pos.le hC1_lt1.le).trans_lt hC0_lt1
    linarith
  have hD_fun : D_Nkl 2 0 0 1 1 Φ R Fin.elim0 = C_Nkl 2 0 0 1 1 Φ R := by
    ext b; rw [D_Nkl_def, C_Nkl_def, D_Nkl_pow_def, C_Nkl_pow_def]; dsimp only
    have hint : (∫ y in Set.pi Set.univ (fun _ : Fin (2 - 0) ↦ R),
        posPart (1 - b / (3 * ((2 : ℕ) : ℝ) / 2) * W_Nl_free 1 1 Φ y -
          b / (3 * ((2 : ℕ) : ℝ) / 2) * W_Nl_cross 1 1 Φ Fin.elim0 y) ^
            (3 * ((2 : ℕ) : ℝ) / 2 - 0)) =
        ∫ y in Set.pi Set.univ (fun _ : Fin (2 - 0) ↦ R),
          posPart (1 - b / (3 * ((2 : ℕ) : ℝ) / 2) * W_Nl_free 1 1 Φ y) ^
            (3 * ((2 : ℕ) : ℝ) / 2 - 0) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [W_Nl_cross_def]; simp)
    rw [hint]
  have hD1_eq : D_Nkl_pow 2 (0 + 1) 0 1 1 Φ R Fin.elim0 1 =
      C_Nkl_pow 2 (0 + 1) 0 1 1 Φ R 1 := by
    rw [D_Nkl_pow_def, C_Nkl_pow_def]; dsimp only; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [W_Nl_cross_def]; simp
  exact ⟨hΦ, hC_pos, hlhs_neg, hrhs_pos, hD_fun ▸ hlhs_neg,
    by rw [hD_fun, hD1_eq]; exact hrhs_pos⟩


end Papers.arxiv_2608_10612
