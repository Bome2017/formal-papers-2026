module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28581.Sensitivity

import PaperLib.Probability.Concentration.EntropyMethod
import PaperLib.Probability.LogSobolev.Entropy
import PaperLib.Probability.Concentration.SelfBounding.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Self-Bounding Concentration of Collision Counts

Formalization of Section 4.1.3 and Theorem 2 of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`):
$(2, 0)$-self-bounding concentration of the smoothed root $F = (\widehat{C}_d + 4^d)^{1/d}$,
$L^d$-moment transfer via Lemma 6, mean-root sandwich
$m - 2e \le \mathbb{E}[F] \le m + 4$, and Bernstein-type concentration of $\widehat{C}_d^{1/d}$
around $m = (\mathbb{E}[\widehat{C}_d])^{1/d}$.

## Main declarations (in `Papers.arxiv_2610_28581`)

- `hasSubGammaMGF_smoothedCollisionRoot_sub_integral`,
  `cgf_smoothedCollisionRoot_sub_integral_le`,
  `measureReal_smoothedCollisionRoot_sub_integral_gt_le`,
  `measureReal_integral_sub_smoothedCollisionRoot_gt_sqrt_le`,
  `measureReal_integral_sub_smoothedCollisionRoot_gt_le`, and
  `measureReal_abs_smoothedCollisionRoot_sub_integral_gt_le`:
  sub-gamma MGF and two-sided exponential tail bounds for $F - \mathbb{E}[F]$.
- `rpow_integral_smoothedCollisionRoot_pow_le`,
  `expectedCollisionRoot_sub_two_mul_exp_le_integral_smoothedCollisionRoot`, and
  `integral_smoothedCollisionRoot_le_expectedCollisionRoot_add_four`:
  $L^d$-moment transfer and mean-root sandwich $m - 2e \le \mathbb{E}[F] \le m + 4$.
- `measureReal_abs_sampleCollisionCount_rpow_sub_gt_le`,
  `measureReal_abs_sampleCollisionCount_rpow_sub_le_ge`, and
  `exists_const_sampleCollisionCount_rpow_concentration`:
  concentration of $\widehat{C}_d^{1/d}$ around $m = (\mathbb{E}[\widehat{C}_d])^{1/d}$.

## Source correspondence

In `main.tex`:
- Section 4.1.3 (lines 389–441) and Section 3, Theorem 2 (`\label{thm:concentration}`,
  lines 237–243): `hasSubGammaMGF_smoothedCollisionRoot_sub_integral`,
  `cgf_smoothedCollisionRoot_sub_integral_le`,
  `measureReal_smoothedCollisionRoot_sub_integral_gt_le`,
  `measureReal_integral_sub_smoothedCollisionRoot_gt_sqrt_le`,
  `measureReal_integral_sub_smoothedCollisionRoot_gt_le`,
  `measureReal_abs_smoothedCollisionRoot_sub_integral_gt_le`,
  `rpow_integral_smoothedCollisionRoot_pow_le`,
  `expectedCollisionRoot_sub_two_mul_exp_le_integral_smoothedCollisionRoot`,
  `integral_smoothedCollisionRoot_le_expectedCollisionRoot_add_four`,
  `measureReal_abs_sampleCollisionCount_rpow_sub_gt_le`,
  `measureReal_abs_sampleCollisionCount_rpow_sub_le_ge`,
  `exists_const_sampleCollisionCount_rpow_concentration`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_28581

variable {α : Type*}

/-! ### Section 4.1.3 & Section 3: Self-bounding concentration and transfer to $\widehat{C}_d$ -/

private lemma exp_neg_add_sub_one_le_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) + s - 1 ≤ s ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) + u - 1)
  have hd : ∀ u : ℝ, HasDerivAt g (u + Real.exp (-u) - 1) u := fun u ↦ by
    have h1d : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_id u).pow 2).div_const 2
    have h2d : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + x - 1) (-Real.exp (-u) + 1) u :=
      ((by simpa using (hasDerivAt_id u).neg.exp :
        HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u).add
        (hasDerivAt_id u)).sub_const 1
    exact (h1d.sub h2d).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)])
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  dsimp only [g] at h0; norm_num at h0; linarith

private lemma entropy_exp_rescaled_smoothedCollisionRoot_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let Z : (Fin n → α) → ℝ :=
      fun X ↦ ((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRoot d X
    (sampleMeasure n p).entropy (fun X ↦ Real.exp (lam * Z X)) ≤
      lam ^ 2 * ∫ X, Real.exp (lam * Z X) * (1 * Z X + 0) ∂(sampleMeasure n p) := by
  intro Z
  let P : Fin n → Measure α := fun _ ↦ p.toMeasure
  let μ : Measure (Fin n → α) := Measure.pi P
  let Z_loo : Fin n → (Fin n → α) → ℝ :=
    fun i X ↦ ((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRootLOO d i X
  let g : (Fin n → α) → ℝ := fun X ↦ Real.exp (lam * Z X)
  have hdiff : ∀ i : Fin n, ∀ X : Fin n → α,
      0 ≤ Z X - Z_loo i X ∧ Z X - Z_loo i X ≤ 1 := fun i X ↦ by
    dsimp only [Z, Z_loo]; rw [← mul_sub]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨mul_nonneg (by positivity) (smoothedCollisionRoot_sub_loo_nonneg hd i X), ?_⟩
    calc ((d : ℝ) / (2 * Real.exp 1)) *
          (smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X)
        ≤ ((d : ℝ) / (2 * Real.exp 1)) * (2 * Real.exp 1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (smoothedCollisionRoot_sub_loo_le hd i X) (by positivity)
      _ = 1 := by field_simp [hd_pos.ne']
  have hsum : ∀ X : Fin n → α, ∑ i : Fin n, (Z X - Z_loo i X) ≤ 2 * Z X := fun X ↦ by
    dsimp only [Z, Z_loo]; simp_rw [← mul_sub, ← Finset.mul_sum]
    calc ((d : ℝ) / (2 * Real.exp 1)) *
          ∑ i : Fin n, (smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X)
        ≤ ((d : ℝ) / (2 * Real.exp 1)) * (2 * smoothedCollisionRoot d X) :=
          mul_le_mul_of_nonneg_left (sum_smoothedCollisionRoot_sub_loo_le hd X) (by positivity)
      _ = 2 * (((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRoot d X) := by ring
  have hslice : ∀ i : Fin n,
      ∫ X, (P i).entropy (fun y ↦ g (Function.update X i y)) ∂μ ≤
        (lam ^ 2 / 2) * ∫ X, (Z X - Z_loo i X) * g X ∂μ := fun i ↦ by
    let H : (Fin n → α) × α → ℝ :=
      fun q ↦ (Z (Function.update q.1 i q.2) - Z_loo i (Function.update q.1 i q.2)) *
        g (Function.update q.1 i q.2)
    have hpt : ∀ X : Fin n → α,
        (P i).entropy (fun y ↦ g (Function.update X i y)) ≤
          (lam ^ 2 / 2) * ∫ y, H (X, y) ∂(P i) := fun X ↦ by
      have hdef_le := Measure.entropy_le_integral_entropyDefect (μ := P i)
        (g := fun y ↦ g (Function.update X i y))
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        Integrable.of_finite Integrable.of_finite
        (t := Real.exp (lam * Z_loo i X)) (Real.exp_pos _)
      refine hdef_le.trans
        ((integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ ?_).trans_eq
          (integral_const_mul _ _))
      set u := Function.update X i y
      have hupd : Z_loo i u = Z_loo i X := by
        dsimp only [Z_loo, u]; rw [smoothedCollisionRootLOO_update]
      set Δ : ℝ := Z u - Z_loo i u
      have hΔ0 : 0 ≤ Δ := (hdiff i u).1
      have hΔ1 : Δ ≤ 1 := (hdiff i u).2
      have hdef_eq : entropyDefect (Real.exp (lam * Z_loo i X)) (g u) =
          g u * (Real.exp (-(lam * Δ)) + lam * Δ - 1) := by
        rw [entropyDefect_apply, ← hupd]
        dsimp only [g, Δ]; rw [Real.log_exp, Real.log_exp]
        have hexp : Real.exp (lam * Z u) * Real.exp (-(lam * (Z u - Z_loo i u))) =
            Real.exp (lam * Z_loo i u) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      rw [hdef_eq]
      have hquad := exp_neg_add_sub_one_le_sq_div_two (mul_nonneg hlam hΔ0)
      have hsq_le : (lam * Δ) ^ 2 / 2 ≤ (lam ^ 2 / 2) * Δ := by
        calc (lam * Δ) ^ 2 / 2 = (lam ^ 2 / 2) * (Δ * Δ) := by ring
          _ ≤ (lam ^ 2 / 2) * (Δ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ1 hΔ0) (by positivity)
          _ = (lam ^ 2 / 2) * Δ := by ring
      calc g u * (Real.exp (-(lam * Δ)) + lam * Δ - 1)
          ≤ g u * ((lam ^ 2 / 2) * Δ) :=
            mul_le_mul_of_nonneg_left (hquad.trans hsq_le) (Real.exp_nonneg _)
        _ = (lam ^ 2 / 2) * H (X, y) := by dsimp only [H, u, Δ]; ring
    have hrhs_eq : ∫ X, (∫ y, H (X, y) ∂(P i)) ∂μ = ∫ X, (Z X - Z_loo i X) * g X ∂μ :=
      TauCeti.integral_integral_update_pi P i
        (h := fun X ↦ (Z X - Z_loo i X) * g X) Integrable.of_finite
    calc ∫ X, (P i).entropy (fun y ↦ g (Function.update X i y)) ∂μ
        ≤ ∫ X, (lam ^ 2 / 2) * (∫ y, H (X, y) ∂(P i)) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (lam ^ 2 / 2) * ∫ X, (Z X - Z_loo i X) * g X ∂μ := by
          rw [integral_const_mul, hrhs_eq]
  rw [sampleMeasure_def]
  change μ.entropy g ≤ lam ^ 2 * ∫ X, g X * (1 * Z X + 0) ∂μ
  calc μ.entropy g
      ≤ ∑ i : Fin n, ∫ X, (P i).entropy (fun y ↦ g (Function.update X i y)) ∂μ :=
        Measure.entropy_pi_le P (fun _ ↦ (Real.exp_pos _).le)
          Integrable.of_finite Integrable.of_finite
    _ ≤ ∑ i : Fin n, (lam ^ 2 / 2) * ∫ X, (Z X - Z_loo i X) * g X ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hslice i
    _ = (lam ^ 2 / 2) * ∫ X, (∑ i : Fin n, (Z X - Z_loo i X)) * g X ∂μ := by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
    _ ≤ (lam ^ 2 / 2) * ∫ X, (2 * Z X) * g X ∂μ := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono Integrable.of_finite Integrable.of_finite fun X ↦
            mul_le_mul_of_nonneg_right (hsum X) (Real.exp_nonneg _))
          (by positivity)
    _ = lam ^ 2 * ∫ X, g X * (1 * Z X + 0) ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
        dsimp only; ring

/-- **Sub-gamma MGF bound for the smoothed collision root**: for $d \ge 1$, the centered smoothed
collision root $F(X) - \mathbb{E}[F]$ satisfies `HasSubGammaMGF` under `sampleMeasure n p` with
variance proxy $4 e \mu / d$ and scale parameter $2 e / d$, where $\mu = \mathbb{E}[F]$. -/
theorem hasSubGammaMGF_smoothedCollisionRoot_sub_integral [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    HasSubGammaMGF
      (fun X ↦ smoothedCollisionRoot d X -
        ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p))
      (Real.toNNReal (4 * Real.exp 1 *
        (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) / (d : ℝ)))
      (Real.toNNReal (2 * Real.exp 1 / (d : ℝ)))
      (sampleMeasure n p) := by
  let P := sampleMeasure n p
  let Z : (Fin n → α) → ℝ :=
    fun X ↦ ((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRoot d X
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_nn : ∀ X, 0 ≤ Z X := fun X ↦
    mul_nonneg (by positivity) (smoothedCollisionRoot_nonneg d X)
  have hZ_abs : ∀ X, |Z X| ≤ ((d : ℝ) / (2 * Real.exp 1)) * ((n : ℝ) + 4) := fun X ↦ by
    rw [abs_of_nonneg (hZ_nn X)]
    exact mul_le_mul_of_nonneg_left (smoothedCollisionRoot_le_add_four hd X) (by positivity)
  have hEZ_nn : 0 ≤ ∫ Y, Z Y ∂P := integral_nonneg hZ_nn
  have hsgZ := hasSubGammaMGF_sub_integral_of_entropy_exp_le
    (P := P) (Z := Z) (a := 1) (b := 0)
    (measurable_of_finite Z) hZ_abs zero_lt_one (by linarith)
    (fun lam hlam _ ↦ entropy_exp_rescaled_smoothedCollisionRoot_le hd p hlam.le)
  have hv0_eq : (⟨2 * (1 * (∫ Y, Z Y ∂P) + 0), by linarith⟩ : ℝ≥0) =
      Real.toNNReal (2 * ∫ Y, Z Y ∂P) := by
    apply NNReal.eq
    change 2 * (1 * (∫ Y, Z Y ∂P) + 0) = (Real.toNNReal (2 * ∫ Y, Z Y ∂P) : ℝ)
    rw [Real.coe_toNNReal _ (by positivity)]; ring
  have ha0_eq : (⟨1, zero_le_one⟩ : ℝ≥0) = Real.toNNReal 1 := by
    apply NNReal.eq
    change (1 : ℝ) = (Real.toNNReal 1 : ℝ)
    rw [Real.coe_toNNReal _ zero_le_one]
  rw [hv0_eq, ha0_eq] at hsgZ
  have hscale := hsgZ.const_mul_nonneg (Real.toNNReal (2 * Real.exp 1 / (d : ℝ)))
  have hfn_eq : (fun X ↦ ((Real.toNNReal (2 * Real.exp 1 / (d : ℝ)) : ℝ) *
      (Z X - ∫ Y, Z Y ∂P))) =
      fun X ↦ smoothedCollisionRoot d X - ∫ Y, smoothedCollisionRoot d Y ∂P := by
    ext X
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp only [Z]; rw [integral_const_mul]; field_simp [hd_pos.ne']
  have hμ_nn : 0 ≤ ∫ Y, smoothedCollisionRoot d Y ∂P :=
    integral_nonneg (smoothedCollisionRoot_nonneg d)
  have hv_eq : Real.toNNReal (2 * Real.exp 1 / (d : ℝ)) ^ 2 *
      Real.toNNReal (2 * ∫ Y, Z Y ∂P) =
      Real.toNNReal (4 * Real.exp 1 *
        (∫ Y, smoothedCollisionRoot d Y ∂P) / (d : ℝ)) := by
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    dsimp only [Z]; rw [integral_const_mul]
    field_simp [hd_pos.ne']; ring
  have hc_eq : Real.toNNReal (2 * Real.exp 1 / (d : ℝ)) * Real.toNNReal 1 =
      Real.toNNReal (2 * Real.exp 1 / (d : ℝ)) := by
    apply NNReal.eq; push_cast; simp
  rwa [hfn_eq, hv_eq, hc_eq] at hscale

/-- Cumulant-generating function bound for the smoothed collision root: for $d \ge 1$ and
$0 \le s < d / (2 e)$, with $\mu = \mathbb{E}[F]$,
$\log \mathbb{E}[e^{s (F - \mu)}] \le \frac{(2 e \mu / d) s^2}{1 - 2 e s / d}$. -/
theorem cgf_smoothedCollisionRoot_sub_integral_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) / (2 * Real.exp 1)) :
    Real.log (∫ X, Real.exp (s * (smoothedCollisionRoot d X -
        ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p))) ∂(sampleMeasure n p)) ≤
      (2 * Real.exp 1 * (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) / (d : ℝ)) *
        s ^ 2 / (1 - 2 * Real.exp 1 * s / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_nn : 0 ≤ ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p) :=
    integral_nonneg (smoothedCollisionRoot_nonneg d)
  have h2e_pos : (0 : ℝ) < 2 * Real.exp 1 := by positivity
  have hcs : (Real.toNNReal (2 * Real.exp 1 / (d : ℝ)) : ℝ) * s < 1 := by
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, div_lt_one hd_pos]
    linarith [(lt_div_iff₀ h2e_pos).mp hs]
  have hcgf := (hasSubGammaMGF_smoothedCollisionRoot_sub_integral (n := n) hd p).cgf_le hs0 hcs
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at hcgf
  refine hcgf.trans_eq ?_
  set μF : ℝ := ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)
  calc (4 * Real.exp 1 * μF / (d : ℝ)) * s ^ 2 / (2 * (1 - 2 * Real.exp 1 / (d : ℝ) * s))
      = (2 * ((2 * Real.exp 1 * μF / (d : ℝ)) * s ^ 2)) /
          (2 * (1 - 2 * Real.exp 1 * s / (d : ℝ))) := by ring
    _ = (2 * Real.exp 1 * μF / (d : ℝ)) * s ^ 2 / (1 - 2 * Real.exp 1 * s / (d : ℝ)) :=
        mul_div_mul_left _ _ (two_ne_zero' ℝ)

/-- Upper-tail concentration for the smoothed collision root $F$: for $d \ge 1$ and $t \ge 0$, with
$\mu = \mathbb{E}[F]$,
$\Pr(F - \mu > \sqrt{8 e \mu t / d} + 2 e t / d) \le e^{-t}$. -/
theorem measureReal_smoothedCollisionRoot_sub_integral_gt_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure n p).real {X : Fin n → α |
      √(8 * Real.exp 1 * (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ) <
      smoothedCollisionRoot d X - ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)} ≤
    Real.exp (-t) := by
  have hμ_nn : 0 ≤ ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p) :=
    integral_nonneg (smoothedCollisionRoot_nonneg d)
  have htail :=
    (hasSubGammaMGF_smoothedCollisionRoot_sub_integral (n := n) hd p).measureReal_gt_quantile_le ht
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at htail
  refine htail.trans_eq' ?_
  congr 1; ext X; simp only [Set.mem_ofPred_eq]
  rw [show 2 * (4 * Real.exp 1 *
        (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) / (d : ℝ)) * t =
      8 * Real.exp 1 * (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) * t / (d : ℝ) by
        ring,
    show 2 * Real.exp 1 / (d : ℝ) * t = 2 * Real.exp 1 * t / (d : ℝ) by ring]

private lemma four_mul_bennettPhi_le_bennettPhi_two_mul {s : ℝ} (hs : 0 ≤ s) :
    4 * bennettPhi s ≤ bennettPhi (2 * s) := by
  let g : ℝ → ℝ := fun u ↦ bennettPhi (2 * u) - 4 * bennettPhi u
  have hd : ∀ u : ℝ, HasDerivAt g (2 * (Real.exp u - 1) ^ 2) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x) - 2 * x - 1)
        (2 * Real.exp (2 * u) - 2) u := by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * u) * 2) u :=
        ((hasDerivAt_id u).const_mul 2 |>.congr_deriv (by ring)).exp
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      exact (hexp.sub hlin |>.sub_const 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * (Real.exp x - x - 1))
        (4 * (Real.exp u - 1)) u := by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp x - x - 1) (Real.exp u - 1) u :=
        ((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const 1
      exact hexp.const_mul 4
    have hg_eq : g = fun x ↦ (Real.exp (2 * x) - 2 * x - 1) - 4 * (Real.exp x - x - 1) := by
      ext x; simp only [g, bennettPhi_def]; ring
    rw [hg_eq]
    refine (h1.sub h2).congr_deriv ?_
    have hexp2 : Real.exp (2 * u) = (Real.exp u) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [hexp2]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [(hd u).deriv]; positivity)
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Sub-Gaussian lower-tail concentration for the smoothed collision root $F$: for $d \ge 1$ and
$t \ge 0$, with $\mu = \mathbb{E}[F]$,
$\Pr(\mu - F > \sqrt{8 e \mu t / d}) \le e^{-t}$. -/
theorem measureReal_integral_sub_smoothedCollisionRoot_gt_sqrt_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure n p).real {X : Fin n → α |
      √(8 * Real.exp 1 * (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) * t / (d : ℝ)) <
      (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) - smoothedCollisionRoot d X} ≤
    Real.exp (-t) := by
  let P : Fin n → Measure α := fun _ ↦ p.toMeasure
  let Z : (Fin n → α) → ℝ :=
    fun X ↦ ((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRoot d X
  let Z_loo : Fin n → (Fin n → α) → ℝ :=
    fun i X ↦ ((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRootLOO d i X
  let W : (Fin n → α) → ℝ :=
    fun X ↦ ((d : ℝ) / (4 * Real.exp 1)) * smoothedCollisionRoot d X
  set μF : ℝ := ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμF_pos : 0 < μF := by
    have h4 : (4 : ℝ) ≤ μF := by
      simpa using integral_mono (μ := sampleMeasure n p)
        (integrable_const (4 : ℝ)) Integrable.of_finite (four_le_smoothedCollisionRoot hd)
    linarith
  have hZ_nn : ∀ X, 0 ≤ Z X := fun X ↦
    mul_nonneg (by positivity) (smoothedCollisionRoot_nonneg d X)
  have hZ_le : ∀ X, Z X ≤ ((d : ℝ) / (2 * Real.exp 1)) * ((n : ℝ) + 4) := fun X ↦
    mul_le_mul_of_nonneg_left (smoothedCollisionRoot_le_add_four hd X) (by positivity)
  have hW_nn : ∀ X, 0 ≤ W X := fun X ↦
    mul_nonneg (by positivity) (smoothedCollisionRoot_nonneg d X)
  have hW_le : ∀ X, W X ≤ ((d : ℝ) / (4 * Real.exp 1)) * ((n : ℝ) + 4) := fun X ↦
    mul_le_mul_of_nonneg_left (smoothedCollisionRoot_le_add_four hd X) (by positivity)
  have hloo_upd : ∀ i X y, Z_loo i (Function.update X i y) = Z_loo i X := fun i X y ↦ by
    dsimp only [Z_loo]; rw [smoothedCollisionRootLOO_update]
  have hdiff : ∀ i X, 0 ≤ Z X - Z_loo i X ∧ Z X - Z_loo i X ≤ 1 := fun i X ↦ by
    dsimp only [Z, Z_loo]; rw [← mul_sub]
    refine ⟨mul_nonneg (by positivity) (smoothedCollisionRoot_sub_loo_nonneg hd i X), ?_⟩
    calc ((d : ℝ) / (2 * Real.exp 1)) *
          (smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X)
        ≤ ((d : ℝ) / (2 * Real.exp 1)) * (2 * Real.exp 1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (smoothedCollisionRoot_sub_loo_le hd i X) (by positivity)
      _ = 1 := by field_simp [hd_pos.ne']
  have hsum : ∀ X, ∑ i : Fin n, (Z X - Z_loo i X) ≤ 2 * Z X + 0 := fun X ↦ by
    dsimp only [Z, Z_loo]; simp_rw [← mul_sub, ← Finset.mul_sum, add_zero]
    calc ((d : ℝ) / (2 * Real.exp 1)) *
          ∑ i : Fin n, (smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X)
        ≤ ((d : ℝ) / (2 * Real.exp 1)) * (2 * smoothedCollisionRoot d X) :=
          mul_le_mul_of_nonneg_left (sum_smoothedCollisionRoot_sub_loo_le hd X) (by positivity)
      _ = 2 * (((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRoot d X) := by ring
  have hent_W : ∀ s : ℝ, 0 < s →
      (sampleMeasure n p).entropy (fun X ↦ Real.exp (-s * W X)) ≤
        bennettPhi s * ∫ X, W X * Real.exp (-s * W X) ∂(sampleMeasure n p) := fun s hs ↦ by
    have hs2 : 0 < s / 2 := half_pos hs
    have hent_Z := PaperLib.ProbabilityTheory.entropy_exp_neg_le_of_selfBounding
      P (Z := Z) (Z_loo := Z_loo) (a := 2) (b := 0) (measurable_of_finite Z) hZ_nn hZ_le
      (fun i ↦ measurable_of_finite (Z_loo i)) hloo_upd hdiff hsum hs2
    have hexp_eq : (fun X ↦ Real.exp (-s * W X)) = fun X ↦ Real.exp (-(s / 2) * Z X) := by
      ext X; dsimp only [W, Z]; congr 1; ring
    have hint_eq : ∫ X, (2 * Z X + 0) * Real.exp (-(s / 2) * Z X) ∂(sampleMeasure n p) =
        4 * ∫ X, W X * Real.exp (-s * W X) ∂(sampleMeasure n p) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only [W, Z]
      have h1 : -(s / 2) * (((d : ℝ) / (2 * Real.exp 1)) * smoothedCollisionRoot d X) =
          -s * (((d : ℝ) / (4 * Real.exp 1)) * smoothedCollisionRoot d X) := by ring
      rw [h1]; ring
    have hphi := four_mul_bennettPhi_le_bennettPhi_two_mul hs2.le
    rw [show 2 * (s / 2) = s by ring] at hphi
    have hint_nn : 0 ≤ ∫ X, W X * Real.exp (-s * W X) ∂(sampleMeasure n p) :=
      integral_nonneg fun X ↦ mul_nonneg (hW_nn X) (Real.exp_nonneg _)
    conv_lhs => rw [sampleMeasure_def, hexp_eq]
    calc (Measure.pi P).entropy (fun X ↦ Real.exp (-(s / 2) * Z X))
        ≤ bennettPhi (s / 2) *
            ∫ X, (2 * Z X + 0) * Real.exp (-(s / 2) * Z X) ∂(Measure.pi P) := hent_Z
      _ = (4 * bennettPhi (s / 2)) *
            ∫ X, W X * Real.exp (-s * W X) ∂(sampleMeasure n p) := by
          rw [← sampleMeasure_def, hint_eq]; ring
      _ ≤ bennettPhi s * ∫ X, W X * Real.exp (-s * W X) ∂(sampleMeasure n p) :=
          mul_le_mul_of_nonneg_right hphi hint_nn
  set u : ℝ := ((d : ℝ) / (4 * Real.exp 1)) * √(8 * Real.exp 1 * μF * t / (d : ℝ))
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have htail := PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_exp_of_entropy_le
    (P := sampleMeasure n p) (measurable_of_finite W) hW_nn hW_le hent_W hu_nn
  have hEW : ∫ Y, W Y ∂(sampleMeasure n p) = ((d : ℝ) / (4 * Real.exp 1)) * μF :=
    integral_const_mul _ _
  have hsub : {X : Fin n → α | √(8 * Real.exp 1 * μF * t / (d : ℝ)) <
      μF - smoothedCollisionRoot d X} ⊆
      {X : Fin n → α | W X ≤ (∫ Y, W Y ∂(sampleMeasure n p)) - u} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [hEW]; dsimp only [W, u]
    have hcoef : 0 ≤ (d : ℝ) / (4 * Real.exp 1) := by positivity
    nlinarith
  refine (measureReal_mono hsub).trans (htail.trans_eq (congr_arg Real.exp ?_))
  rw [hEW]
  have hu_sq : u ^ 2 = ((d : ℝ) / (4 * Real.exp 1)) ^ 2 *
      (8 * Real.exp 1 * μF * t / (d : ℝ)) := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hu_sq]
  field_simp [hd_pos.ne', hμF_pos.ne']
  ring

/-- Lower-tail concentration for the smoothed collision root $F$ at the sub-gamma quantile: for
$d \ge 1$ and $t \ge 0$, with $\mu = \mathbb{E}[F]$,
$\Pr(\mu - F > \sqrt{8 e \mu t / d} + 2 e t / d) \le e^{-t}$. -/
theorem measureReal_integral_sub_smoothedCollisionRoot_gt_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure n p).real {X : Fin n → α |
      √(8 * Real.exp 1 * (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ) <
      (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) - smoothedCollisionRoot d X} ≤
    Real.exp (-t) := by
  have hadd_nn : 0 ≤ 2 * Real.exp 1 * t / (d : ℝ) := by positivity
  refine (measureReal_mono fun X hX ↦ ?_).trans
    (measureReal_integral_sub_smoothedCollisionRoot_gt_sqrt_le hd p ht)
  simp only [Set.mem_ofPred_eq] at hX ⊢; linarith

/-- Two-sided concentration for the smoothed collision root $F$: for $d \ge 1$ and $t \ge 0$, with
$\mu = \mathbb{E}[F]$,
$\Pr(|F - \mu| > \sqrt{8 e \mu t / d} + 2 e t / d) \le 2 e^{-t}$. -/
theorem measureReal_abs_smoothedCollisionRoot_sub_integral_gt_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure n p).real {X : Fin n → α |
      √(8 * Real.exp 1 * (∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ) <
      |smoothedCollisionRoot d X - ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)|} ≤
    2 * Real.exp (-t) := by
  set μF : ℝ := ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)
  set q : ℝ := √(8 * Real.exp 1 * μF * t / (d : ℝ)) + 2 * Real.exp 1 * t / (d : ℝ)
  have hsub : {X : Fin n → α | q < |smoothedCollisionRoot d X - μF|} ⊆
      {X : Fin n → α | q < smoothedCollisionRoot d X - μF} ∪
        {X : Fin n → α | q < μF - smoothedCollisionRoot d X} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hX ⊢
    rcases lt_abs.mp hX with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  calc (sampleMeasure n p).real {X : Fin n → α | q < |smoothedCollisionRoot d X - μF|}
      ≤ (sampleMeasure n p).real {X : Fin n → α | q < smoothedCollisionRoot d X - μF} +
          (sampleMeasure n p).real {X : Fin n → α | q < μF - smoothedCollisionRoot d X} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t) + Real.exp (-t) :=
        add_le_add (measureReal_smoothedCollisionRoot_sub_integral_gt_le hd p ht)
          (measureReal_integral_sub_smoothedCollisionRoot_gt_le hd p ht)
    _ = 2 * Real.exp (-t) := by ring

/-- Sub-gamma $L^d$-moment bound for the smoothed collision root: for $d \ge 1$,
$(\mathbb{E}[F^d])^{1/d} \le \mathbb{E}[F] + 2 e$. -/
theorem rpow_integral_smoothedCollisionRoot_pow_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (∫ X, (smoothedCollisionRoot d X) ^ (d : ℝ) ∂(sampleMeasure n p)) ^ (1 / (d : ℝ)) ≤
      (∫ X, smoothedCollisionRoot d X ∂(sampleMeasure n p)) + 2 * Real.exp 1 := by
  set μF : ℝ := ∫ X, smoothedCollisionRoot d X ∂(sampleMeasure n p)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hμF_pos : 0 < μF := by
    have h4 : (4 : ℝ) ≤ μF := by
      simpa using integral_mono (μ := sampleMeasure n p)
        (integrable_const (4 : ℝ)) Integrable.of_finite (four_le_smoothedCollisionRoot hd)
    linarith
  have hv_pos : 0 < Real.toNNReal (4 * Real.exp 1 * μF / (d : ℝ)) :=
    Real.toNNReal_pos.mpr (by positivity)
  have hc_pos : 0 < Real.toNNReal (2 * Real.exp 1 / (d : ℝ)) :=
    Real.toNNReal_pos.mpr (by positivity)
  have hmom := HasSubGammaMGF.rpow_integral_rpow_le
    (hasSubGammaMGF_smoothedCollisionRoot_sub_integral (n := n) hd p)
    (smoothedCollisionRoot_nonneg d) hv_pos hc_pos hd1
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at hmom
  refine hmom.trans_eq ?_
  have hcq : (2 * Real.exp 1 / (d : ℝ)) * (d : ℝ) = 2 * Real.exp 1 :=
    div_mul_cancel₀ _ hd_pos.ne'
  have hvq : 2 * (4 * Real.exp 1 * μF / (d : ℝ)) * (d : ℝ) = 8 * Real.exp 1 * μF := by
    field_simp [hd_pos.ne']; ring
  rw [hcq, hvq,
    show (μF - 2 * Real.exp 1) ^ 2 + 8 * Real.exp 1 * μF = (μF + 2 * Real.exp 1) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- Lower mean-root sandwich: for $d \ge 1$,
$m - 2 e \le \mathbb{E}[F]$, where $m = (\mathbb{E}[\widehat{C}_d])^{1/d}$. -/
theorem expectedCollisionRoot_sub_two_mul_exp_le_integral_smoothedCollisionRoot
    [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {n d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    expectedCollisionRoot n d p - 2 * Real.exp 1 ≤
      ∫ X, smoothedCollisionRoot d X ∂(sampleMeasure n p) := by
  have hm_le : expectedCollisionRoot n d p ≤
      (∫ X, (smoothedCollisionRoot d X) ^ (d : ℝ) ∂(sampleMeasure n p)) ^ (1 / (d : ℝ)) := by
    rw [expectedCollisionRoot_eq_integral_rpow]
    refine Real.rpow_le_rpow
      (integral_nonneg (sampleCollisionCount_nonneg d))
      (integral_mono Integrable.of_finite Integrable.of_finite fun X ↦ ?_)
      (by positivity)
    dsimp only
    rw [smoothedCollisionRoot_rpow_natCast hd]
    exact le_add_of_nonneg_right (by positivity)
  linarith [hm_le.trans (rpow_integral_smoothedCollisionRoot_pow_le hd p)]

/-- Upper mean-root sandwich: for $d \ge 1$,
$\mathbb{E}[F] \le m + 4$, where $m = (\mathbb{E}[\widehat{C}_d])^{1/d}$. -/
theorem integral_smoothedCollisionRoot_le_expectedCollisionRoot_add_four
    [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {n d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    ∫ X, smoothedCollisionRoot d X ∂(sampleMeasure n p) ≤
      expectedCollisionRoot n d p + 4 := by
  set μF : ℝ := ∫ X, smoothedCollisionRoot d X ∂(sampleMeasure n p)
  have hμF_nn : 0 ≤ μF := integral_nonneg (smoothedCollisionRoot_nonneg d)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjensen : μF ^ d ≤ ∫ X, (smoothedCollisionRoot d X) ^ d ∂(sampleMeasure n p) :=
    (convexOn_pow d).map_integral_le (continuous_pow d).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall (smoothedCollisionRoot_nonneg d))
      Integrable.of_finite Integrable.of_finite
  have hint_pow : ∫ X, (smoothedCollisionRoot d X) ^ d ∂(sampleMeasure n p) =
      (expectedCollisionRoot n d p) ^ d + (4 : ℝ) ^ d := by
    simp_rw [smoothedCollisionRoot_pow hd]
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sampleCollisionCount p, expectedCollisionRoot_pow hd, integral_const,
      probReal_univ, one_smul]
  rw [hint_pow] at hjensen
  have hrpow := Real.rpow_le_rpow (z := 1 / (d : ℝ)) (pow_nonneg hμF_nn d) hjensen (by positivity)
  have hlhs : (μF ^ d) ^ (1 / (d : ℝ)) = μF := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμF_nn, mul_one_div_cancel hd0, Real.rpow_one]
  rw [hlhs] at hrpow
  refine hrpow.trans ?_
  have hadd := rpow_one_div_add_le
    (pow_nonneg (expectedCollisionRoot_nonneg n d p) d)
    (show 0 ≤ (4 : ℝ) ^ d by positivity) hd
  have hm_pow : ((expectedCollisionRoot n d p) ^ d) ^ (1 / (d : ℝ)) =
      expectedCollisionRoot n d p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (expectedCollisionRoot_nonneg n d p),
      mul_one_div_cancel hd0, Real.rpow_one]
  have h4_pow : ((4 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hd0, Real.rpow_one]
  rwa [hm_pow, h4_pow] at hadd

/-- **Concentration of collision counts**: for every distribution `p : PMF α`, integers $d \ge 2$
and $n \ge 0$, and every $t > 0$, with $m = (\mathbb{E}[\widehat{C}_d])^{1/d}$,
$\Pr(|\widehat{C}_d^{1/d} - m| > 4 + 2 e + \sqrt{8 e (m + 4) t / d} + 2 e t / d) \le 2 e^{-t}$. -/
theorem measureReal_abs_sampleCollisionCount_rpow_sub_gt_le [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 2 ≤ d)
    (p : PMF α) {t : ℝ} (ht : 0 < t) :
    (sampleMeasure n p).real {X : Fin n → α |
      4 + 2 * Real.exp 1 +
        √(8 * Real.exp 1 * (expectedCollisionRoot n d p + 4) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ) <
      |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - expectedCollisionRoot n d p|} ≤
    2 * Real.exp (-t) := by
  have hd1 : 1 ≤ d := by omega
  set m : ℝ := expectedCollisionRoot n d p
  set μF : ℝ := ∫ Y, smoothedCollisionRoot d Y ∂(sampleMeasure n p)
  have hm_lo : m - 2 * Real.exp 1 ≤ μF :=
    expectedCollisionRoot_sub_two_mul_exp_le_integral_smoothedCollisionRoot hd1 p
  have hm_hi : μF ≤ m + 4 :=
    integral_smoothedCollisionRoot_le_expectedCollisionRoot_add_four hd1 p
  have hsqrt_le : √(8 * Real.exp 1 * μF * t / (d : ℝ)) ≤
      √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) := by gcongr
  have hsub : {X : Fin n → α |
      4 + 2 * Real.exp 1 + √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ) <
      |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m|} ⊆
      {X : Fin n → α |
        √(8 * Real.exp 1 * μF * t / (d : ℝ)) + 2 * Real.exp 1 * t / (d : ℝ) <
        |smoothedCollisionRoot d X - μF|} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hC_lo := smoothedCollisionRoot_sub_four_le_sampleCollisionCount_rpow hd1 X
    have hC_hi := sampleCollisionCount_rpow_le_smoothedCollisionRoot d X
    have habs : |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m| ≤
        |smoothedCollisionRoot d X - μF| + 4 + 2 * Real.exp 1 := by
      rw [abs_le]
      have h1 : -|smoothedCollisionRoot d X - μF| ≤ smoothedCollisionRoot d X - μF :=
        neg_abs_le _
      have h2 : smoothedCollisionRoot d X - μF ≤ |smoothedCollisionRoot d X - μF| :=
        le_abs_self _
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      constructor <;> linarith
    linarith
  exact (measureReal_mono hsub).trans
    (measureReal_abs_smoothedCollisionRoot_sub_integral_gt_le hd1 p ht.le)

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h3 := exp_half_le_two
  have h4 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Explicit constant-factor high-probability form of the collision-count concentration inequality:
for every distribution `p : PMF α`, integer $d \ge 2$, sample size $n$, and $t > 0$, with
$m = (\mathbb{E}[\widehat{C}_d])^{1/d}$, the event
$|\widehat{C}_d^{1/d} - m| \le 20 (1 + \sqrt{m t / d} + t / d)$ holds with probability at least
$1 - 2 e^{-t}$. -/
theorem measureReal_abs_sampleCollisionCount_rpow_sub_le_ge [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n d : ℕ} (hd : 2 ≤ d)
    (p : PMF α) {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤
      (sampleMeasure n p).real {X : Fin n → α |
        |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - expectedCollisionRoot n d p| ≤
          20 * (1 + √(expectedCollisionRoot n d p * t / (d : ℝ)) + t / (d : ℝ))} := by
  set m : ℝ := expectedCollisionRoot n d p
  have hm_nn : 0 ≤ m := expectedCollisionRoot_nonneg n d p
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have he4 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hsqrt : √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) ≤
      8 + 8 * √(m * t / (d : ℝ)) + 8 * (t / (d : ℝ)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (√(m * t / (d : ℝ))) ^ 2 = m * t / (d : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h1 : 8 * Real.exp 1 * (m + 4) * t / (d : ℝ) =
        (8 * Real.exp 1) * (m * t / (d : ℝ)) + (32 * Real.exp 1) * (t / (d : ℝ)) := by ring
    have h2 : (8 * Real.exp 1) * (m * t / (d : ℝ)) ≤ 32 * (m * t / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (32 * Real.exp 1) * (t / (d : ℝ)) ≤ 128 * (t / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsqrt_nn : 0 ≤ √(m * t / (d : ℝ)) := Real.sqrt_nonneg _
    have htd_nn : 0 ≤ t / (d : ℝ) := by positivity
    nlinarith
  have hR_le : 4 + 2 * Real.exp 1 + √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) +
      2 * Real.exp 1 * t / (d : ℝ) ≤
      20 * (1 + √(m * t / (d : ℝ)) + t / (d : ℝ)) := by
    have htd : 2 * Real.exp 1 * t / (d : ℝ) ≤ 8 * (t / (d : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsqrt_nn : 0 ≤ √(m * t / (d : ℝ)) := Real.sqrt_nonneg _
    have htd_nn : 0 ≤ t / (d : ℝ) := by positivity
    linarith
  have htail := measureReal_abs_sampleCollisionCount_rpow_sub_gt_le (n := n) hd p ht
  set A : Set (Fin n → α) := {X : Fin n → α |
    |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m| ≤
      4 + 2 * Real.exp 1 + √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ)}
  have hcompl_eq : {X : Fin n → α |
      4 + 2 * Real.exp 1 + √(8 * Real.exp 1 * (m + 4) * t / (d : ℝ)) +
        2 * Real.exp 1 * t / (d : ℝ) <
      |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - m|} = Aᶜ := by
    ext X; simp [A, not_le]
  rw [hcompl_eq, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at htail
  have hA_prob : 1 - 2 * Real.exp (-t) ≤ (sampleMeasure n p).real A := by linarith
  refine hA_prob.trans (measureReal_mono fun X hX ↦ ?_)
  simp only [A, Set.mem_ofPred_eq] at hX ⊢
  exact hX.trans hR_le

/-- Existential absolute-constant form of the collision-count concentration bound
$|\widehat{C}_d^{1/d} - m| \lesssim 1 + \sqrt{m t / d} + t / d$ with probability at least
$1 - 2 e^{-t}$. -/
theorem exists_const_sampleCollisionCount_rpow_concentration :
    ∃ C > (0 : ℝ), ∀ (α : Type*) [DecidableEq α] [Fintype α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {n d : ℕ} {t : ℝ},
      2 ≤ d → 0 < t → ∀ p : PMF α,
      1 - 2 * Real.exp (-t) ≤
        (sampleMeasure n p).real {X : Fin n → α |
          |(sampleCollisionCount d X) ^ (1 / (d : ℝ)) - expectedCollisionRoot n d p| ≤
            C * (1 + √(expectedCollisionRoot n d p * t / (d : ℝ)) + t / (d : ℝ))} :=
  ⟨20, by norm_num, fun _ _ _ _ _ _ _ _ hd ht p ↦
    measureReal_abs_sampleCollisionCount_rpow_sub_le_ge (n := _) hd p ht⟩

end Papers.arxiv_2610_28581

end
