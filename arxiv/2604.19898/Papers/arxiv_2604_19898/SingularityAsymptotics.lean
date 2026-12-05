module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19898.SingularityHolomorphic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Generic Singularity Asymptotics of `q`-Metallic Series

This module formalizes Section 5 (Part 1, second half) of Emmanuel Pedon, *Analytical properties of
`q`-metallic numbers* (`arXiv:2604.19898v2`): the canonical singular amplitudes `qMetallicGamma`
(`\eqref{gaj}`) and the generic coefficient asymptotics Theorem 5.2(1) (`\label{thm-asymp}`,
`\eqref{asymp-gen}`) via elementary Stirling bounds and a 3-derivative Darboux transfer (building
on `qMetallicHolomorphic` from `SingularityHolomorphic`). All results are proved under standard
Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - Theorem `\label{thm-asymp}` part 1, `\eqref{gaj}`, `\eqref{asymp-gen}` (L1235–1244,
    L1268–1288): `nonSingleFactor`, `qMetallicGamma`, `qMetallicGamma_sq`,
    `qMetallicGamma_ne_zero`, `qMetallicGamma_conj`, `qMetallicGamma_eq_radial_limit`,
    `qMetallicCoeff_asymptotic_generic`.
-/

public section

namespace Papers.arxiv_2604_19898

open Filter Asymptotics
open scoped Nat Topology ENNReal

/-! ### 1. Dominant-Root Helpers and Singular Amplitude `qMetallicGamma` (`\eqref{gaj}`) -/

private theorem mem_dominantRoots_ne_zero {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ∈ dominantRoots n) : ζ ≠ 0 :=
  norm_pos_iff.mp (((mem_dominantRoots_iff hn).mp hζ).2 ▸ qMetallicRadius_pos hn)

private theorem mem_dominantRoots_conj_iff {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} :
    starRingEnd ℂ ζ ∈ dominantRoots n ↔ ζ ∈ dominantRoots n := by
  rw [mem_dominantRoots_iff hn, mem_dominantRoots_iff hn, ← evalQ_eq_zero_iff_conj,
    Complex.norm_conj]

private theorem aeval_qMetallicR_zero {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.aeval (0 : ℂ) (qMetallicR n) = -1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, eq_intCast, coeff_qMetallicR_zero hn]; simp

private theorem differentiable_aeval_int (P : Polynomial ℤ) :
    Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z P) := by
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using
    Polynomial.differentiable (P.map (algebraMap ℤ ℂ))

private theorem one_sub_div_mem_slitPlane_of_norm_le {z ζ : ℂ} (hζ : ζ ≠ 0)
    (hle : ‖z‖ ≤ ‖ζ‖) (hne : z ≠ ζ) : 1 - z / ζ ∈ Complex.slitPlane := by
  left
  have hnorm : ‖z / ζ‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hζ)).mpr hle
  have hre_lt : (z / ζ).re < 1 := by
    by_contra hge; push Not at hge
    have hre1 : (z / ζ).re = 1 := le_antisymm ((Complex.re_le_norm _).trans hnorm) hge
    have him0 : (z / ζ).im = 0 := by
      have hsq := Complex.sq_norm (z / ζ); rw [Complex.normSq_apply] at hsq
      nlinarith [norm_nonneg (z / ζ), sq_nonneg (z / ζ).im]
    exact hne ((div_eq_one_iff_eq hζ).mp (Complex.ext (by simp [hre1]) (by simp [him0])))
  simp only [Complex.sub_re, Complex.one_re]; linarith

private theorem cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow w two_ne_zero

private theorem conj_cpow_half_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    (starRingEnd ℂ w) ^ (1 / 2 : ℂ) = starRingEnd ℂ (w ^ (1 / 2 : ℂ)) := by
  have harg : w.arg ≠ Real.pi := fun hpi ↦ Complex.mem_slitPlane_iff_not_le_zero.mp hw
    ⟨(Complex.arg_eq_pi_iff.mp hpi).1.le, (Complex.arg_eq_pi_iff.mp hpi).2⟩
  simpa [map_div₀, map_one, map_ofNat] using Complex.conj_cpow w (1 / 2 : ℂ) harg

private theorem differentiableAt_one_sub_div_cpow {ζ z s : ℂ}
    (hz : 1 - z / ζ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / ζ) ^ s) z :=
  (((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const ζ)).cpow_const
    hz).differentiableAt

private theorem differentiableAt_finset_prod_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simpa only [Finset.prod_insert has] using (h a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The non-singular cofactor `√(nonDomPoly n z) * ∏_{η ∈ dominantRoots n \ {ζ}} (1 - z / η)^{1/2}`
at a dominant root `ζ`. -/
noncomputable def nonSingleFactor (n : ℕ) (ζ z : ℂ) : ℂ :=
  nonDomSqrt n z * ∏ η ∈ (dominantRoots n).erase ζ, (1 - z / η) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `nonSingleFactor`. -/
theorem nonSingleFactor_def (n : ℕ) (ζ z : ℂ) :
    nonSingleFactor n ζ z =
      nonDomSqrt n z * ∏ η ∈ (dominantRoots n).erase ζ, (1 - z / η) ^ (1 / 2 : ℂ) := by rfl

/-- Canonical singular amplitude `γ_j` (`\eqref{gaj}`) attached to a dominant root `ζ`:
`γ_ζ = nonSingleFactor n ζ ζ / (2 ζ)`. -/
noncomputable def qMetallicGamma (n : ℕ) (ζ : ℂ) : ℂ := nonSingleFactor n ζ ζ / (2 * ζ)

/-- Definitional unfolding of `qMetallicGamma`. -/
theorem qMetallicGamma_def (n : ℕ) (ζ : ℂ) :
    qMetallicGamma n ζ = nonSingleFactor n ζ ζ / (2 * ζ) := by rfl

/-- Squaring characterization (`\eqref{gaj}`):
`(2 ζ γ_ζ)^2 = (1 - ζ + ζ^2) * ζ * (-Q_n'(ζ))` for every `ζ ∈ dominantRoots n`. -/
theorem qMetallicGamma_sq {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ dominantRoots n) :
    (2 * ζ * qMetallicGamma n ζ) ^ 2 = (1 - ζ + ζ ^ 2) * ζ * (-deriv (evalQ n) ζ) := by
  have hQζ := ((mem_dominantRoots_iff hn).mp hζ).1
  have hζ0 := mem_dominantRoots_ne_zero hn hζ
  let G : ℂ → ℂ := fun w ↦ (nonDomPoly n).eval w * ∏ η ∈ (dominantRoots n).erase ζ, (1 - w / η)
  have hG_sq : (2 * ζ * qMetallicGamma n ζ) ^ 2 = G ζ := by
    rw [qMetallicGamma_def, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hζ0), nonSingleFactor_def,
      mul_pow, nonDomSqrt_sq hn ζ, ← Finset.prod_pow]; simp_rw [cpow_half_sq']; rfl
  have hG_diff : DifferentiableAt ℂ G ζ := (Polynomial.differentiableAt (nonDomPoly n)).mul
    (differentiableAt_finset_prod_complex _ _ ζ fun η _ ↦
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const η))
  have hdP1 : HasDerivAt (evalP n) (-(1 / ζ) * G ζ) ζ := by
    rw [show evalP n = fun w ↦ (1 - w / ζ) * G w from funext fun w ↦ by
      rw [evalP_eq_prod_mul_nonDomPoly hn w, ← Finset.mul_prod_erase _ _ hζ]; simp only [G]; ring]
    simpa [div_self hζ0] using
      (by simpa using (hasDerivAt_const ζ (1 : ℂ)).fun_sub ((hasDerivAt_id ζ).div_const ζ) :
        HasDerivAt (fun w : ℂ ↦ 1 - w / ζ) (-(1 / ζ)) ζ).fun_mul hG_diff.hasDerivAt
  have hdP2 : HasDerivAt (evalP n) ((1 - ζ + ζ ^ 2) * deriv (evalQ n) ζ) ζ := by
    have hQ_diff : DifferentiableAt ℂ (evalQ n) ζ := by
      rw [show evalQ n = fun w ↦ Polynomial.aeval w (qMetallicQ n) from funext (evalQ_def n)]
      exact (differentiable_aeval_int (qMetallicQ n)).differentiableAt
    rw [show evalP n = fun w ↦ (1 - w + w ^ 2) * evalQ n w from funext (evalP_eq_mul_evalQ hn)]
    simpa [hQζ, two_mul] using (((hasDerivAt_const ζ (1 : ℂ)).fun_sub (hasDerivAt_id ζ)).fun_add
      ((hasDerivAt_id ζ).fun_pow 2)).fun_mul hQ_diff.hasDerivAt
  have hmul : -G ζ = ζ * ((1 - ζ + ζ ^ 2) * deriv (evalQ n) ζ) := by
    have := congr_arg (ζ * ·) (hdP1.unique hdP2)
    rwa [show ζ * (-(1 / ζ) * G ζ) = -G ζ by field_simp] at this
  rw [hG_sq]; linear_combination -hmul

/-- `qMetallicGamma n ζ` is nonzero for every dominant root `ζ`. -/
theorem qMetallicGamma_ne_zero {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ dominantRoots n) :
    qMetallicGamma n ζ ≠ 0 := fun h0 ↦ by
  have hsq := qMetallicGamma_sq hn hζ; rw [h0, mul_zero, zero_pow two_ne_zero] at hsq
  have hQζ := ((mem_dominantRoots_iff hn).mp hζ).1
  exact mul_ne_zero (mul_ne_zero (fun hc ↦ evalQ_ne_zero_of_cyclotomic hn hc hQζ)
    (mem_dominantRoots_ne_zero hn hζ))
    (neg_ne_zero.mpr (deriv_evalQ_ne_zero_of_evalQ_eq_zero hn hQζ)) hsq.symm

/-- Conjugation symmetry `γ_{\bar{ζ}} = \overline{γ_ζ}` for dominant roots `ζ`. -/
theorem qMetallicGamma_conj {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ dominantRoots n) :
    qMetallicGamma n (starRingEnd ℂ ζ) = starRingEnd ℂ (qMetallicGamma n ζ) := by
  obtain ⟨R, hR_gt, _, hne⟩ := exists_radius_gt_qMetallicRadius_nonDomPoly_ne_zero hn
  have hnormζ := ((mem_dominantRoots_iff hn).mp hζ).2
  have hζR : ζ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hnormζ]; exact hR_gt
  have hmem : ∀ {a b η : ℂ}, b = starRingEnd ℂ a → η ∈ (dominantRoots n).erase a →
      starRingEnd ℂ η ∈ (dominantRoots n).erase b := fun hb hη ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ (Finset.mem_erase.mp hη).1 (by simpa [hb] using congr_arg (starRingEnd ℂ) h),
      (mem_dominantRoots_conj_iff hn).mpr (Finset.mem_erase.mp hη).2⟩
  rw [qMetallicGamma_def, qMetallicGamma_def, nonSingleFactor_def, nonSingleFactor_def,
    nonDomSqrt_conj hn hne hζR, map_div₀, map_mul, map_mul, map_ofNat, map_prod]
  congr 1; congr 1
  refine Finset.prod_bij (fun η _ ↦ starRingEnd ℂ η) (fun _ ↦ hmem (by simp))
    (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h)
    (fun η hη ↦ ⟨starRingEnd ℂ η, hmem rfl hη, by simp⟩) fun η hη ↦ ?_
  rw [Finset.mem_erase] at hη; have hη' := (mem_dominantRoots_conj_iff hn).mpr hη.2
  have hslit := one_sub_div_mem_slitPlane_of_norm_le (mem_dominantRoots_ne_zero hn hη')
    (by rw [hnormζ, ((mem_dominantRoots_iff hn).mp hη').2])
    (fun h ↦ hη.1 (by simpa using congr_arg (starRingEnd ℂ) h.symm))
  simpa [map_sub, map_one, map_div₀] using conj_cpow_half_of_slitPlane hslit

/-- Radial-limit characterization: `γ_ζ` is the canonical analytic-continuation branch of
`√P_n(t ζ) / (2 ζ √(1 - t))` as `t → 1⁻` along the radius `[0, ζ)`. -/
theorem qMetallicGamma_eq_radial_limit {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ dominantRoots n) :
    Tendsto
      (fun t : ℝ ↦ qMetallicSqrt n ((t : ℂ) * ζ) / (2 * ζ * ((1 - (t : ℂ)) ^ (1 / 2 : ℂ))))
      (𝓝[<] 1) (𝓝 (qMetallicGamma n ζ)) := by
  obtain ⟨R, hR_gt, _, hne⟩ := exists_radius_gt_qMetallicRadius_nonDomPoly_ne_zero hn
  have hnormζ := ((mem_dominantRoots_iff hn).mp hζ).2
  have hζR : ζ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hnormζ]; exact hR_gt
  have hcont : ContinuousAt (fun z : ℂ ↦ nonSingleFactor n ζ z / (2 * ζ)) ζ :=
    (((differentiableOn_nonDomSqrt hn hne).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds hζR)).mul (differentiableAt_finset_prod_complex _ _ ζ fun η hη ↦
        differentiableAt_one_sub_div_cpow (one_sub_div_mem_slitPlane_of_norm_le
          (mem_dominantRoots_ne_zero hn (Finset.mem_erase.mp hη).2)
          (by rw [hnormζ, ((mem_dominantRoots_iff hn).mp (Finset.mem_erase.mp hη).2).2])
          (Finset.mem_erase.mp hη).1.symm)).continuousAt).div_const (2 * ζ)
  have htz : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
    simpa using ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mul
      (tendsto_const_nhds (x := ζ))).mono_left nhdsWithin_le_nhds
  refine (hcont.tendsto.comp htz).congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have hcp_ne : ((1 : ℂ) - (t : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    simp at hre; linarith [show t < 1 from ht]
  dsimp only [Function.comp_def]
  rw [show qMetallicSqrt n ((t : ℂ) * ζ) =
      nonSingleFactor n ζ ((t : ℂ) * ζ) * ((1 : ℂ) - (t : ℂ)) ^ (1 / 2 : ℂ) by
    rw [qMetallicSqrt_def, nonSingleFactor_def, ← Finset.mul_prod_erase _ _ hζ,
      mul_div_cancel_right₀ _ (mem_dominantRoots_ne_zero hn hζ)]; ring,
    mul_div_mul_right _ _ hcp_ne]

/-! ### 3. Elementary `multichoose` Asymptotics via Stirling -/

private theorem rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := by
  rw [Real.rpow_neg hx.le, one_div]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]; norm_num

private theorem stirlingSeq_le_sqrt_pi_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hdiff : ∀ m : ℕ, Real.log (Stirling.stirlingSeq (k0 + 1)) -
      Real.log (Stirling.stirlingSeq (m + (k0 + 1))) ≤
      (1 / 12 : ℝ) * (1 / ((k0 + 1 : ℕ) : ℝ) - 1 / ((m + (k0 + 1) : ℕ) : ℝ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (m + (k0 + 1))
      have : (0 : ℝ) < ((m + (k0 + 1) : ℕ) : ℝ) := by positivity
      have : (0 : ℝ) < ((m + (k0 + 1) + 1 : ℕ) : ℝ) := by positivity
      have heq : (1 : ℝ) / (12 * ((m + (k0 + 1) : ℕ) : ℝ) * (((m + (k0 + 1) : ℕ) : ℝ) + 1)) =
          (1 / 12 : ℝ) * (1 / ((m + (k0 + 1) : ℕ) : ℝ) - 1 / ((m + (k0 + 1) + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [show m + 1 + (k0 + 1) = m + (k0 + 1) + 1 by omega]; linarith
  have hlog := le_of_tendsto (b := 1 / (12 * ((k0 + 1 : ℕ) : ℝ)))
    (tendsto_const_nhds (x := Real.log (Stirling.stirlingSeq (k0 + 1))) |>.sub
      ((Real.continuousAt_log (by positivity)).tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat (k0 + 1)))))
    (Eventually.of_forall fun m ↦ by
      have h12 : (1 / 12 : ℝ) * (1 / ((k0 + 1 : ℕ) : ℝ) - 1 / ((m + (k0 + 1) : ℕ) : ℝ)) =
          1 / (12 * ((k0 + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + (k0 + 1) : ℕ) : ℝ)) := by ring
      have hnn : (0 : ℝ) ≤ 1 / (12 * ((m + (k0 + 1) : ℕ) : ℝ)) := by positivity
      dsimp only [Function.comp_def]; linarith [hdiff m])
  simpa [Real.exp_log (Stirling.stirlingSeq'_pos k0), Real.exp_add,
    Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)]
    using Real.exp_le_exp.mpr (show Real.log (Stirling.stirlingSeq (k0 + 1)) ≤
      Real.log (Real.sqrt Real.pi) + 1 / (12 * ((k0 + 1 : ℕ) : ℝ)) by linarith)

private theorem centralBinom_div_four_pow_eq_stirling {l : ℕ} (hl : 1 ≤ l) :
    ((2 * l).choose l : ℝ) / (4 : ℝ) ^ l =
      Stirling.stirlingSeq (2 * l) / (Stirling.stirlingSeq l) ^ 2 / Real.sqrt l := by
  have hch : (l ! : ℝ) ^ 2 * ((2 * l).choose l : ℝ) = ((2 * l)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
    rw [show 2 * l - l = l by omega] at h
    have hR : ((2 * l).choose l : ℝ) * (l ! : ℝ) * (l ! : ℝ) = ((2 * l)! : ℝ) := by exact_mod_cast h
    linarith [show (l ! : ℝ) ^ 2 * ((2 * l).choose l : ℝ) =
      ((2 * l).choose l : ℝ) * (l ! : ℝ) * (l ! : ℝ) by ring]
  have hl_pos : (0 : ℝ) < l := by positivity
  have h2l_pow : (((2 * l : ℕ) : ℝ) / Real.exp 1) ^ (2 * l) =
      (4 : ℝ) ^ l * (((l : ℝ) / Real.exp 1) ^ l) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul', sq]
  have hsqrt4 : Real.sqrt (2 * ((2 * l : ℕ) : ℝ)) = 2 * Real.sqrt l := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) * (2 * (l : ℝ)) = 2 ^ 2 * l by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  have : ((l : ℝ) / Real.exp 1) ^ l ≠ 0 :=
    pow_ne_zero l (div_ne_zero hl_pos.ne' (Real.exp_ne_zero 1))
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, hsqrt4, h2l_pow, div_pow (l ! : ℝ), mul_pow,
    Real.sq_sqrt (by positivity), ← hch]; field_simp; rw [Real.sq_sqrt hl_pos.le]

private theorem abs_centralBinom_div_four_pow_sub_le {l : ℕ} (hl : 1 ≤ l) :
    |((2 * l).choose l : ℝ) / (4 : ℝ) ^ l - 1 / Real.sqrt (Real.pi * l)| ≤
      (1 / (4 * Real.sqrt Real.pi)) * (l : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hl_pos : (0 : ℝ) < l := by positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hpi := Real.pi_pos; have hspi := Real.sqrt_pos.mpr hpi; have hsl := Real.sqrt_pos.mpr hl_pos
  have hlo_l := Stirling.sqrt_pi_le_stirlingSeq (by omega : l ≠ 0)
  have hlo_2l := Stirling.sqrt_pi_le_stirlingSeq (by omega : 2 * l ≠ 0)
  have hhi_l := stirlingSeq_le_sqrt_pi_mul_exp hl
  have hhi_2l := stirlingSeq_le_sqrt_pi_mul_exp (by omega : 1 ≤ 2 * l)
  set Q := Stirling.stirlingSeq (2 * l) / (Stirling.stirlingSeq l) ^ 2
  have hQ_hi : Q ≤ (1 / Real.sqrt Real.pi) * Real.exp (1 / (24 * (l : ℝ))) := by
    rw [show (1 : ℝ) / (12 * ((2 * l : ℕ) : ℝ)) = 1 / (24 * (l : ℝ)) by push_cast; ring] at hhi_2l
    refine (div_le_div₀ (by positivity) hhi_2l hpi
      (by simpa [Real.sq_sqrt hpi.le] using sq_le_sq' (by linarith) hlo_l)).trans_eq ?_
    field_simp; rw [Real.sq_sqrt hpi.le]
  have hQ_lo : (1 / Real.sqrt Real.pi) * Real.exp (-(1 / (6 * (l : ℝ)))) ≤ Q := by
    have hsq_hi : (Stirling.stirlingSeq l) ^ 2 ≤ Real.pi * Real.exp (1 / (6 * (l : ℝ))) :=
      (sq_le_sq' (by linarith [mul_pos hspi (Real.exp_pos (1 / (12 * (l : ℝ))))]) hhi_l).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hpi.le, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
    refine (show (1 / Real.sqrt Real.pi) * Real.exp (-(1 / (6 * (l : ℝ)))) =
      Real.sqrt Real.pi / (Real.pi * Real.exp (1 / (6 * (l : ℝ)))) by
        rw [Real.exp_neg]; field_simp; rw [Real.sq_sqrt hpi.le]).trans_le
      (div_le_div₀ (hspi.le.trans hlo_2l) hlo_2l (sq_pos_of_pos (lt_of_lt_of_le hspi hlo_l)) hsq_hi)
  have hexp_hi : Real.exp (1 / (24 * (l : ℝ))) - 1 ≤ 1 / (4 * (l : ℝ)) := by
    have hpos : 0 < 1 - 1 / (24 * (l : ℝ)) := by
      have hle : 1 / (24 * (l : ℝ)) ≤ 1 / (24 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hinv : Real.exp (1 / (24 * (l : ℝ))) ≤ (1 - 1 / (24 * (l : ℝ)))⁻¹ := by
      rw [← inv_inv (Real.exp _), ← Real.exp_neg]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-(1 / (24 * (l : ℝ))))])
    have hge1 : 1 ≤ (1 - 1 / (24 * (l : ℝ))) * (1 / (4 * (l : ℝ)) + 1) := by
      rw [show (1 - 1 / (24 * (l : ℝ))) * (1 / (4 * (l : ℝ)) + 1) =
        1 + (5 * (l : ℝ) - 1 / 4) / (24 * (l : ℝ) ^ 2) by field_simp; ring]
      have hdiv : 0 ≤ (5 * (l : ℝ) - 1 / 4) / (24 * (l : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hpos2 : (0 : ℝ) < 1 / (4 * (l : ℝ)) + 1 := by positivity
    have hinv2 : (1 - 1 / (24 * (l : ℝ)))⁻¹ ≤ 1 / (4 * (l : ℝ)) + 1 :=
      (inv_le_comm₀ hpos hpos2).mpr ((inv_le_iff_one_le_mul₀ hpos2).mpr (by linarith))
    linarith
  have hexp_lo : 1 - Real.exp (-(1 / (6 * (l : ℝ)))) ≤ 1 / (4 * (l : ℝ)) := by
    have hle1 : -(1 / (6 * (l : ℝ))) + 1 ≤ Real.exp (-(1 / (6 * (l : ℝ)))) :=
      Real.add_one_le_exp _
    have hle2 : 1 / (6 * (l : ℝ)) ≤ 1 / (4 * (l : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hQ_abs : |Q - 1 / Real.sqrt Real.pi| ≤ (1 / Real.sqrt Real.pi) * (1 / (4 * (l : ℝ))) :=
    abs_le.mpr ⟨by nlinarith [one_div_pos.mpr hspi], by nlinarith [one_div_pos.mpr hspi]⟩
  rw [centralBinom_div_four_pow_eq_stirling hl, Real.sqrt_mul hpi.le,
    show 1 / (Real.sqrt Real.pi * Real.sqrt l) = (1 / Real.sqrt Real.pi) / Real.sqrt l by ring,
    ← sub_div, abs_div, abs_of_pos hsl, rpow_neg_three_halves_eq hl_pos]
  exact (div_le_div_of_nonneg_right hQ_abs hsl.le).trans_eq (by ring)

private theorem abs_centralBinom_div_four_pow_le {l : ℕ} (hl : 1 ≤ l) :
    |((2 * l).choose l : ℝ) / (4 : ℝ) ^ l| ≤
      (5 / (4 * Real.sqrt Real.pi)) * (l : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hl_pos : (0 : ℝ) < l := by positivity
  have htri := abs_add_le (((2 * l).choose l : ℝ) / (4 : ℝ) ^ l - 1 / Real.sqrt (Real.pi * l))
    (1 / Real.sqrt (Real.pi * l)); rw [sub_add_cancel] at htri
  have h2 : |1 / Real.sqrt (Real.pi * l)| = (1 / Real.sqrt Real.pi) * (l : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_pos (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hl_pos.le,
      ← Real.sqrt_eq_rpow]; ring
  have h3 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl : (1 : ℝ) ≤ l)
    (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ))
  exact (htri.trans (add_le_add ((abs_centralBinom_div_four_pow_sub_le hl).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))) h2.le)).trans_eq (by ring)

private theorem multichoose_eq_prod_div_fact {K : Type*} [Field K] [CharZero K] (α : K) (l : ℕ) :
    Ring.multichoose α l = (∏ j ∈ Finset.range l, (α + (j : K))) / (l ! : K) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr l.factorial_ne_zero), mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  induction l with
  | zero => simp
  | succ l ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private theorem multichoose_half_eq_centralBinom (l : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) l = ((2 * l).choose l : ℝ) / (4 : ℝ) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hstep : ((l + 1 : ℕ) : ℝ) * ((2 * (l + 1)).choose (l + 1) : ℝ) =
        2 * (2 * (l : ℝ) + 1) * ((2 * l).choose l : ℝ) := by
      have h := Nat.succ_mul_centralBinom_succ l
      simp only [Nat.centralBinom_eq_two_mul_choose] at h; exact_mod_cast h
    have : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have : (4 : ℝ) ^ l ≠ 0 := by positivity
    have hmc : ((l + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) (l + 1) =
        (1 / 2 + (l : ℝ)) * Ring.multichoose (1 / 2 : ℝ) l := by
      rw [multichoose_eq_prod_div_fact, multichoose_eq_prod_div_fact, Finset.prod_range_succ,
        Nat.factorial_succ, Nat.cast_mul]; field_simp
    apply mul_left_cancel₀ (by positivity : ((l + 1 : ℕ) : ℝ) ≠ 0)
    rw [hmc, ih, pow_succ, show (1 / 2 + (l : ℝ)) * (((2 * l).choose l : ℝ) / (4 : ℝ) ^ l) =
      (2 * (2 * (l : ℝ) + 1) * ((2 * l).choose l : ℝ)) / ((4 : ℝ) ^ l * 4) by field_simp; ring,
      ← hstep]; ring

/-- Exact algebraic identity `multichoose (-1/2) l = -(1 / (2l - 1)) * (C(2l, l) / 4^l)`
for `l ≥ 1`. -/
theorem multichoose_neg_half_eq {l : ℕ} (hl : 1 ≤ l) :
    Ring.multichoose (-(1 / 2 : ℝ)) l =
      -(1 / (2 * (l : ℝ) - 1)) * (((2 * l).choose l : ℝ) / (4 : ℝ) ^ l) := by
  rw [← multichoose_half_eq_centralBinom l, multichoose_eq_prod_div_fact,
    multichoose_eq_prod_div_fact]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Finset.prod_range_succ', Finset.prod_range_succ,
    Finset.prod_congr rfl fun k _ ↦ show -(1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) = 1 / 2 + (k : ℝ) by
      push_cast; ring]
  have : 2 * ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
  have : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  field_simp; push_cast; ring

/-- Exact algebraic identity
`multichoose (-3/2) l = (3 / ((2l - 1)(2l - 3))) * (C(2l, l) / 4^l)` for `l ≥ 2`. -/
theorem multichoose_neg_three_halves_eq {l : ℕ} (hl : 2 ≤ l) :
    Ring.multichoose (-(3 / 2 : ℝ)) l =
      (3 / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) - 3))) * (((2 * l).choose l : ℝ) / (4 : ℝ) ^ l) := by
  rw [← multichoose_half_eq_centralBinom l, multichoose_eq_prod_div_fact,
    multichoose_eq_prod_div_fact]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  rw [Finset.prod_range_succ', Finset.prod_range_succ', Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_congr rfl fun k _ ↦
      show -(3 / 2 : ℝ) + (((k + 1) + 1 : ℕ) : ℝ) = 1 / 2 + (k : ℝ) by push_cast; ring]
  have : 2 * ((m + 2 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
  have : 2 * ((m + 2 : ℕ) : ℝ) - 3 ≠ 0 := by push_cast; linarith
  have : ((m + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 2).factorial_ne_zero
  field_simp; push_cast; ring

private theorem ofReal_multichoose (α : ℝ) (l : ℕ) :
    Complex.ofReal (Ring.multichoose α l) = Ring.multichoose (Complex.ofReal α) l := by
  rw [multichoose_eq_prod_div_fact (K := ℝ), multichoose_eq_prod_div_fact (K := ℂ)]; simp

private theorem inv_sq_mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    (1 / x ^ 2) * x ^ (-(1 / 2 : ℝ)) = x ^ (-(5 / 2 : ℝ)) := by
  rw [show 1 / x ^ 2 = x ^ (-2 : ℝ) by rw [Real.rpow_neg hx.le, Real.rpow_two, one_div],
    ← Real.rpow_add hx]; norm_num

/-- Sharp Stirling error estimate for `Ring.multichoose (-(1 / 2 : ℂ)) l`:
`multichoose (-1/2) l = -1 / (2 √π) * l^(-3/2) + O(l^(-5/2))`. -/
theorem isBigO_multichoose_neg_half :
    (fun l : ℕ ↦ Ring.multichoose (-(1 / 2 : ℂ)) l -
      (-1 / (2 * (Real.sqrt Real.pi : ℂ))) * (l : ℂ) ^ (-(3 / 2 : ℂ))) =O[atTop]
      (fun l : ℕ ↦ (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hspi := Real.sqrt_pos.mpr Real.pi_pos
  refine IsBigO.of_bound (1 / Real.sqrt Real.pi) ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl_pos : (0 : ℝ) < l := by positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2l : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  rw [show Ring.multichoose (-(1 / 2 : ℂ)) l = Complex.ofReal (Ring.multichoose (-(1 / 2 : ℝ)) l)
      by rw [ofReal_multichoose]; congr 1; push_cast; ring,
    show (l : ℂ) ^ (-(3 / 2 : ℂ)) = Complex.ofReal ((l : ℝ) ^ (-(3 / 2 : ℝ))) by
      rw [Complex.ofReal_cpow hl_pos.le]; congr 1; push_cast; ring,
    show (-1 / (2 * (Real.sqrt Real.pi : ℂ))) = Complex.ofReal (-1 / (2 * Real.sqrt Real.pi)) by
      push_cast; ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hl_pos _), multichoose_neg_half_eq hl]
  set c := ((2 * l).choose l : ℝ) / (4 : ℝ) ^ l
  have hsplit : -(1 / (2 * (l : ℝ) - 1)) * c -
      -1 / (2 * Real.sqrt Real.pi) * (l : ℝ) ^ (-(3 / 2 : ℝ)) =
      -(1 / (2 * (l : ℝ))) * (c - 1 / Real.sqrt (Real.pi * l)) -
        (1 / (2 * (l : ℝ) * (2 * (l : ℝ) - 1))) * c := by
    rw [rpow_neg_three_halves_eq hl_pos, Real.sqrt_mul Real.pi_pos.le]; field_simp; ring
  have ht1 : |-(1 / (2 * (l : ℝ))) * (c - 1 / Real.sqrt (Real.pi * l))| ≤
      (1 / (8 * Real.sqrt Real.pi)) * (l : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hpow : (1 / (2 * (l : ℝ))) * (l : ℝ) ^ (-(3 / 2 : ℝ)) =
        (1 / 2) * (l : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [show 1 / (2 * (l : ℝ)) = (1 / 2) * (l : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; ring,
        mul_assoc, ← Real.rpow_add hl_pos]; norm_num
    exact (mul_le_mul_of_nonneg_left (abs_centralBinom_div_four_pow_sub_le hl)
      (by positivity)).trans_eq (by rw [mul_left_comm, hpow]; ring)
  have ht2 : |(1 / (2 * (l : ℝ) * (2 * (l : ℝ) - 1))) * c| ≤
      (5 / (8 * Real.sqrt Real.pi)) * (l : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul (one_div_le_one_div_of_le (by positivity) (by nlinarith :
        2 * (l : ℝ) ^ 2 ≤ 2 * (l : ℝ) * (2 * (l : ℝ) - 1)))
      (abs_centralBinom_div_four_pow_le hl) (abs_nonneg c) (by positivity)).trans_eq (by
        rw [show 1 / (2 * (l : ℝ) ^ 2) * (5 / (4 * Real.sqrt Real.pi) * (l : ℝ) ^ (-(1 / 2 : ℝ))) =
          (5 / (8 * Real.sqrt Real.pi)) * ((1 / (l : ℝ) ^ 2) * (l : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
          inv_sq_mul_rpow_neg_half hl_pos])
  rw [hsplit]
  have htri := abs_sub (-(1 / (2 * (l : ℝ))) * (c - 1 / Real.sqrt (Real.pi * l)))
    ((1 / (2 * (l : ℝ) * (2 * (l : ℝ) - 1))) * c)
  have hsum_c : (1 / (8 * Real.sqrt Real.pi)) + (5 / (8 * Real.sqrt Real.pi)) ≤
      1 / Real.sqrt Real.pi := by
    have : (1 / (8 * Real.sqrt Real.pi)) + (5 / (8 * Real.sqrt Real.pi)) =
        (3 / 4) * (1 / Real.sqrt Real.pi) := by ring
    linarith [one_div_pos.mpr hspi]
  nlinarith [Real.rpow_nonneg hl_pos.le (-(5 / 2 : ℝ))]

/-- Asymptotic bound `Ring.multichoose (-(3 / 2 : ℂ)) l = O(l^(-5/2))`. -/
theorem isBigO_multichoose_neg_three_halves :
    (fun l : ℕ ↦ Ring.multichoose (-(3 / 2 : ℂ)) l) =O[atTop]
      (fun l : ℕ ↦ (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  refine IsBigO.of_bound (15 / (2 * Real.sqrt Real.pi)) ?_
  filter_upwards [eventually_ge_atTop 2] with l hl
  have hl_pos : (0 : ℝ) < l := by positivity
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h2l1 : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  have h2l3 : (0 : ℝ) < 2 * (l : ℝ) - 3 := by linarith
  rw [show Ring.multichoose (-(3 / 2 : ℂ)) l = Complex.ofReal (Ring.multichoose (-(3 / 2 : ℝ)) l)
      by rw [ofReal_multichoose]; congr 1; push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hl_pos _), multichoose_neg_three_halves_eq hl, abs_mul,
    abs_of_pos (by positivity)]
  have hden_le : 3 / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) - 3)) ≤ 6 * (1 / (l : ℝ) ^ 2) := by
    rw [show (6 : ℝ) * (1 / (l : ℝ) ^ 2) = 6 / (l : ℝ) ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (mul_le_mul hden_le (abs_centralBinom_div_four_pow_le (by omega)) (abs_nonneg _)
    (by positivity)).trans_eq (by
      rw [show 6 * (1 / (l : ℝ) ^ 2) * (5 / (4 * Real.sqrt Real.pi) * (l : ℝ) ^ (-(1 / 2 : ℝ))) =
        (15 / (2 * Real.sqrt Real.pi)) * ((1 / (l : ℝ) ^ 2) * (l : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
        inv_sq_mul_rpow_neg_half hl_pos])

/-! ### 4. Darboux 3-Derivative Transfer and Theorem 5.2(1) (`\eqref{asymp-gen}`) -/

/-- Subleading singular amplitude `δ_ζ = -ζ * (nonSingleFactor n ζ · / (2 ·))'(ζ)` at `ζ`. -/
noncomputable def qMetallicDelta (n : ℕ) (ζ : ℂ) : ℂ :=
  -ζ * deriv (fun w : ℂ ↦ nonSingleFactor n ζ w / (2 * w)) ζ

/-- Definitional unfolding of `qMetallicDelta`. -/
theorem qMetallicDelta_def (n : ℕ) (ζ : ℂ) :
    qMetallicDelta n ζ = -ζ * deriv (fun w : ℂ ↦ nonSingleFactor n ζ w / (2 * w)) ζ := by rfl

/-- Singular-subtracted remainder `E_n(z)` of `Φ_n(z)` with `C^{5/2}`-type singularities at the
dominant roots `ζ ∈ dominantRoots n`. -/
noncomputable def qMetallicRemainder (n : ℕ) (z : ℂ) : ℂ :=
  qMetallicHolomorphic n z - ∑ ζ ∈ dominantRoots n,
    (qMetallicGamma n ζ * (1 - z / ζ) ^ (1 / 2 : ℂ) +
      qMetallicDelta n ζ * (1 - z / ζ) ^ (3 / 2 : ℂ))

/-- Definitional unfolding of `qMetallicRemainder`. -/
theorem qMetallicRemainder_def (n : ℕ) (z : ℂ) :
    qMetallicRemainder n z = qMetallicHolomorphic n z - ∑ ζ ∈ dominantRoots n,
      (qMetallicGamma n ζ * (1 - z / ζ) ^ (1 / 2 : ℂ) +
        qMetallicDelta n ζ * (1 - z / ζ) ^ (3 / 2 : ℂ)) := by rfl

private theorem differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

private theorem norm_cpow_ofReal {w : ℂ} {s : ℝ} (hw : w ≠ 0) : ‖w ^ (s : ℂ)‖ = ‖w‖ ^ s := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private theorem isOpen_slitPlane_div (ζ : ℂ) : IsOpen {w : ℂ | 1 - w / ζ ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_id.div_const ζ))

private theorem contDiffAt_one_sub_div_cpow {ζ z s : ℂ} (hz : 1 - z / ζ ∈ Complex.slitPlane)
    (k : ℕ) : ContDiffAt ℂ (k : ℕ) (fun w : ℂ ↦ (1 - w / ζ) ^ s) z :=
  ((show DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w / ζ) ^ s) {w | 1 - w / ζ ∈ Complex.slitPlane} from
    fun _ hw ↦ (differentiableAt_one_sub_div_cpow hw).differentiableWithinAt).contDiffOn
      (isOpen_slitPlane_div ζ) (n := (k : ℕ))).contDiffAt ((isOpen_slitPlane_div ζ).mem_nhds hz)

private theorem iteratedDeriv_one_sub_div_cpow {ζ z : ℂ} (hz : 1 - z / ζ ∈ Complex.slitPlane)
    (s : ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - w / ζ) ^ s) z =
      (-ζ⁻¹) ^ k * (∏ i ∈ Finset.range k, (s - i)) * (1 - z / ζ) ^ (s - k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun w : ℂ ↦ (1 - w / ζ) ^ s) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (-ζ⁻¹ * s) * (1 - w / ζ) ^ (s - 1) := by
      filter_upwards [(isOpen_slitPlane_div ζ).mem_nhds hz] with w hw
      have hd : HasDerivAt (fun u : ℂ ↦ 1 - u / ζ) (-ζ⁻¹) w := by
        simpa [one_div] using (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).div_const ζ)
      rw [(hd.cpow_const hw).deriv]; ring
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih (s - 1)]
    have hprod : s * ∏ i ∈ Finset.range k, (s - 1 - (i : ℂ)) =
        ∏ i ∈ Finset.range (k + 1), (s - (i : ℂ)) := by
      rw [Finset.prod_range_succ']
      simpa [mul_comm, sub_sub] using
        congr_arg (· * s) (Finset.prod_congr rfl fun i _ ↦ by ring)
    rw [show s - 1 - (k : ℂ) = s - ((k + 1 : ℕ) : ℂ) by push_cast; ring, pow_succ']
    linear_combination ((-ζ⁻¹) ^ k * (-ζ⁻¹) * (1 - z / ζ) ^ (s - ((k + 1 : ℕ) : ℂ))) * hprod

private theorem taylorCoeff_one_sub_div_cpow (ζ s : ℂ) (l : ℕ) :
    iteratedDeriv l (fun w : ℂ ↦ (1 - w / ζ) ^ s) 0 / (l ! : ℂ) =
      Ring.multichoose (-s) l * ζ⁻¹ ^ l := by
  rw [iteratedDeriv_one_sub_div_cpow (by simp [Complex.one_mem_slitPlane]), zero_div, sub_zero,
    Complex.one_cpow, mul_one, multichoose_eq_prod_div_fact]
  have hprod : (-1 : ℂ) ^ l * ∏ i ∈ Finset.range l, (s - (i : ℂ)) =
      ∏ i ∈ Finset.range l, (-s + (i : ℂ)) := by
    rw [show (-1 : ℂ) ^ l = ∏ _ ∈ Finset.range l, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [show (-ζ⁻¹) ^ l = (-1 : ℂ) ^ l * ζ⁻¹ ^ l by rw [← mul_pow]; simp]
  linear_combination (ζ⁻¹ ^ l / (l ! : ℂ)) * hprod

private theorem one_sub_div_slitPlane_of_ball {n : ℕ} (hn : 1 ≤ n) {ζ z : ℂ}
    (hζ : ζ ∈ dominantRoots n) (hz : z ∈ Metric.ball (0 : ℂ) (qMetallicRadius n)) :
    1 - z / ζ ∈ Complex.slitPlane :=
  one_sub_div_mem_slitPlane_of_norm_le (mem_dominantRoots_ne_zero hn hζ)
    (((mem_dominantRoots_iff hn).mp hζ).2 ▸ (by simpa using hz : ‖z‖ < _).le)
    fun h ↦ (by simpa using hz : ‖z‖ < _).ne (by rw [h, ((mem_dominantRoots_iff hn).mp hζ).2])

private theorem differentiableAt_singSum {n : ℕ} {s : Finset ℂ} {z : ℂ}
    (h : ∀ η ∈ s, 1 - z / η ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w ↦ ∑ η ∈ s, (qMetallicGamma n η * (1 - w / η) ^ (1 / 2 : ℂ) +
      qMetallicDelta n η * (1 - w / η) ^ (3 / 2 : ℂ))) z :=
  DifferentiableAt.fun_sum fun η hη ↦
    ((differentiableAt_one_sub_div_cpow (h η hη)).const_mul _).fun_add
      ((differentiableAt_one_sub_div_cpow (h η hη)).const_mul _)

private theorem differentiableOn_qMetallicRemainder {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ (qMetallicRemainder n) (Metric.ball (0 : ℂ) (qMetallicRadius n)) :=
  (differentiableOn_qMetallicHolomorphic hn).sub fun _ hz ↦
    (differentiableAt_singSum fun _ hζ ↦
      one_sub_div_slitPlane_of_ball hn hζ hz).differentiableWithinAt

private theorem local_bound_iteratedDeriv_three_qMetallicRemainder {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR_gt : qMetallicRadius n < R)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, (nonDomPoly n).eval z ≠ 0)
    {ζ : ℂ} (hζ : ζ ∈ dominantRoots n) :
    ∃ ε > 0, ∃ M > 0, ∀ z ∈ Metric.ball ζ ε ∩ Metric.ball (0 : ℂ) (qMetallicRadius n),
      ‖iteratedDeriv 3 (qMetallicRemainder n) z‖ ≤ M * (1 + ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ))) := by
  have hζ0 := mem_dominantRoots_ne_zero hn hζ; have hnormζ := ((mem_dominantRoots_iff hn).mp hζ).2
  have hU_open : IsOpen (Metric.ball (0 : ℂ) R ∩ {w : ℂ | w ≠ 0} ∩
      ⋂ η ∈ (dominantRoots n).erase ζ, {w : ℂ | 1 - w / η ∈ Complex.slitPlane}) :=
    (Metric.isOpen_ball.inter isOpen_ne).inter
      (isOpen_biInter_finset fun η _ ↦ isOpen_slitPlane_div η)
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU_open ζ
    ⟨⟨by rw [Metric.mem_ball, dist_zero_right, hnormζ]; exact hR_gt, hζ0⟩, by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro η hη; rw [Finset.mem_erase] at hη
      exact one_sub_div_mem_slitPlane_of_norm_le (mem_dominantRoots_ne_zero hn hη.2)
        (by rw [hnormζ, ((mem_dominantRoots_iff hn).mp hη.2).2]) hη.1.symm⟩
  let V : ℂ → ℂ := fun w ↦ nonSingleFactor n ζ w / (2 * w)
  have hV_diff : DifferentiableOn ℂ V (Metric.ball ζ δ) := fun w hw ↦
    ((((differentiableOn_nonDomSqrt hn hne).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hball_sub hw).1.1)).mul (differentiableAt_finset_prod_complex
        _ _ w fun η hη ↦ differentiableAt_one_sub_div_cpow
          ((by simpa using (hball_sub hw).2 : ∀ η' ∈ (dominantRoots n).erase ζ,
            1 - w / η' ∈ Complex.slitPlane) η hη))).div
      (differentiableAt_id.const_mul 2) (mul_ne_zero two_ne_zero (hball_sub hw).1.2)
    ).differentiableWithinAt
  let W : ℂ → ℂ := fun w ↦ ζ ^ 2 * dslope (dslope V ζ) ζ w
  have hW_diff : DifferentiableOn ℂ W (Metric.ball ζ δ) := by
    have hnhds : Metric.ball ζ δ ∈ 𝓝 ζ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
    exact ((Complex.differentiableOn_dslope hnhds).mpr
      ((Complex.differentiableOn_dslope hnhds).mpr hV_diff)).const_mul (ζ ^ 2)
  have hV_exp : ∀ w : ℂ, V w = qMetallicGamma n ζ + qMetallicDelta n ζ * (1 - w / ζ) +
      (1 - w / ζ) ^ 2 * W w := fun w ↦ by
    have h1 := sub_smul_dslope V ζ w; have h2 := sub_smul_dslope (dslope V ζ) ζ w
    simp only [smul_eq_mul, dslope_same] at h1 h2
    rw [show V w = V ζ + (w - ζ) * deriv V ζ + (w - ζ) ^ 2 * dslope (dslope V ζ) ζ w by
      linear_combination -h1 - (w - ζ) * h2, qMetallicGamma_def, qMetallicDelta_def]
    simp only [V, W]; field_simp; ring
  let H : ℂ → ℂ := fun w ↦ Polynomial.aeval w (qMetallicR n) / (2 * w) -
    ∑ η ∈ (dominantRoots n).erase ζ, (qMetallicGamma n η * (1 - w / η) ^ (1 / 2 : ℂ) +
      qMetallicDelta n η * (1 - w / η) ^ (3 / 2 : ℂ))
  have hH_diff : DifferentiableOn ℂ H (Metric.ball ζ δ) := fun w hw ↦
    (((differentiable_aeval_int (qMetallicR n)).differentiableAt.div
      (differentiableAt_id.const_mul 2) (mul_ne_zero two_ne_zero (hball_sub hw).1.2)).sub
      (differentiableAt_singSum (by simpa using (hball_sub hw).2))).differentiableWithinAt
  have hE_eq : ∀ w ∈ Metric.ball ζ δ ∩ Metric.ball (0 : ℂ) (qMetallicRadius n),
      qMetallicRemainder n w = H w + (1 - w / ζ) ^ (5 / 2 : ℂ) * W w := fun w ⟨hwδ, hwρ⟩ ↦ by
    have hu_ne := Complex.slitPlane_ne_zero (one_sub_div_slitPlane_of_ball hn hζ hwρ)
    have h32 : (1 - w / ζ) * (1 - w / ζ) ^ (1 / 2 : ℂ) = (1 - w / ζ) ^ (3 / 2 : ℂ) := by
      rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ hu_ne, Complex.cpow_one]
    have h52 : (1 - w / ζ) ^ 2 * (1 - w / ζ) ^ (1 / 2 : ℂ) = (1 - w / ζ) ^ (5 / 2 : ℂ) := by
      rw [show (5 / 2 : ℂ) = (2 : ℕ) + 1 / 2 by norm_num, Complex.cpow_add _ _ hu_ne,
        Complex.cpow_natCast]
    rw [qMetallicRemainder_def, qMetallicHolomorphic_def, ite_eq_right (hball_sub hwδ).1.2,
      add_div, show qMetallicSqrt n w / (2 * w) = V w * (1 - w / ζ) ^ (1 / 2 : ℂ) by
        rw [qMetallicSqrt_def, ← Finset.mul_prod_erase _ _ hζ]
        simp only [V, nonSingleFactor_def]; ring,
      hV_exp w, ← Finset.add_sum_erase _ _ hζ]
    simp only [H]; linear_combination qMetallicDelta n ζ * h32 + W w * h52
  have hsub := Metric.closedBall_subset_ball (x := ζ) (half_lt_self hδ)
  obtain ⟨BH, hBH⟩ := (isCompact_closedBall ζ (δ / 2)).exists_bound_of_continuousOn
    ((differentiableOn_iteratedDeriv Metric.isOpen_ball hH_diff 3).continuousOn.mono hsub)
  choose BW hBW using fun j : ℕ ↦ (isCompact_closedBall ζ (δ / 2)).exists_bound_of_continuousOn
    ((differentiableOn_iteratedDeriv Metric.isOpen_ball hW_diff j).continuousOn.mono hsub)
  set Cζ : ℝ := ∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℝ) *
    (‖(-ζ⁻¹) ^ i * ∏ j ∈ Finset.range i, ((5 / 2 : ℂ) - j)‖ * (2 : ℝ) ^ (3 - i)) *
      max 0 (BW (3 - i))
  refine ⟨δ / 2, half_pos hδ, max 1 (max BH Cζ), by positivity, fun z ⟨hzε, hzρ⟩ ↦ ?_⟩
  have hzδ : z ∈ Metric.ball ζ δ := hsub (Metric.ball_subset_closedBall hzε)
  have hslit := one_sub_div_slitPlane_of_ball hn hζ hzρ
  have hu_ne := Complex.slitPlane_ne_zero hslit
  have hu_le2 : ‖1 - z / ζ‖ ≤ 2 := by
    have : ‖z / ζ‖ ≤ 1 := by
      rw [norm_div, hnormζ]; exact (div_le_one (qMetallicRadius_pos hn)).mpr
        (by simpa using hzρ : ‖z‖ < _).le
    linarith [norm_sub_le (1 : ℂ) (z / ζ), norm_one (α := ℂ)]
  have hcp_cd := contDiffAt_one_sub_div_cpow (s := (5 / 2 : ℂ)) hslit 3
  have hW_at : ContDiffAt ℂ (3 : ℕ) W z := ((hW_diff.contDiffOn Metric.isOpen_ball).contDiffAt
    (Metric.isOpen_ball.mem_nhds hzδ)).of_le le_top
  rw [(Filter.eventuallyEq_of_mem ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
      ⟨hzδ, hzρ⟩) hE_eq).iteratedDeriv_eq,
    iteratedDeriv_fun_add (((hH_diff.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds hzδ)).of_le le_top) (hcp_cd.mul hW_at),
    show (fun x ↦ (1 - x / ζ) ^ (5 / 2 : ℂ) * W x) = (fun w ↦ (1 - w / ζ) ^ (5 / 2 : ℂ)) * W
      from rfl, iteratedDeriv_mul hcp_cd hW_at]
  have hsum_le : ‖∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℂ) *
      iteratedDeriv i (fun w : ℂ ↦ (1 - w / ζ) ^ (5 / 2 : ℂ)) z *
      iteratedDeriv (3 - i) W z‖ ≤ Cζ * ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi3 : i ≤ 3 := by have := Finset.mem_range.mp hi; omega
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      iteratedDeriv_one_sub_div_cpow hslit (5 / 2 : ℂ) i, norm_mul,
      show (5 / 2 : ℂ) - (i : ℂ) = (((5 / 2 : ℝ) - (i : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_ofReal hu_ne]
    have hrpow : ‖1 - z / ζ‖ ^ ((5 / 2 : ℝ) - (i : ℝ)) ≤
        (2 : ℝ) ^ (3 - i) * ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ)) := by
      rw [show (5 / 2 : ℝ) - (i : ℝ) = ((3 - i : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by
        rw [Nat.cast_sub hi3]; norm_num; ring, Real.rpow_add (norm_pos_iff.mpr hu_ne),
        Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu_le2 _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hrpow
      (norm_nonneg ((-ζ⁻¹) ^ i * ∏ j ∈ Finset.range i, ((5 / 2 : ℂ) - j))))
      ((hBW (3 - i) z (Metric.ball_subset_closedBall hzε)).trans (le_max_right 0 _))
      (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))))
      (Nat.cast_nonneg (α := ℝ) (Nat.choose 3 i))]
  nlinarith [norm_add_le (iteratedDeriv 3 H z) (∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℂ) *
      iteratedDeriv i (fun w : ℂ ↦ (1 - w / ζ) ^ (5 / 2 : ℂ)) z * iteratedDeriv (3 - i) W z),
    hBH z (Metric.ball_subset_closedBall hzε),
    (le_max_left BH Cζ).trans (le_max_right (1 : ℝ) _),
    (le_max_right BH Cζ).trans (le_max_right (1 : ℝ) _),
    Real.rpow_nonneg (norm_nonneg (1 - z / ζ)) (-(1 / 2 : ℝ))]

private theorem exists_bound_iteratedDeriv_three_qMetallicRemainder {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) (qMetallicRadius n),
      ‖iteratedDeriv 3 (qMetallicRemainder n) z‖ ≤
        C * (1 + ∑ ζ ∈ dominantRoots n, ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨R, hR_gt, _, hne⟩ := exists_radius_gt_qMetallicRadius_nonDomPoly_ne_zero hn
  choose ε hε_pos M hM_pos hM_bound using fun ζ : ℂ ↦ show ∃ ε > 0, ∃ M > 0,
      ζ ∈ dominantRoots n → ∀ z ∈ Metric.ball ζ ε ∩ Metric.ball (0 : ℂ) (qMetallicRadius n),
        ‖iteratedDeriv 3 (qMetallicRemainder n) z‖ ≤ M * (1 + ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ))) by
    by_cases hζ : ζ ∈ dominantRoots n
    · obtain ⟨ε, hε, M, hM, h⟩ := local_bound_iteratedDeriv_three_qMetallicRemainder hn hR_gt hne hζ
      exact ⟨ε, hε, M, hM, fun _ ↦ h⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h ↦ (hζ h).elim⟩
  let U : Set ℂ := Metric.ball (0 : ℂ) R ∩
    ⋂ ζ ∈ dominantRoots n, {w : ℂ | 1 - w / ζ ∈ Complex.slitPlane}
  have hKU : Metric.closedBall (0 : ℂ) (qMetallicRadius n) \
      ⋃ ζ ∈ dominantRoots n, Metric.ball ζ (ε ζ) ⊆ U := fun w ⟨hw_cl, hw_out⟩ ↦
    ⟨Metric.closedBall_subset_ball hR_gt hw_cl, by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro ζ hζ
      exact one_sub_div_mem_slitPlane_of_norm_le (mem_dominantRoots_ne_zero hn hζ)
        (by rw [((mem_dominantRoots_iff hn).mp hζ).2]; simpa using hw_cl)
        fun h ↦ hw_out (Set.mem_biUnion hζ (by rw [h]; exact Metric.mem_ball_self (hε_pos ζ)))⟩
  have hE_diffU : DifferentiableOn ℂ (qMetallicRemainder n) U := fun w hw ↦ by
    have hw_slit : ∀ ζ ∈ dominantRoots n, 1 - w / ζ ∈ Complex.slitPlane := by simpa using hw.2
    have hhol : DifferentiableAt ℂ (qMetallicHolomorphic n) w := by
      by_cases hw0 : w = 0
      · subst hw0; exact (differentiableOn_qMetallicHolomorphic hn).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (qMetallicRadius_pos hn)))
      · refine (((differentiable_aeval_int (qMetallicR n)).differentiableAt.add
          (((differentiableOn_nonDomSqrt hn hne).differentiableAt
            (Metric.isOpen_ball.mem_nhds hw.1)).mul (differentiableAt_finset_prod_complex _ _ w
              fun ζ hζ ↦ differentiableAt_one_sub_div_cpow (s := (1 / 2 : ℂ)) (hw_slit ζ hζ)))).div
          (differentiableAt_id.const_mul 2) (mul_ne_zero two_ne_zero hw0)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw0) fun u hu ↦ by
            rw [qMetallicHolomorphic_def, ite_eq_right hu]; simp [qMetallicSqrt_def])
    exact (hhol.sub (differentiableAt_singSum hw_slit)).differentiableWithinAt
  obtain ⟨M0, hM0⟩ := ((isCompact_closedBall 0 (qMetallicRadius n)).diff
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)).exists_bound_of_continuousOn
    ((differentiableOn_iteratedDeriv (Metric.isOpen_ball.inter (isOpen_biInter_finset fun ζ _ ↦
      isOpen_slitPlane_div ζ)) hE_diffU 3).continuousOn.mono hKU)
  set C : ℝ := max 1 (max M0 (∑ ζ ∈ dominantRoots n, M ζ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ ζ ∈ dominantRoots n, ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  by_cases hmem : ∃ ζ ∈ dominantRoots n, z ∈ Metric.ball ζ (ε ζ)
  · obtain ⟨ζ, hζ, hzε⟩ := hmem
    have htle : ‖1 - z / ζ‖ ^ (-(1 / 2 : ℝ)) ≤
        ∑ η ∈ dominantRoots n, ‖1 - z / η‖ ^ (-(1 / 2 : ℝ)) :=
      Finset.single_le_sum (f := fun η ↦ ‖1 - z / η‖ ^ (-(1 / 2 : ℝ)))
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hζ
    exact (hM_bound ζ hζ z ⟨hzε, hz⟩).trans (mul_le_mul ((Finset.single_le_sum
      (fun η _ ↦ (hM_pos η).le) hζ).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (by linarith) (by positivity) hC_pos.le)
  · have hM0_le_C : M0 ≤ C :=
      (le_max_left M0 (∑ ζ ∈ dominantRoots n, M ζ)).trans
        (le_max_right (1 : ℝ) (max M0 (∑ ζ ∈ dominantRoots n, M ζ)))
    nlinarith [hM0 z ⟨Metric.ball_subset_closedBall hz, by simpa using hmem⟩]

private theorem intervalIntegral_one_sub_circleMap_le {ρ r : ℝ} (hρ : 0 < ρ)
    (hr_lo : ρ / 2 ≤ r) (hr_hi : r < ρ) {ζ : ℂ} (hζ : ‖ζ‖ = ρ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖1 - circleMap 0 r θ / ζ‖ ^ (-(1 / 2 : ℝ)) ≤ 4 * Real.pi := by
  set t : ℝ := r / ρ
  have ht_lo : (1 / 2 : ℝ) ≤ t := by rw [div_le_div_iff₀ two_pos hρ]; linarith
  have ht_lt : t < 1 := (div_lt_one hρ).mpr hr_hi
  let g : ℝ → ℝ := fun α ↦ ‖1 - (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ))
  have hg_cont : Continuous g := (Continuous.norm (continuous_const.sub (continuous_const.mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))).rpow_const
    fun α ↦ Or.inl (by
      dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
      have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1; linarith)
  have hg_eq : ∀ θ : ℝ, ‖1 - circleMap 0 r θ / ζ‖ ^ (-(1 / 2 : ℝ)) = g (θ - ζ.arg) := fun θ ↦ by
    dsimp only [g]; congr 2; conv_lhs => rw [circleMap, zero_add,
      show ζ = (ρ : ℂ) * Complex.exp ((ζ.arg : ℂ) * Complex.I) by
        simpa [hζ] using (Complex.norm_mul_exp_arg_mul_I ζ).symm]
    rw [mul_div_mul_comm, ← Complex.exp_sub, Complex.ofReal_sub, sub_mul]
    simp only [t, Complex.ofReal_div]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun α ↦ by
    dsimp only [g]; rw [Complex.ofReal_add, add_mul, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic]
  have hg_even : ∀ α : ℝ, g (-α) = g α := fun α ↦ by
    simp only [g, ← Complex.norm_conj (1 - (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)),
      map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]
  have hg_le : ∀ α ∈ Set.Ioc (0 : ℝ) Real.pi,
      g α ≤ Real.sqrt Real.pi * α ^ (-(1 / 2 : ℝ)) := fun α ⟨hα0, hαπ⟩ ↦ by
    have hsq : ‖1 - (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
        (1 - t) ^ 2 + 4 * t * (Real.sin (α / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_ofReal_mul_I]
      have hcos : Real.cos α = 1 - 2 * (Real.sin (α / 2)) ^ 2 := by
        have := Real.cos_two_mul' (α / 2); rw [show 2 * (α / 2) = α by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
      simp [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hnorm_ge : α / Real.pi ≤ ‖1 - (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ := by
      have hs2 := pow_le_pow_left₀ (by positivity) (show α / Real.pi ≤ Real.sin (α / 2) by
        linarith [Real.mul_le_sin (by linarith : (0 : ℝ) ≤ α / 2)
          (by linarith : α / 2 ≤ Real.pi / 2), show 2 / Real.pi * (α / 2) = α / Real.pi by ring]) 2
      nlinarith [hsq, sq_nonneg (1 - t), sq_nonneg (Real.sin (α / 2)),
        norm_nonneg (1 - (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)),
        div_nonneg hα0.le Real.pi_pos.le]
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hα0 Real.pi_pos) hnorm_ge
      (by norm_num)).trans_eq ?_
    rw [Real.div_rpow hα0.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow,
      div_inv_eq_mul, mul_comm]
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖1 - circleMap 0 r θ / ζ‖ ^ (-(1 / 2 : ℝ))
      = 2 * ∫ α in (0 : ℝ)..Real.pi, g α := by
        simp_rw [hg_eq]
        rw [intervalIntegral.integral_comp_sub_right g ζ.arg, zero_sub,
          show 2 * Real.pi - ζ.arg = -ζ.arg + 2 * Real.pi by ring,
          hg_per.intervalIntegral_add_eq (-ζ.arg) (-Real.pi),
          show -Real.pi + 2 * Real.pi = Real.pi by ring,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi),
          show ∫ α in (-Real.pi)..(0 : ℝ), g α = ∫ α in (0 : ℝ)..Real.pi, g α by
            rw [intervalIntegral.integral_congr fun α _ ↦ (hg_even α).symm,
              intervalIntegral.integral_comp_neg]; simp]; ring
    _ ≤ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sqrt Real.pi * α ^ (-(1 / 2 : ℝ)) := by
        gcongr
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le]
        exact MeasureTheory.setIntegral_mono_on (hg_cont.intervalIntegrable 0 Real.pi).1
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).1
          measurableSet_Ioc hg_le
    _ = 4 * Real.pi := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
          show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num),
          sub_zero, ← Real.sqrt_eq_rpow, div_div_eq_mul_div, div_one]
        nlinarith [Real.mul_self_sqrt Real.pi_pos.le]

private theorem exists_bound_taylorCoeff_qMetallicRemainder {n : ℕ} (hn : 1 ≤ n) :
    ∃ K > 0, ∀ l ≥ 3, ‖iteratedDeriv l (qMetallicRemainder n) 0 / (l ! : ℂ)‖ ≤
      K * (qMetallicRadius n)⁻¹ ^ l / ((l : ℝ) * (l - 1) * (l - 2)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_bound_iteratedDeriv_three_qMetallicRemainder hn
  set ρ := qMetallicRadius n; have hρ := qMetallicRadius_pos hn
  set E := qMetallicRemainder n; set E3 := iteratedDeriv 3 E
  have hE3_diff : DifferentiableOn ℂ E3 (Metric.ball 0 ρ) :=
    differentiableOn_iteratedDeriv Metric.isOpen_ball (differentiableOn_qMetallicRemainder hn) 3
  set C0 : ℝ := C * (1 + 2 * ((dominantRoots n).card : ℝ))
  refine ⟨C0 * ρ ^ 3, by positivity, fun l hl ↦ ?_⟩
  have hstep : ∀ r ∈ Set.Ioo (ρ / 2) ρ,
      ‖iteratedDeriv l E 0 / (((l - 3)! : ℕ) : ℂ)‖ ≤ C0 * r⁻¹ ^ (l - 3) := fun r ⟨hr_lo, hr_hi⟩ ↦ by
    have hr_pos : 0 < r := by linarith
    have hcl := Metric.closedBall_subset_ball (x := (0 : ℂ)) hr_hi
    have hcauchy := (hE3_diff.mono hcl).circleIntegral_one_div_sub_pow_smul (l - 3)
      (Metric.mem_ball_self hr_pos)
    have h3 : ∀ m, iteratedDeriv m E3 = iteratedDeriv (m + 3) E := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]
    rw [show iteratedDeriv (l - 3) E3 0 = iteratedDeriv l E 0 by
      rw [h3 (l - 3), Nat.sub_add_cancel hl]] at hcauchy
    rw [show ‖iteratedDeriv l E 0 / (((l - 3)! : ℕ) : ℂ)‖ =
        (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (1 / (z - 0) ^ (l - 3 + 1)) • E3 z‖ by
      rw [hcauchy, smul_eq_mul, show (2 * Real.pi * Complex.I / (((l - 3)! : ℕ) : ℂ)) *
        iteratedDeriv l E 0 = (2 * Real.pi * Complex.I) *
        (iteratedDeriv l E 0 / (((l - 3)! : ℕ) : ℂ)) by ring, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, inv_mul_cancel_left₀ (by positivity)], circleIntegral]
    have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := fun θ : ℝ ↦ deriv (circleMap 0 r) θ •
        ((1 / (circleMap 0 r θ - 0) ^ (l - 3 + 1)) • E3 (circleMap 0 r θ)))
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    simp_rw [show ∀ θ : ℝ, ‖deriv (circleMap 0 r) θ •
        ((1 / (circleMap 0 r θ - 0) ^ (l - 3 + 1)) • E3 (circleMap 0 r θ))‖ =
        r⁻¹ ^ (l - 3) * ‖E3 (circleMap 0 r θ)‖ from fun θ ↦ by
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, deriv_circleMap, norm_mul,
        norm_circleMap_zero, abs_of_pos hr_pos, Complex.norm_I, mul_one, sub_zero, one_div,
        norm_inv, norm_pow, norm_circleMap_zero, abs_of_pos hr_pos, pow_succ, mul_inv_rev,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, inv_pow],
      intervalIntegral.integral_const_mul] at hle1
    let ψ : ℂ → ℝ → ℝ := fun ζ θ ↦ ‖1 - circleMap 0 r θ / ζ‖ ^ (-(1 / 2 : ℝ))
    have hsum_int : ∀ s : Finset ℂ, (∀ ζ ∈ s, IntervalIntegrable (ψ ζ) MeasureTheory.volume
        0 (2 * Real.pi)) → IntervalIntegrable (fun θ ↦ ∑ ζ ∈ s, ψ ζ θ) MeasureTheory.volume
        0 (2 * Real.pi) ∧ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ ζ ∈ s, ψ ζ θ =
          ∑ ζ ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ ζ θ := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact ⟨intervalIntegrable_const, by simp⟩
      | @insert a s has ih =>
        intro hs; obtain ⟨hi, heq⟩ := ih fun ζ hζ ↦ hs ζ (Finset.mem_insert_of_mem hζ)
        have ha := hs a (Finset.mem_insert_self a s)
        exact ⟨by simpa only [Finset.sum_insert has] using ha.add hi,
          by simp only [Finset.sum_insert has]; rw [intervalIntegral.integral_add ha hi, heq]⟩
    obtain ⟨hint_rhs, hsum_eq⟩ := hsum_int (dominantRoots n) fun ζ hζ ↦
      ((Continuous.norm (continuous_const.sub ((continuous_circleMap 0 r).div_const ζ))).rpow_const
        fun θ ↦ Or.inl (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
          have h1 := congr_arg norm h
          rw [norm_one, norm_div, norm_circleMap_zero, abs_of_pos hr_pos,
            ((mem_dominantRoots_iff hn).mp hζ).2, eq_div_iff hρ.ne', one_mul] at h1
          linarith)).ne').intervalIntegrable 0 (2 * Real.pi)
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖E3 (circleMap 0 r θ)‖ ≤
        C * (2 * Real.pi + ((dominantRoots n).card : ℝ) * (4 * Real.pi)) := by
      have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        ((((hE3_diff.mono hcl).continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero,
            abs_of_pos hr_pos]).norm).intervalIntegrable _ _)
        ((intervalIntegrable_const.add hint_rhs).const_mul C) fun θ _ ↦ hC_bound _ (by
          rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr_pos]
          exact hr_hi)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const hint_rhs, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_one, hsum_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by
        simpa [ψ] using Finset.sum_le_sum fun ζ hζ ↦
          intervalIntegral_one_sub_circleMap_le hρ hr_lo.le hr_hi
            ((mem_dominantRoots_iff hn).mp hζ).2)) hC_pos.le)
    have hle2 : r⁻¹ ^ (l - 3) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖E3 (circleMap 0 r θ)‖ ≤
        r⁻¹ ^ (l - 3) * (C * (2 * Real.pi + ((dominantRoots n).card : ℝ) * (4 * Real.pi))) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    refine (mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)).trans_eq ?_
    simp only [C0]; field_simp; ring
  have hlim : ‖iteratedDeriv l E 0 / (((l - 3)! : ℕ) : ℂ)‖ ≤ C0 * ρ⁻¹ ^ (l - 3) :=
    ge_of_tendsto ((((tendsto_id.mono_left nhdsWithin_le_nhds).inv₀ hρ.ne').pow
      (l - 3)).const_mul C0)
      (by filter_upwards [Ioo_mem_nhdsLT (half_lt_self hρ)] with r hr; exact hstep r hr)
  have hfact : (l ! : ℝ) = ((l - 3)! : ℝ) * ((l : ℝ) * (l - 1) * (l - 2)) := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hpow : ρ⁻¹ ^ (l - 3) = ρ ^ 3 * ρ⁻¹ ^ l := by
    have : ρ ^ 3 ≠ 0 := pow_ne_zero 3 hρ.ne'
    have : ρ ^ (l - 3) ≠ 0 := pow_ne_zero _ hρ.ne'
    rw [inv_pow, inv_pow, show ρ ^ l = ρ ^ 3 * ρ ^ (l - 3) by
      rw [← pow_add, Nat.add_sub_of_le hl]]; field_simp; exact (div_self hρ.ne').symm
  rw [norm_div, Complex.norm_natCast, hfact, ← div_div, ← Complex.norm_natCast ((l - 3)!),
    ← norm_div]
  have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hl_pos : (0 : ℝ) < l := by linarith
  have hden_pos : 0 < (l : ℝ) * (l - 1) * (l - 2) :=
    mul_pos (mul_pos hl_pos (by linarith)) (by linarith)
  exact (div_le_div_of_nonneg_right hlim hden_pos.le).trans_eq (by rw [hpow]; ring)

/-- Theorem 5.2(1) (`\eqref{asymp-gen}`): Generic singularity asymptotics of the `q`-metallic
series coefficients `c_{n, l} = qMetallicCoeff n l` for `n ≥ 1`. -/
theorem qMetallicCoeff_asymptotic_generic {n : ℕ} (hn : 1 ≤ n) :
    (fun l : ℕ ↦ (qMetallicCoeff n l : ℂ) -
      ∑ ζ ∈ dominantRoots n,
        (-(qMetallicGamma n ζ) / (2 * Real.sqrt Real.pi : ℂ)) *
          ζ⁻¹ ^ l * (l : ℂ) ^ (-(3 / 2 : ℂ))) =O[Filter.atTop]
    (fun l : ℕ ↦ (qMetallicRadius n)⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  set ρ := qMetallicRadius n; have hρ := qMetallicRadius_pos hn
  let F : ℂ → ℕ → ℂ := fun ζ l ↦
    qMetallicGamma n ζ * ζ⁻¹ ^ l * (Ring.multichoose (-(1 / 2 : ℂ)) l -
      (-1 / (2 * (Real.sqrt Real.pi : ℂ))) * (l : ℂ) ^ (-(3 / 2 : ℂ))) +
    qMetallicDelta n ζ * ζ⁻¹ ^ l * Ring.multichoose (-(3 / 2 : ℂ)) l
  rw [show (fun l : ℕ ↦ (qMetallicCoeff n l : ℂ) - ∑ ζ ∈ dominantRoots n,
      (-(qMetallicGamma n ζ) / (2 * Real.sqrt Real.pi : ℂ)) *
        ζ⁻¹ ^ l * (l : ℂ) ^ (-(3 / 2 : ℂ))) =
      (fun l : ℕ ↦ iteratedDeriv l (qMetallicRemainder n) 0 / (l ! : ℂ)) +
        ∑ ζ ∈ dominantRoots n, F ζ from funext fun l ↦ by
    have hcp : ∀ ζ ∈ dominantRoots n, ∀ s : ℂ, ContDiffAt ℂ (l : ℕ)
        (fun w : ℂ ↦ (1 - w / ζ) ^ s) 0 := fun _ _ _ ↦
      contDiffAt_one_sub_div_cpow (by simp [Complex.one_mem_slitPlane]) l
    have ht_at : ∀ ζ ∈ dominantRoots n, ContDiffAt ℂ (l : ℕ) (fun w : ℂ ↦
        qMetallicGamma n ζ * (1 - w / ζ) ^ (1 / 2 : ℂ) +
          qMetallicDelta n ζ * (1 - w / ζ) ^ (3 / 2 : ℂ)) 0 := fun ζ hζ ↦
      (contDiffAt_const.mul (hcp ζ hζ _)).add (contDiffAt_const.mul (hcp ζ hζ _))
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← iteratedDeriv_qMetallicHolomorphic_zero hn l,
      show qMetallicHolomorphic n = fun w : ℂ ↦ qMetallicRemainder n w + ∑ ζ ∈ dominantRoots n,
        (qMetallicGamma n ζ * (1 - w / ζ) ^ (1 / 2 : ℂ) +
          qMetallicDelta n ζ * (1 - w / ζ) ^ (3 / 2 : ℂ)) from funext fun w ↦ by
        rw [qMetallicRemainder_def]; ring,
      iteratedDeriv_fun_add ((((differentiableOn_qMetallicRemainder hn).contDiffOn
        Metric.isOpen_ball (n := (⊤ : WithTop ℕ∞))).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).of_le le_top)
        (ContDiffAt.sum ht_at),
      iteratedDeriv_fun_sum ht_at, add_div, Finset.sum_div, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul (hcp ζ hζ _))
        (contDiffAt_const.mul (hcp ζ hζ _)),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, add_div, mul_div_assoc,
      mul_div_assoc, taylorCoeff_one_sub_div_cpow, taylorCoeff_one_sub_div_cpow]
    simp only [F]; ring]
  have hrem_bigO : (fun l : ℕ ↦ iteratedDeriv l (qMetallicRemainder n) 0 / (l ! : ℂ)) =O[atTop]
      (fun l : ℕ ↦ ρ⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
    obtain ⟨K, hK_pos, hK⟩ := exists_bound_taylorCoeff_qMetallicRemainder hn
    refine IsBigO.of_bound (6 * K) ?_
    filter_upwards [eventually_ge_atTop 3] with l hl
    have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast hl
    have hl_pos : (0 : ℝ) < l := by linarith
    have hden_pos : 0 < (l : ℝ) * (l - 1) * (l - 2) :=
      mul_pos (mul_pos hl_pos (by linarith)) (by linarith)
    have hden_ge : (l : ℝ) ^ 3 / 6 ≤ (l : ℝ) * (l - 1) * (l - 2) := by
      have : (l : ℝ) * (l - 1) * (l - 2) - (l : ℝ) ^ 3 / 6 =
          (l : ℝ) * (5 * ((l : ℝ) - 3) ^ 2 + 12 * ((l : ℝ) - 3) + 3) / 6 := by ring
      nlinarith [sq_nonneg ((l : ℝ) - 3)]
    have hpow_le : 1 / ((l : ℝ) * (l - 1) * (l - 2)) ≤ 6 * (l : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have h3 : 1 / ((l : ℝ) * (l - 1) * (l - 2)) ≤ 6 * (l : ℝ) ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg hl_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← div_eq_mul_inv, div_le_div_iff₀ hden_pos (by positivity)]
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num))
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hK l hl).trans (by
      rw [← mul_one_div]
      exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring))
  have hsum_bigO : (∑ ζ ∈ dominantRoots n, F ζ) =O[atTop]
      (fun l : ℕ ↦ ρ⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) :=
    IsBigO.sum fun ζ hζ ↦ by
      have hζ_pow : (fun l : ℕ ↦ ζ⁻¹ ^ l) =O[atTop] (fun l : ℕ ↦ ρ⁻¹ ^ l) :=
        IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ by
          rw [norm_pow, norm_inv, ((mem_dominantRoots_iff hn).mp hζ).2,
            Real.norm_of_nonneg (by positivity), one_mul])
      simpa [F, mul_assoc] using
        ((hζ_pow.mul isBigO_multichoose_neg_half).const_mul_left (qMetallicGamma n ζ)).add
          ((hζ_pow.mul isBigO_multichoose_neg_three_halves).const_mul_left (qMetallicDelta n ζ))
  exact hrem_bigO.add hsum_bigO

end Papers.arxiv_2604_19898
