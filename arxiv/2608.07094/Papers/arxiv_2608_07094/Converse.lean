module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "An
   extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for
   $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$", arXiv:2608.07094,
   https://arxiv.org/abs/2608.07094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07094.Defs
public import Papers.arxiv_2608_07094.SteenKernel
public import Papers.arxiv_2608_07094.MainIdentity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Converse of the Number-Field Ramanujan–Guinand Identity (Theorem 2.2)

Non-circular formalization of Theorem 2.2 (`\label{Converse of main thm}`, Eqs. 4.11–4.13) from
Bansal and Maji (`arXiv:2608.07094v1`): deriving the meromorphic functional equation
$\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z) =
\Omega_{\mathbb{F}}(1 - s)\Omega_{\mathbb{F}}(1 - s - z)$ off $\{0, 1, -z, 1 - z\}$ directly from
the Ramanujan–Guinand transformation $\mathcal{I}_{\mathbb{F}, z}(x) =
\mathcal{I}_{\mathbb{F}, -z}(x^{-1})$ on $(0, \infty)$, without invoking
`completedZetaOmega_one_sub` or `completedDedekindZeta_one_sub`.

## Main declarations

* `Papers.arxiv_2608_07094.omegaPairDirichlet`: Dirichlet-series representation of
  $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)$ on
  $\mathrm{Re}(s) > \max(1, 1 - \mathrm{Re}(z))$.
* `Papers.arxiv_2608_07094.converseSplitContinuation`: symmetric split meromorphic continuation
  (Eq. 4.13) obtained from the Ramanujan–Guinand transformation on $(0, 1)$ and $(1, \infty)$.
* `Papers.arxiv_2608_07094.converseSplitContinuation_symm`: manifest $(z, s) \leftrightarrow
  (-z, 1 - s)$ symmetry of `converseSplitContinuation` for all $z, s \in \mathbb{C}$.
* `Papers.arxiv_2608_07094.analyticOnNhd_converseSplitContinuation`: holomorphy of
  `converseSplitContinuation F z` on $\mathbb{C} \setminus \{0, 1, -z, 1 - z\}$.
* `Papers.arxiv_2608_07094.omegaPairDirichlet_eq_converseSplitContinuation_of_guinandIota`:
  derivation of Eq. (4.13) on $\mathrm{Re}(s) > \max(1, 1 - \mathrm{Re}(z))$ from `guinandIota`
  invariance on $(0, \infty)$ via `mellin_steenVF_sq`, Fubini sum-integral interchange, and
  inversion $x \mapsto x^{-1}$.
* `Papers.arxiv_2608_07094.omegaPairDirichlet_eq_completedZetaOmega_mul`,
  `converseSplitContinuation_eq_completedZetaOmega_mul_of_guinandIota`,
  `converseSplitContinuation_eq_completedZetaOmega_mul`,
  `completedZetaOmega_mul_one_sub_of_guinandIota`: analytic continuation to
  $\mathbb{C} \setminus \{0, 1, -z, 1 - z\}$ and non-circular derivation of
  $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z) =
  \Omega_{\mathbb{F}}(1 - s)\Omega_{\mathbb{F}}(1 - s - z)$.

## Source correspondence

* Section 2 (`arXiv:2608.07094v1`): Theorem 2.2.
* Section 4 (`arXiv:2608.07094v1`): Eqs. `\label{Change of variable for converse}`,
  `\label{Symmetry of funl eqn general for z}` (Eqs. 4.11–4.13).

## Formalization Notes

* In `\label{Converse of main thm}`, the meromorphic functional equation
  $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z) =
  \Omega_{\mathbb{F}}(1 - s)\Omega_{\mathbb{F}}(1 - s - z)$ is stated without explicitly
  excluding the four simple poles $s \in \{0, 1, -z, 1 - z\}$; formalized on the complement
  $\mathbb{C} \setminus \{0, 1, -z, 1 - z\}$ (`completedZetaOmega_mul_one_sub_of_guinandIota`).
-/

public section

open Complex Filter MeasureTheory Metric NumberField.InfinitePlace Set TauCeti.LFunctions
open scoped Topology

namespace Papers.arxiv_2608_07094

section Theorem22

variable (F : Type*) [Field F] [NumberField F]

/-! ### Part 1: Dirichlet Product, Split Continuation, and Elementary Symmetries -/

/-- Completed Dedekind-zeta product Dirichlet representation on
$\mathrm{Re}(s) > \max(1, 1 - \mathrm{Re}(z))$, formed from the archimedean Gamma factors and
`LSeries (fieldDivisorSum F (-z)) s`. -/
noncomputable def omegaPairDirichlet (z s : ℂ) : ℂ :=
  (((absDiscr F : ℝ) /
      ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^
      (s + z / 2) *
    Complex.Gamma (s / 2) ^ nrRealPlaces F *
    Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
    Complex.Gamma s ^ nrComplexPlaces F *
    Complex.Gamma (s + z) ^ nrComplexPlaces F *
    LSeries (fieldDivisorSum F (-z)) s

/-- Function-level unfolding equation for `omegaPairDirichlet`. -/
theorem omegaPairDirichlet_def :
    omegaPairDirichlet F = fun z s ↦
      (((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^
          (s + z / 2) *
        Complex.Gamma (s / 2) ^ nrRealPlaces F *
        Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
        Complex.Gamma s ^ nrComplexPlaces F *
        Complex.Gamma (s + z) ^ nrComplexPlaces F *
        LSeries (fieldDivisorSum F (-z)) s := by rfl

/-- Pointwise evaluation equation for `omegaPairDirichlet`. -/
@[simp]
theorem omegaPairDirichlet_apply (z s : ℂ) :
    omegaPairDirichlet F z s =
      (((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^
          (s + z / 2) *
        Complex.Gamma (s / 2) ^ nrRealPlaces F *
        Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
        Complex.Gamma s ^ nrComplexPlaces F *
        Complex.Gamma (s + z) ^ nrComplexPlaces F *
        LSeries (fieldDivisorSum F (-z)) s := by rfl

/-- Symmetric split meromorphic continuation (Eq. 4.13) of
$\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)$ off $\{0, 1, -z, 1 - z\}$. -/
noncomputable def converseSplitContinuation (z s : ℂ) : ℂ :=
  (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
      (completedZetaOmega F (-z) * (1 / (s + z) + 1 / (1 - s)) +
        completedZetaOmega F z * (1 / (1 - s - z) + 1 / s)) +
    (2 / (4 * Real.pi : ℂ) ^ nrComplexPlaces F) * ∫ x in Ioi (1 : ℝ),
      ((x : ℂ) ^ (-s) *
          (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (-z / 2) *
          fieldSteenSeries F (-z) (x : ℂ) +
        (x : ℂ) ^ (s - 1) *
          (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
          fieldSteenSeries F z (x : ℂ))

/-- Function-level unfolding equation for `converseSplitContinuation`. -/
theorem converseSplitContinuation_def :
    converseSplitContinuation F = fun z s ↦
      (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
          (completedZetaOmega F (-z) * (1 / (s + z) + 1 / (1 - s)) +
            completedZetaOmega F z * (1 / (1 - s - z) + 1 / s)) +
        (2 / (4 * Real.pi : ℂ) ^ nrComplexPlaces F) * ∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ (-s) *
              (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (-z / 2) *
              fieldSteenSeries F (-z) (x : ℂ) +
            (x : ℂ) ^ (s - 1) *
              (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
              fieldSteenSeries F z (x : ℂ)) := by rfl

/-- Pointwise evaluation equation for `converseSplitContinuation`. -/
@[simp]
theorem converseSplitContinuation_apply (z s : ℂ) :
    converseSplitContinuation F z s =
      (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
          (completedZetaOmega F (-z) * (1 / (s + z) + 1 / (1 - s)) +
            completedZetaOmega F z * (1 / (1 - s - z) + 1 / s)) +
        (2 / (4 * Real.pi : ℂ) ^ nrComplexPlaces F) * ∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ (-s) *
              (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (-z / 2) *
              fieldSteenSeries F (-z) (x : ℂ) +
            (x : ℂ) ^ (s - 1) *
              (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
              fieldSteenSeries F z (x : ℂ)) := by rfl

/-- Manifest $(z, s) \leftrightarrow (-z, 1 - s)$ functional symmetry of
`converseSplitContinuation` for all $z, s \in \mathbb{C}$, proved purely algebraically without
functional-equation lemmas. -/
theorem converseSplitContinuation_symm (z s : ℂ) :
    converseSplitContinuation F z s = converseSplitContinuation F (-z) (1 - s) := by
  rw [converseSplitContinuation_apply, converseSplitContinuation_apply, neg_neg]
  have hint : (∫ x in Ioi (1 : ℝ),
      ((x : ℂ) ^ (-s) *
          (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (-z / 2) *
          fieldSteenSeries F (-z) (x : ℂ) +
        (x : ℂ) ^ (s - 1) *
          (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
          fieldSteenSeries F z (x : ℂ))) =
      ∫ x in Ioi (1 : ℝ),
        ((x : ℂ) ^ (-(1 - s)) *
            (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
            fieldSteenSeries F z (x : ℂ) +
          (x : ℂ) ^ ((1 - s) - 1) *
            (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (-z / 2) *
            fieldSteenSeries F (-z) (x : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [show -(1 - s) = s - 1 by ring, show (1 - s) - 1 = -s by ring, add_comm]
  rw [hint, show (1 - s) + -z = 1 - s - z by ring, show 1 - (1 - s) = s by ring, sub_neg_eq_add]
  ring

/-- On $\mathrm{Re}(s) > \max(1, 1 - \mathrm{Re}(z))$, `omegaPairDirichlet F z s` equals
$\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)$. -/
theorem omegaPairDirichlet_eq_completedZetaOmega_mul {z s : ℂ} (hs1 : 1 < s.re)
    (hsz : 1 - z.re < s.re) :
    omegaPairDirichlet F z s = completedZetaOmega F s * completedZetaOmega F (s + z) := by
  let A₀ : ℝ := (absDiscr F : ℝ) / ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)
  have hA₀_pos : 0 < A₀ := div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)
  have hA₀_ne : (A₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA₀_pos.ne'
  have hsz_re : 1 < (s + z).re := by simp only [add_re]; linarith
  have hsz_dir : 1 + (-z).re < s.re := by simp only [neg_re]; linarith
  have hL : LSeries (fieldDivisorSum F (-z)) s = dedekindZetaC F s * dedekindZetaC F (s + z) := by
    simpa only [sub_neg_eq_add] using LSeries_fieldDivisorSum F (-z) hs1 hsz_dir
  have hpow : (A₀ : ℂ) ^ (s / 2) * (A₀ : ℂ) ^ ((s + z) / 2) = (A₀ : ℂ) ^ (s + z / 2) := by
    rw [← Complex.cpow_add _ _ hA₀_ne]; congr 1; ring
  rw [omegaPairDirichlet_apply, completedZetaOmega_eq_of_one_lt_re F hs1,
    completedZetaOmega_eq_of_one_lt_re F hsz_re, hL]
  dsimp only [A₀] at hpow ⊢
  linear_combination
    (Complex.Gamma (s / 2) ^ nrRealPlaces F * Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
      Complex.Gamma s ^ nrComplexPlaces F * Complex.Gamma (s + z) ^ nrComplexPlaces F *
      dedekindZetaC F s * dedekindZetaC F (s + z)) * hpow.symm

/-! ### Part 2: Analyticity, Decay Bounds, and Measurability on $(0, \infty)$ -/

private lemma ofReal_inv_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ w = (a : ℂ) ^ (-w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (inv_pos.mpr ha).le, ← Complex.ofReal_log ha.le, Real.log_inv]
  congr 1; push_cast; ring

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ (-w) := by
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le (inv_nonneg.mpr hb.le), ofReal_inv_cpow hb]

private lemma fieldSteenTerm_ofReal_eq_log (w : ℂ) {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    fieldDivisorSum F (-w) n * steenVF F w
        (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 : ℝ) : ℂ) =
      fieldDivisorSum F (-w) n * steenVFLog F w
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          Complex.log (x : ℂ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hD_pos : (0 : ℝ) < absDiscr F := Nat.cast_pos.mpr (absDiscr_pos F)
  have hc_pos : 0 < Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) := by positivity
  have hre : 0 < (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) *
      (x : ℂ)).re := by
    rw [Complex.re_ofReal_mul]; exact mul_pos hc_pos hx
  have harg_eq : (Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ) : ℂ) =
      ((Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  have harg_r :
      (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 : ℝ) : ℂ) =
        (Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ) : ℂ) ^ 2 := by
    push_cast; ring
  rw [harg_r, harg_eq, steenVF_sq_eq_steenVFLog F w hre,
    Complex.log_ofReal_mul hc_pos (Complex.ofReal_ne_zero.mpr hx.ne')]

private lemma summable_fieldSteenTerm_ofReal (w : ℂ) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else fieldDivisorSum F (-w) n * steenVF F w
      (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 : ℝ) : ℂ)) := by
  have him : |(Complex.log (x : ℂ)).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
    rw [← Complex.ofReal_log hx.le, Complex.ofReal_im, abs_zero]
    exact div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr Module.finrank_pos)) two_pos
  refine (summable_fieldSteenSeriesLog F w him).congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, fieldSteenTerm_ofReal_eq_log F w hn hx]

private lemma fieldSteenSeries_ofReal_eq_tsum (w : ℂ) (x : ℝ) :
    fieldSteenSeries F w (x : ℂ) = ∑' n : ℕ, if n = 0 then 0 else
      fieldDivisorSum F (-w) n * steenVF F w
        (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [fieldSteenSeries_apply]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte]; congr 2; push_cast; ring

private lemma aestronglyMeasurable_fieldSteenSeries_Ioi (w : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable (fun x : ℝ ↦ fieldSteenSeries F w (x : ℂ))
      (volume.restrict (Ioi a)) := by
  let g : ℕ → ℝ → ℂ := fun n x ↦ if n = 0 then 0 else
    fieldDivisorSum F (-w) n * steenVF F w
      (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 : ℝ) : ℂ)
  have hV : ContinuousOn (steenVF F w)
      {y : ℂ | y ∈ Complex.slitPlane ∧ |y.arg| < Real.pi * (Module.finrank ℚ F : ℝ)} := by
    have han := Complex.analyticOnNhd_steenV (steenParamsF_ne_zero F w)
    rw [card_steenParamsF, show Real.pi * ((2 * Module.finrank ℚ F : ℕ) : ℝ) / 2 =
      Real.pi * (Module.finrank ℚ F : ℝ) by push_cast; ring] at han
    simpa only [steenVF_def] using han.continuousOn
  have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Ioi 0) := fun n ↦ by
    by_cases hn : n = 0
    · simp only [g, hn, ↓reduceIte]; exact continuousOn_const
    · simp only [g, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hD_pos : (0 : ℝ) < absDiscr F := Nat.cast_pos.mpr (absDiscr_pos F)
      refine continuousOn_const.mul (hV.comp (by fun_prop : Continuous fun x : ℝ ↦
        (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 : ℝ) : ℂ)
        ).continuousOn fun x hx ↦ ?_)
      have hx_pos : 0 < x := mem_Ioi.mp hx
      have hr_pos : 0 < (Real.pi ^ Module.finrank ℚ F * (n : ℝ) * x / (absDiscr F : ℝ)) ^ 2 := by
        positivity
      refine ⟨Complex.ofReal_mem_slitPlane.mpr hr_pos, ?_⟩
      rw [Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero]
      exact mul_pos Real.pi_pos (Nat.cast_pos.mpr Module.finrank_pos)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum
    (Finset.range N) fun n _ ↦
      ((hg_cont n).mono (Ioi_subset_Ioi ha)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := lt_of_le_of_lt ha (mem_Ioi.mp hx)
  rw [fieldSteenSeries_ofReal_eq_tsum F w x]
  simpa only [Finset.sum_apply] using
    (summable_fieldSteenTerm_ofReal F w hx_pos).hasSum.tendsto_sum_nat

private lemma exists_norm_fieldSteenSeries_le_rpow (w : ℂ) (α : ℝ) :
    ∃ M > 0, ∀ x : ℝ, 1 ≤ x → ‖fieldSteenSeries F w (x : ℂ)‖ ≤ M * x ^ (-α) := by
  have hd_pos : 0 < Real.pi * (Module.finrank ℚ F : ℝ) / 2 :=
    div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr Module.finrank_pos)) two_pos
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_fieldSteenSeriesLog_le_exp_neg_mul F
    (R := ‖w‖) (α := α) (θ := 0) (norm_nonneg w) hd_pos
  refine ⟨M, hM_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx_re : 0 < (x : ℂ).re := by simpa using hx_pos
  rw [fieldSteenSeries_eq_fieldSteenSeriesLog F w hx_re, ← Complex.ofReal_log hx_pos.le]
  have hbd := hM w le_rfl (Real.log x : ℂ) (by simp) (by simpa using Real.log_nonneg hx)
  simpa only [Complex.ofReal_re, Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x)] using hbd

private lemma integrableOn_cpow_mul_fieldSteenSeries (τ w : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ τ * fieldSteenSeries F w (x : ℂ))
      (Ioi (1 : ℝ)) volume := by
  obtain ⟨M, _, hM⟩ := exists_norm_fieldSteenSeries_le_rpow F w (τ.re + 2)
  have hdom : IntegrableOn (fun x : ℝ ↦ M * x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul M
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ τ * fieldSteenSeries F w (x : ℂ))
      (volume.restrict (Ioi (1 : ℝ))) :=
    ((continuousOn_of_forall_continuousAt fun x hx ↦
      Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (lt_trans zero_lt_one hx).ne')
      ).aestronglyMeasurable measurableSet_Ioi).mul
      (aestronglyMeasurable_fieldSteenSeries_Ioi F w zero_le_one)
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
  have hx_pos : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  calc x ^ τ.re * ‖fieldSteenSeries F w (x : ℂ)‖
      ≤ x ^ τ.re * (M * x ^ (-(τ.re + 2))) :=
        mul_le_mul_of_nonneg_left (hM x hx1) (Real.rpow_nonneg hx_pos.le _)
    _ = M * (x ^ τ.re * x ^ (-(τ.re + 2))) := by ring
    _ = M * x ^ (-2 : ℝ) := by rw [← Real.rpow_add hx_pos]; congr 2; ring

private lemma differentiable_integral_cpow_mul_fieldSteenSeries (σ τ w : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (σ * s + τ) * fieldSteenSeries F w (x : ℂ)) := fun s₀ ↦ by
  let R : ℝ := ‖σ‖ * (‖s₀‖ + 1) + ‖τ‖
  obtain ⟨M, _, hM⟩ := exists_norm_fieldSteenSeries_le_rpow F w (R + 3)
  let Φ : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (σ * s + τ) * fieldSteenSeries F w (x : ℂ)
  let Φ' : ℂ → ℝ → ℂ := fun s x ↦
    (σ * (Real.log x : ℂ) * (x : ℂ) ^ (σ * s + τ)) * fieldSteenSeries F w (x : ℂ)
  have hΦ_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (Φ s) (volume.restrict (Ioi (1 : ℝ))) :=
    Eventually.of_forall fun s ↦ (integrableOn_cpow_mul_fieldSteenSeries F (σ * s + τ) w).1
  have hΦ'_meas : AEStronglyMeasurable (Φ' s₀) (volume.restrict (Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ σ * (Real.log x : ℂ) * (x : ℂ) ^ (σ * s₀ + τ))
        (Ioi (1 : ℝ)) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        (Real.continuousOn_log.mono fun _ hx ↦ (lt_trans zero_lt_one hx).ne')
        (fun _ _ ↦ mem_univ _))).mul
        (continuousOn_of_forall_continuousAt fun x hx ↦
          Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (lt_trans zero_lt_one hx).ne'))
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).mul
      (aestronglyMeasurable_fieldSteenSeries_Ioi F w zero_le_one)
  have hbound : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ s ∈ ball s₀ 1, ‖Φ' s x‖ ≤ (‖σ‖ * M) * x ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
    have hx_pos : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
    have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have htri := norm_add_le (s - s₀) s₀
      rw [sub_add_cancel] at htri; linarith [mem_ball.mp hs |>.trans_le le_rfl, dist_eq_norm s s₀]
    have hexp_le : (σ * s + τ).re ≤ R := by
      dsimp only [R]
      exact (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (by rw [norm_mul]; gcongr))
    have hpow_le : x ^ (σ * s + τ).re ≤ x ^ R :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    dsimp only [Φ']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hx1), Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    calc ‖σ‖ * Real.log x * x ^ (σ * s + τ).re * ‖fieldSteenSeries F w (x : ℂ)‖
        ≤ ‖σ‖ * x * x ^ R * (M * x ^ (-(R + 3))) := by gcongr; exact hM x hx1
      _ = (‖σ‖ * M) * (x ^ (1 : ℝ) * x ^ R * x ^ (-(R + 3))) := by rw [Real.rpow_one]; ring
      _ = (‖σ‖ * M) * x ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring
  have hdiff : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ s ∈ ball s₀ 1, HasDerivAt (fun u ↦ Φ u x) (Φ' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx_pos : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
    have hlin : HasDerivAt (fun u : ℂ ↦ σ * u + τ) σ s := by
      simpa using ((hasDerivAt_id s).const_mul σ).add_const τ
    refine ((hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).mul_const
      (fieldSteenSeries F w (x : ℂ))).congr_deriv ?_
    dsimp only [Φ']; rw [← Complex.ofReal_log hx_pos.le]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ zero_lt_one)
    hΦ_meas (integrableOn_cpow_mul_fieldSteenSeries F (σ * s₀ + τ) w) hΦ'_meas hbound
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _) hdiff).2.differentiableAt

/-- Holomorphy of `converseSplitContinuation F z` on $\mathbb{C} \setminus \{0, 1, -z, 1 - z\}$. -/
theorem analyticOnNhd_converseSplitContinuation (z : ℂ) :
    AnalyticOnNhd ℂ (converseSplitContinuation F z) ({0, 1, -z, 1 - z}ᶜ) := by
  have hopen : IsOpen ({0, 1, -z, 1 - z}ᶜ : Set ℂ) :=
    (Set.Finite.insert 0 (Set.Finite.insert 1 (Set.Finite.insert (-z)
      (Set.finite_singleton (1 - z))))).isClosed.isOpen_compl
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
  rcases hs with ⟨hs0, hs1, hsnz, hs1mz⟩
  let B : ℂ := (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ)
  have hint_eq : (fun u : ℂ ↦ ∫ x in Ioi (1 : ℝ),
      ((x : ℂ) ^ (-u) * B ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ) +
        (x : ℂ) ^ (u - 1) * B ^ (z / 2) * fieldSteenSeries F z (x : ℂ))) =
      fun u : ℂ ↦
        (B ^ (-z / 2) * ∫ x in Ioi (1 : ℝ),
          (x : ℂ) ^ (-1 * u + 0) * fieldSteenSeries F (-z) (x : ℂ)) +
        (B ^ (z / 2) * ∫ x in Ioi (1 : ℝ),
          (x : ℂ) ^ (1 * u + -1) * fieldSteenSeries F z (x : ℂ)) := funext fun u ↦ by
    have hi1 : IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (-u) * B ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ))
        (Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun (Integrable.const_mul
        (integrableOn_cpow_mul_fieldSteenSeries F (-u) (-z)) (B ^ (-z / 2)))
        (fun _ _ ↦ by ring) measurableSet_Ioi
    have hi2 : IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * B ^ (z / 2) * fieldSteenSeries F z (x : ℂ))
        (Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun (Integrable.const_mul
        (integrableOn_cpow_mul_fieldSteenSeries F (u - 1) z) (B ^ (z / 2)))
        (fun _ _ ↦ by ring) measurableSet_Ioi
    rw [integral_add hi1 hi2, ← integral_const_mul, ← integral_const_mul]
    congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    · rw [show (-1 : ℂ) * u + 0 = -u by ring]; ring
    · rw [show (1 : ℂ) * u + -1 = u - 1 by ring]; ring
  have hint_diff : DifferentiableAt ℂ (fun u : ℂ ↦ ∫ x in Ioi (1 : ℝ),
      ((x : ℂ) ^ (-u) * B ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ) +
        (x : ℂ) ^ (u - 1) * B ^ (z / 2) * fieldSteenSeries F z (x : ℂ))) s := by
    rw [hint_eq]
    exact ((differentiable_integral_cpow_mul_fieldSteenSeries F (-1) 0 (-z) s).const_mul _).add
      ((differentiable_integral_cpow_mul_fieldSteenSeries F 1 (-1) z s).const_mul _)
  have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 : ℂ) / (u + z)) s :=
    (differentiableAt_const 1).div (differentiableAt_id.add (differentiableAt_const z))
      (fun h ↦ hsnz (eq_neg_of_add_eq_zero_left h))
  have hd2 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 : ℂ) / (1 - u)) s :=
    (differentiableAt_const 1).div ((differentiableAt_const 1).sub differentiableAt_id)
      (sub_ne_zero.mpr (Ne.symm hs1))
  have hd3 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 : ℂ) / (1 - u - z)) s :=
    (differentiableAt_const 1).div
      (((differentiableAt_const 1).sub differentiableAt_id).sub (differentiableAt_const z))
      (fun h ↦ hs1mz (by linear_combination -h))
  have hd4 : DifferentiableAt ℂ (fun u : ℂ ↦ (1 : ℂ) / u) s :=
    (differentiableAt_const 1).div differentiableAt_id hs0
  have hpol : DifferentiableAt ℂ (fun u : ℂ ↦
      (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
        (completedZetaOmega F (-z) * (1 / (u + z) + 1 / (1 - u)) +
          completedZetaOmega F z * (1 / (1 - u - z) + 1 / u))) s :=
    ((hd1.add hd2).const_mul _ |>.add ((hd3.add hd4).const_mul _)).const_mul _
  rw [converseSplitContinuation_def]
  exact (hpol.add (hint_diff.const_mul _)).differentiableWithinAt

/-! ### Part 3: Non-Circular Derivation of Eq. (4.13) and Theorem 2.2 -/

private lemma integrableOn_cpow_Ioi_one {w : ℂ} (hw : w.re < -1) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ w) (Ioi (1 : ℝ)) volume := by
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ w) (volume.restrict (Ioi (1 : ℝ))) :=
    (continuousOn_of_forall_continuousAt fun x hx ↦
      Complex.continuousAt_ofReal_cpow_const x w
        (Or.inr (lt_trans zero_lt_one hx).ne')).aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_Ioi_rpow_of_lt hw zero_lt_one).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hx)]

private lemma integral_cpow_Ioi_one {w : ℂ} (hw : w.re < -1) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ w = -(w + 1)⁻¹ := by
  have hw1_ne : w + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (w + 1) / (w + 1)
  have hcont : ContinuousWithinAt f (Ici 1) 1 :=
    ((Complex.continuousAt_ofReal_cpow_const 1 (w + 1) (Or.inr one_ne_zero)).div_const
      (w + 1)).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt f ((x : ℂ) ^ w) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp hx)).ne'
    simpa only [f, add_sub_cancel_right, mul_div_cancel_left₀ _ hw1_ne] using
      (hasDerivAt_ofReal_cpow_const hx0 hw1_ne).div_const (w + 1)
  have htend : Tendsto f atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun x : ℝ ↦ ‖f x‖) =ᶠ[atTop]
        fun x : ℝ ↦ (1 / ‖w + 1‖) * x ^ (-(-(w.re + 1))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [f, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re, neg_neg]
      ring
    have h0 : Tendsto (fun x : ℝ ↦ (1 / ‖w + 1‖) * x ^ (-(-(w.re + 1)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < -(w.re + 1))).const_mul
        (1 / ‖w + 1‖)
    exact h0.congr' hnorm.symm
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_cpow_Ioi_one hw) htend]
  simp only [f, Complex.ofReal_one, Complex.one_cpow, zero_sub, one_div]

private lemma prefactor_steen_mul_eq (z : ℂ) :
    ((((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (z / 2)) *
      ((2 : ℂ) ^ ((nrComplexPlaces F : ℂ) * z + 1) / (4 * Real.pi : ℂ) ^ nrComplexPlaces F) =
      (2 / (4 * Real.pi : ℂ) ^ nrComplexPlaces F) *
        (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) := by
  let d := Module.finrank ℚ F; let r₂ := nrComplexPlaces F; let D : ℝ := (absDiscr F : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (absDiscr_pos F)
  have h4eq : ((D / ((4 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) ^ (z / 2) =
      ((D / Real.pi ^ d : ℝ) : ℂ) ^ (z / 2) * (((4 : ℝ) ^ r₂ : ℝ) : ℂ) ^ (-z / 2) := by
    rw [show D / ((4 : ℝ) ^ r₂ * Real.pi ^ d) = (D / Real.pi ^ d) / (4 : ℝ) ^ r₂ by ring,
      ofReal_div_cpow (div_pos hD (pow_pos Real.pi_pos d)) (by positivity)]
    congr 2; ring
  have h42 : (((4 : ℝ) ^ r₂ : ℝ) : ℂ) ^ (-z / 2) * (2 : ℂ) ^ ((r₂ : ℂ) * z + 1) = 2 := by
    have hpow4 : (4 : ℝ) ^ r₂ = (2 : ℝ) ^ (2 * r₂) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have h4c : (((4 : ℝ) ^ r₂ : ℝ) : ℂ) ^ (-z / 2) = (2 : ℂ) ^ (-((r₂ : ℂ) * z)) := by
      rw [hpow4, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_log (by positivity),
        Real.log_pow]
      congr 1; push_cast; rw [Complex.ofReal_log zero_le_two]; push_cast; ring
    rw [h4c, ← Complex.cpow_add _ _ two_ne_zero,
      show -((r₂ : ℂ) * z) + ((r₂ : ℂ) * z + 1) = 1 by ring, Complex.cpow_one]
  rw [h4eq]
  linear_combination
    (((D / Real.pi ^ d : ℝ) : ℂ) ^ (z / 2) / (4 * Real.pi : ℂ) ^ r₂) * h42

private lemma guinandIota_inv_solve (z : ℂ)
    (hId : ∀ x : ℝ, 0 < x → guinandIota F z (x : ℂ) = guinandIota F (-z) (x⁻¹ : ℂ))
    {x : ℝ} (hx : 1 < x) :
    (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
        fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ) =
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (-z / 2) * (x : ℂ) *
          fieldSteenSeries F (-z) (x : ℂ) +
        (2 : ℂ) ^ (Module.finrank ℚ F - 1) * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) *
          (completedZetaOmega F (-z) * ((x : ℂ) ^ (-z) - (x : ℂ)) -
            completedZetaOmega F z * ((x : ℂ) ^ (1 - z) - 1)) := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hid := hId x⁻¹ (inv_pos.mpr hx_pos)
  conv_rhs at hid => rw [Complex.ofReal_inv, inv_inv]
  let B : ℝ := (absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F
  have hB_pos : 0 < B := div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (pow_pos Real.pi_pos _)
  have hB_inv_l : ((Real.pi ^ Module.finrank ℚ F : ℂ) * ((x⁻¹ : ℝ) : ℂ) / (absDiscr F : ℂ)) ^
      (-z / 2) = (B : ℂ) ^ (z / 2) * (x : ℂ) ^ (z / 2) := by
    rw [show (Real.pi ^ Module.finrank ℚ F : ℂ) * ((x⁻¹ : ℝ) : ℂ) / (absDiscr F : ℂ) =
        (((B * x)⁻¹ : ℝ) : ℂ) by dsimp only [B]; push_cast; field_simp,
      ofReal_inv_cpow (mul_pos hB_pos hx_pos), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hB_pos.le hx_pos.le, show -(-z / 2) = z / 2 by ring]
  have hB_r : ((Real.pi ^ Module.finrank ℚ F : ℂ) * (x : ℂ) / (absDiscr F : ℂ)) ^ (z / 2) =
      (B : ℂ) ^ (-z / 2) * (x : ℂ) ^ (z / 2) := by
    rw [show (Real.pi ^ Module.finrank ℚ F : ℂ) * (x : ℂ) / (absDiscr F : ℂ) =
        ((x / B : ℝ) : ℂ) by dsimp only [B]; push_cast; field_simp,
      ofReal_div_cpow hx_pos hB_pos, neg_div, mul_comm]
  have hpow_l : ∀ w : ℂ, ((x⁻¹ : ℝ) : ℂ) ^ w * (x : ℂ) ^ ((1 - z) / 2) =
      (x : ℂ) ^ ((1 - z) / 2 - w) := fun w ↦ by
    rw [ofReal_inv_cpow hx_pos w, ← Complex.cpow_add _ _ hx_ne]; congr 1; ring
  have hpow_r : ∀ w : ℂ, (x : ℂ) ^ w * (x : ℂ) ^ ((1 - z) / 2) =
      (x : ℂ) ^ (w + (1 - z) / 2) := fun w ↦ by rw [← Complex.cpow_add _ _ hx_ne]
  have hsteen_l : (x : ℂ) ^ (z / 2) * ((x⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      (x : ℂ) ^ ((1 - z) / 2) = 1 := by
    rw [ofReal_inv_cpow hx_pos _, ← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne,
      show z / 2 + -(1 / 2 : ℂ) + (1 - z) / 2 = 0 by ring, Complex.cpow_zero]
  have hsteen_r :
      (x : ℂ) ^ (z / 2) * (x : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ ((1 - z) / 2) = (x : ℂ) := by
    rw [← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne,
      show z / 2 + (1 / 2 : ℂ) + (1 - z) / 2 = 1 by ring, Complex.cpow_one]
  have h2d : (2 : ℂ) ^ Module.finrank ℚ F / 2 = (2 : ℂ) ^ (Module.finrank ℚ F - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel Module.finrank_pos, pow_succ]
    simp
  have hmul := congrArg (· * ((x : ℂ) ^ ((1 - z) / 2) / 2)) hid
  simp only [guinandIota_apply, neg_neg, sub_neg_eq_add] at hmul
  rw [hB_inv_l, hB_r] at hmul
  have h1l := hpow_l ((z - 1) / 2); rw [show (1 - z) / 2 - (z - 1) / 2 = 1 - z by ring] at h1l
  have h2l := hpow_l ((1 - z) / 2); rw [sub_self, Complex.cpow_zero] at h2l
  have h1r := hpow_r ((-z - 1) / 2); rw [show (-z - 1) / 2 + (1 - z) / 2 = -z by ring] at h1r
  have h2r := hpow_r ((1 + z) / 2)
  rw [show (1 + z) / 2 + (1 - z) / 2 = 1 by ring, Complex.cpow_one] at h2r
  have hmul' := hmul
  rw [show ((B : ℂ) ^ (z / 2) * (x : ℂ) ^ (z / 2) * 2 * ((x⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ) +
      (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) *
        completedZetaOmega F z *
        (((x⁻¹ : ℝ) : ℂ) ^ ((z - 1) / 2) - ((x⁻¹ : ℝ) : ℂ) ^ ((1 - z) / 2))) *
        ((x : ℂ) ^ ((1 - z) / 2) / 2) =
      (B : ℂ) ^ (z / 2) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ) +
        (2 : ℂ) ^ (Module.finrank ℚ F - 1) * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * completedZetaOmega F z * ((x : ℂ) ^ (1 - z) - 1) by
        calc _ = (B : ℂ) ^ (z / 2) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ) *
              ((x : ℂ) ^ (z / 2) * ((x⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ ((1 - z) / 2)) +
            ((2 : ℂ) ^ Module.finrank ℚ F / 2) * (Real.pi : ℂ) ^ nrComplexPlaces F *
              (laurentLeadZero F : ℂ) * completedZetaOmega F z *
              (((x⁻¹ : ℝ) : ℂ) ^ ((z - 1) / 2) * (x : ℂ) ^ ((1 - z) / 2) -
                ((x⁻¹ : ℝ) : ℂ) ^ ((1 - z) / 2) * (x : ℂ) ^ ((1 - z) / 2)) := by ring
          _ = _ := by rw [hsteen_l, mul_one, h2d, h1l, h2l],
    show ((B : ℂ) ^ (-z / 2) * (x : ℂ) ^ (z / 2) * 2 * (x : ℂ) ^ (1 / 2 : ℂ) *
        fieldSteenSeries F (-z) (x : ℂ) +
      (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) *
        completedZetaOmega F (-z) * ((x : ℂ) ^ ((-z - 1) / 2) - (x : ℂ) ^ ((1 + z) / 2))) *
        ((x : ℂ) ^ ((1 - z) / 2) / 2) =
      (B : ℂ) ^ (-z / 2) * (x : ℂ) * fieldSteenSeries F (-z) (x : ℂ) +
        (2 : ℂ) ^ (Module.finrank ℚ F - 1) * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * completedZetaOmega F (-z) * ((x : ℂ) ^ (-z) - (x : ℂ)) by
        calc _ = (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ) *
              ((x : ℂ) ^ (z / 2) * (x : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ ((1 - z) / 2)) +
            ((2 : ℂ) ^ Module.finrank ℚ F / 2) * (Real.pi : ℂ) ^ nrComplexPlaces F *
              (laurentLeadZero F : ℂ) * completedZetaOmega F (-z) *
              ((x : ℂ) ^ ((-z - 1) / 2) * (x : ℂ) ^ ((1 - z) / 2) -
                (x : ℂ) ^ ((1 + z) / 2) * (x : ℂ) ^ ((1 - z) / 2)) := by ring
          _ = _ := by rw [hsteen_r, h2d, h1r, h2r]; ring] at hmul'
  linear_combination hmul'

private lemma omegaPairDirichlet_eq_integral_Ioi_zero {z s : ℂ} (hs1 : 1 < s.re)
    (hsz : 1 - z.re < s.re) :
    omegaPairDirichlet F z s =
      (2 / (4 * Real.pi : ℂ) ^ nrComplexPlaces F) *
        (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ (z / 2) *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ) ∧
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ))
        (Ioi (0 : ℝ)) volume := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  let D : ℝ := (absDiscr F : ℝ); let A₀ : ℝ := D / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (absDiscr_pos F)
  have hA₀_ne : (A₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hD_pos (by positivity)).ne'
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs1
  have hsz_m : -z.re < s.re := by linarith
  have hsz' : 1 + (-z).re < s.re := by simp only [neg_re]; linarith
  let g₀ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * steenVF F z (((Real.pi ^ d * x / D) ^ 2 : ℝ) : ℂ)
  have hg₀_int : IntegrableOn g₀ (Ioi (0 : ℝ)) volume := by
    simpa only [g₀, ← absDiscr_def] using integrableOn_cpow_mul_steenVF_sq F hs0 hsz_m
  let F_term : ℕ → ℝ → ℂ := fun n x ↦
    if n = 0 then 0 else fieldDivisorSum F (-z) n * (x : ℂ) ^ (s - 1) *
      steenVF F z (((Real.pi ^ d * (n : ℝ) * x / D) ^ 2 : ℝ) : ℂ)
  have hF_scale : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ Ioi (0 : ℝ),
      F_term n x = (fieldDivisorSum F (-z) n * (n : ℂ) ^ (1 - s)) * g₀ ((n : ℝ) * x) := by
    intro n hn x hx
    have hn_ne0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne0
    have hpow : (((n : ℝ) * x : ℝ) : ℂ) ^ (s - 1) = (n : ℂ) ^ (s - 1) * (x : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n)
        (mem_Ioi.mp hx).le, Complex.ofReal_natCast]
    have hinv : (n : ℂ) ^ (1 - s) * (n : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hn_ne, show (1 - s) + (s - 1) = 0 by ring, Complex.cpow_zero]
    simp only [F_term, hn_ne0, ↓reduceIte, g₀]
    rw [hpow, show Real.pi ^ d * ((n : ℝ) * x) / D = Real.pi ^ d * (n : ℝ) * x / D by ring]
    linear_combination (fieldDivisorSum F (-z) n * (x : ℂ) ^ (s - 1) *
      steenVF F z (((Real.pi ^ d * (n : ℝ) * x / D) ^ 2 : ℝ) : ℂ)) * hinv.symm
  have hF_int : ∀ n : ℕ, IntegrableOn (F_term n) (Ioi (0 : ℝ)) volume := fun n ↦ by
    by_cases hn : n = 0
    · simp [F_term, hn]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hsc : IntegrableOn (fun x ↦ g₀ ((n : ℝ) * x)) (Ioi (0 : ℝ)) volume :=
        (integrableOn_Ioi_comp_mul_left_iff g₀ 0 (Nat.cast_pos.mpr hn1)).mpr
          (by simpa only [mul_zero] using hg₀_int)
      exact IntegrableOn.congr_fun (Integrable.const_mul hsc _)
        (fun x hx ↦ (hF_scale hn1 x hx).symm) measurableSet_Ioi
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F_term n x‖) := by
    refine ((summable_norm_fieldDivisorSum_div_cpow F (-z) hs1 hsz').mul_right
      (∫ t in Ioi (0 : ℝ), ‖g₀ t‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn : n = 0
    · simp [F_term, hn]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have heq_norm : (∫ x in Ioi (0 : ℝ), ‖F_term n x‖) =
          (‖fieldDivisorSum F (-z) n‖ * (n : ℝ) ^ (1 - s.re)) *
            ((n : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), ‖g₀ t‖) := by
        have hcongr : EqOn (fun x ↦ ‖F_term n x‖)
            (fun x ↦ (‖fieldDivisorSum F (-z) n‖ * (n : ℝ) ^ (1 - s.re)) * ‖g₀ ((n : ℝ) * x)‖)
            (Ioi (0 : ℝ)) := fun x hx ↦ by
          dsimp only
          rw [hF_scale hn1 x hx, norm_mul, norm_mul, ← Complex.ofReal_natCast n,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          integral_comp_mul_left_Ioi (fun t ↦ ‖g₀ t‖) 0 hn_pos, mul_zero, smul_eq_mul]
      have hterm_norm : ‖if n = 0 then 0 else fieldDivisorSum F (-z) n / (n : ℂ) ^ s‖ =
          ‖fieldDivisorSum F (-z) n‖ * (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ := by
        simp only [hn, ↓reduceIte, norm_div]
        rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          show (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ from by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring]
        ring
      rw [heq_norm, hterm_norm]; ring_nf; exact le_rfl
  let μ := volume.restrict (Ioi (0 : ℝ))
  have haesm_sum : AEStronglyMeasurable (fun x : ℝ ↦ ∑' n : ℕ, F_term n x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ (hF_int n).1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hsumm : Summable (F_term · x) := by
      refine ((summable_fieldSteenTerm_ofReal F z (mem_Ioi.mp hx)).mul_left
        ((x : ℂ) ^ (s - 1))).congr fun n ↦ ?_
      by_cases hn : n = 0 <;> simp only [F_term, hn, ↓reduceIte, mul_zero]; dsimp only [D, d]; ring
    simpa only [Finset.sum_apply] using hsumm.hasSum.tendsto_sum_nat
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ ∑' n : ℕ, F_term n x) μ := by
    have htsum_ne : (∑' n : ℕ, ∫⁻ x : ℝ, ‖F_term n x‖ₑ ∂μ) < ⊤ := by
      have h_eq : (fun n : ℕ ↦ ∫⁻ x : ℝ, ‖F_term n x‖ₑ ∂μ) =
          fun n ↦ ENNReal.ofReal (∫ x : ℝ, ‖F_term n x‖ ∂μ) :=
        funext fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
      rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hF_sum]
      exact ENNReal.ofReal_lt_top
    exact ((lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
      (lintegral_tsum fun n ↦ (hF_int n).1.eNorm)).trans_lt htsum_ne
  have htsum_eq : ∀ x ∈ Ioi (0 : ℝ), ∑' n : ℕ, F_term n x =
      (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ) := fun x _ ↦ by
    rw [fieldSteenSeries_ofReal_eq_tsum F z x, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0 <;> simp only [F_term, hn, ↓reduceIte, mul_zero]; dsimp only [D, d]; ring
  have htsum_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ))
      (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun ⟨haesm_sum, hfin⟩ htsum_eq measurableSet_Ioi
  have hfub := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq] at hfub
  let K : ℂ := (2 : ℂ) ^ ((r₂ : ℂ) * z + 1) / ((4 * Real.pi : ℂ) ^ r₂)
  have hmell : K * ∫ t in Ioi (0 : ℝ), g₀ t =
      (A₀ : ℂ) ^ s * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
        Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂ := by
    simpa only [g₀, K, A₀, ← absDiscr_def] using mellin_steenVF_sq F hs0 hsz_m
  have hterm_val : ∀ n : ℕ, (if n = 0 then 0 else fieldDivisorSum F (-z) n / (n : ℂ) ^ s) *
        ((A₀ : ℂ) ^ (s + z / 2) * Complex.Gamma (s / 2) ^ r₁ *
          Complex.Gamma ((s + z) / 2) ^ r₁ * Complex.Gamma s ^ r₂ *
          Complex.Gamma (s + z) ^ r₂) =
      (A₀ : ℂ) ^ (z / 2) * K * ∫ x in Ioi (0 : ℝ), F_term n x := fun n ↦ by
    by_cases hn : n = 0
    · simp [F_term, hn]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hint_n : ∫ x in Ioi (0 : ℝ), F_term n x =
          (fieldDivisorSum F (-z) n / (n : ℂ) ^ s) * ∫ t in Ioi (0 : ℝ), g₀ t := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ hF_scale hn1 x hx),
          integral_const_mul, integral_comp_mul_left_Ioi g₀ 0 hn_pos, mul_zero,
          Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
        have hpow_n : (n : ℂ) ^ (1 - s) * (n : ℂ)⁻¹ = ((n : ℂ) ^ s)⁻¹ := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hn_ne,
            show 1 - s + -1 = -s by ring, Complex.cpow_neg]
        rw [div_eq_mul_inv, ← hpow_n]; ring
      have hA_mul : (A₀ : ℂ) ^ (z / 2) * (A₀ : ℂ) ^ s = (A₀ : ℂ) ^ (s + z / 2) := by
        rw [← Complex.cpow_add _ _ hA₀_ne]; congr 1; ring
      simp only [hn, ↓reduceIte]
      rw [hint_n, show (A₀ : ℂ) ^ (z / 2) * K *
          ((fieldDivisorSum F (-z) n / (n : ℂ) ^ s) * ∫ t in Ioi (0 : ℝ), g₀ t) =
        (fieldDivisorSum F (-z) n / (n : ℂ) ^ s) * ((A₀ : ℂ) ^ (z / 2) *
          (K * ∫ t in Ioi (0 : ℝ), g₀ t)) by ring, hmell]
      linear_combination (fieldDivisorSum F (-z) n / (n : ℂ) ^ s) *
        (Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
          Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂) * hA_mul.symm
  have hhas_dir : HasSum (fun n : ℕ ↦
      (if n = 0 then 0 else fieldDivisorSum F (-z) n / (n : ℂ) ^ s) *
        ((A₀ : ℂ) ^ (s + z / 2) * Complex.Gamma (s / 2) ^ r₁ *
          Complex.Gamma ((s + z) / 2) ^ r₁ * Complex.Gamma s ^ r₂ *
          Complex.Gamma (s + z) ^ r₂))
      (omegaPairDirichlet F z s) := by
    have hdir := (hasSum_fieldDivisorSum_div_cpow F (-z) hs1 hsz').mul_right
      ((A₀ : ℂ) ^ (s + z / 2) * Complex.Gamma (s / 2) ^ r₁ *
        Complex.Gamma ((s + z) / 2) ^ r₁ * Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂)
    have hL : (dedekindZetaC F s * dedekindZetaC F (s - -z)) *
        ((A₀ : ℂ) ^ (s + z / 2) * Complex.Gamma (s / 2) ^ r₁ *
          Complex.Gamma ((s + z) / 2) ^ r₁ * Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂) =
        omegaPairDirichlet F z s := by
      rw [omegaPairDirichlet_apply, LSeries_fieldDivisorSum F (-z) hs1 hsz']
      dsimp only [A₀, d, r₁, r₂]; ring
    rwa [hL] at hdir
  have heq_main := hhas_dir.unique ((hfub.mul_left ((A₀ : ℂ) ^ (z / 2) * K)).congr_fun hterm_val)
  rw [prefactor_steen_mul_eq F z] at heq_main
  exact ⟨heq_main, htsum_int⟩

/-- **Theorem 2.2 (Split integral identity, Eqs. 4.11–4.13)**: assuming the Ramanujan–Guinand
relation `guinandIota F z x = guinandIota F (-z) x⁻¹` on `(0, ∞)`, for `1 < s.re` and
`1 - z.re < s.re`, `omegaPairDirichlet F z s = converseSplitContinuation F z s`, proved without
functional-equation lemmas. -/
theorem omegaPairDirichlet_eq_converseSplitContinuation_of_guinandIota {z s : ℂ}
    (hId : ∀ x : ℝ, 0 < x → guinandIota F z (x : ℂ) = guinandIota F (-z) (x⁻¹ : ℂ))
    (hs1 : 1 < s.re) (hsz : 1 - z.re < s.re) :
    omegaPairDirichlet F z s = converseSplitContinuation F z s := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  let B : ℝ := (absDiscr F : ℝ) / Real.pi ^ d
  have ⟨hdir, hint_Ioi⟩ := omegaPairDirichlet_eq_integral_Ioi_zero F hs1 hsz
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ))
      (Ioc (0 : ℝ) 1) := hint_Ioi.mono_set Ioc_subset_Ioi_self
  have hint_Ioi1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ))
      (Ioi (1 : ℝ)) := hint_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ)) =
      (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ)) +
        ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ) := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 (mem_Ioi.mp hx2)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hdisj measurableSet_Ioi hint_Ioc
      hint_Ioi1, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have himage : (Inv.inv : ℝ → ℝ) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨inv_pos.mpr (lt_trans zero_lt_one (mem_Ioi.mp hx)),
        inv_lt_one_of_one_lt₀ (mem_Ioi.mp hx)⟩
    · rintro ⟨hy0, hy1⟩; exact ⟨y⁻¹, (one_lt_inv₀ hy0).mpr hy1, inv_inv y⟩
  have hderiv_inv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (Inv.inv : ℝ → ℝ) (-(x ^ 2)⁻¹) (Ioi 1) x := fun x hx ↦
    (hasDerivAt_inv (lt_trans zero_lt_one (mem_Ioi.mp hx)).ne').hasDerivWithinAt
  have hsub_inv : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ)) =
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ) := by
    rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_inv
      (fun _ _ _ _ h ↦ inv_inj.mp h)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)), Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, ofReal_inv_cpow hx_pos (s - 1),
      show ((x : ℂ) ^ 2)⁻¹ = (x : ℂ) ^ (-2 : ℂ) by rw [← Complex.cpow_two, Complex.cpow_neg],
      ← mul_assoc, ← Complex.cpow_add _ _ hx_ne, show (-2 : ℂ) + -(s - 1) = -s - 1 by ring]
  have hp1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1 - z)) (Ioi (1 : ℝ)) :=
    integrableOn_cpow_Ioi_one (by simp only [sub_re, neg_re, one_re]; linarith)
  have hp2 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (Ioi (1 : ℝ)) :=
    integrableOn_cpow_Ioi_one (by simp only [neg_re]; linarith)
  have hp3 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - z)) (Ioi (1 : ℝ)) :=
    integrableOn_cpow_Ioi_one (by simp only [sub_re, neg_re]; linarith)
  have hp4 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_cpow_Ioi_one (by simp only [sub_re, neg_re, one_re]; linarith)
  have hi_negz : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (-s) * (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ))
      (Ioi (1 : ℝ)) :=
    IntegrableOn.congr_fun
      (Integrable.const_mul (integrableOn_cpow_mul_fieldSteenSeries F (-s) (-z))
        ((B : ℂ) ^ (-z / 2)))
      (fun _ _ ↦ by ring) measurableSet_Ioi
  have hi_posz : IntegrableOn
      (fun x : ℝ ↦ (B : ℂ) ^ (z / 2) * ((x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ)))
      (Ioi (1 : ℝ)) :=
    Integrable.const_mul hint_Ioi1 ((B : ℂ) ^ (z / 2))
  let C_pol : ℂ := (2 : ℂ) ^ (d - 1) * (Real.pi : ℂ) ^ r₂ * (laurentLeadZero F : ℂ)
  have hcongr_inv : EqOn
      (fun x : ℝ ↦ (B : ℂ) ^ (z / 2) *
        ((x : ℂ) ^ (-s - 1) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ)))
      (fun x : ℝ ↦
        ((x : ℂ) ^ (-s) * (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ)) +
          (C_pol * completedZetaOmega F (-z) * ((x : ℂ) ^ (-s - 1 - z) - (x : ℂ) ^ (-s)) -
            C_pol * completedZetaOmega F z * ((x : ℂ) ^ (-s - z) - (x : ℂ) ^ (-s - 1))))
      (Ioi (1 : ℝ)) := fun x hx ↦ by
    have hx_ne : (x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one (mem_Ioi.mp hx)).ne'
    have h1 := congrArg ((x : ℂ) ^ (-s - 1) * ·) (guinandIota_inv_solve F z hId (mem_Ioi.mp hx))
    have hp_id1 : (x : ℂ) ^ (-s - 1) * (x : ℂ) = (x : ℂ) ^ (-s) := by
      conv_lhs => rhs; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
    have hp_id2 : (x : ℂ) ^ (-s - 1) * ((x : ℂ) ^ (-z) - (x : ℂ)) =
        (x : ℂ) ^ (-s - 1 - z) - (x : ℂ) ^ (-s) := by
      rw [mul_sub, ← Complex.cpow_add _ _ hx_ne, hp_id1, show -s - 1 + -z = -s - 1 - z by ring]
    have hp_id3 : (x : ℂ) ^ (-s - 1) * ((x : ℂ) ^ (1 - z) - 1) =
        (x : ℂ) ^ (-s - z) - (x : ℂ) ^ (-s - 1) := by
      rw [mul_sub, mul_one, ← Complex.cpow_add _ _ hx_ne, show -s - 1 + (1 - z) = -s - z by ring]
    dsimp only
    rw [show (B : ℂ) ^ (z / 2) * ((x : ℂ) ^ (-s - 1) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ)) =
      (x : ℂ) ^ (-s - 1) * ((B : ℂ) ^ (z / 2) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ)) by ring, h1]
    dsimp only [C_pol, B, d, r₂] at hp_id1 hp_id2 hp_id3 ⊢
    linear_combination (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ) * hp_id1 +
      C_pol * completedZetaOmega F (-z) * hp_id2 - C_pol * completedZetaOmega F z * hp_id3
  have hint_pol : IntegrableOn (fun x : ℝ ↦
      C_pol * completedZetaOmega F (-z) * ((x : ℂ) ^ (-s - 1 - z) - (x : ℂ) ^ (-s)) -
        C_pol * completedZetaOmega F z * ((x : ℂ) ^ (-s - z) - (x : ℂ) ^ (-s - 1)))
      (Ioi (1 : ℝ)) :=
    (Integrable.const_mul (hp1.sub hp2) _).sub (Integrable.const_mul (hp3.sub hp4) _)
  have hint_pol_val :
      (∫ x in Ioi (1 : ℝ),
        C_pol * completedZetaOmega F (-z) * ((x : ℂ) ^ (-s - 1 - z) - (x : ℂ) ^ (-s)) -
          C_pol * completedZetaOmega F z * ((x : ℂ) ^ (-s - z) - (x : ℂ) ^ (-s - 1))) =
      C_pol * completedZetaOmega F (-z) * (1 / (s + z) + 1 / (1 - s)) +
        C_pol * completedZetaOmega F z * (1 / (1 - s - z) + 1 / s) := by
    have h1 : IntegrableOn (fun x : ℝ ↦
        C_pol * completedZetaOmega F (-z) * ((x : ℂ) ^ (-s - 1 - z) - (x : ℂ) ^ (-s)))
        (Ioi (1 : ℝ)) := Integrable.const_mul (hp1.sub hp2) _
    have h2 : IntegrableOn (fun x : ℝ ↦
        C_pol * completedZetaOmega F z * ((x : ℂ) ^ (-s - z) - (x : ℂ) ^ (-s - 1)))
        (Ioi (1 : ℝ)) := Integrable.const_mul (hp3.sub hp4) _
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_sub hp1 hp2, integral_sub hp3 hp4,
      integral_cpow_Ioi_one (by simp only [sub_re, neg_re, one_re]; linarith),
      integral_cpow_Ioi_one (by simp only [neg_re]; linarith),
      integral_cpow_Ioi_one (by simp only [sub_re, neg_re]; linarith),
      integral_cpow_Ioi_one (by simp only [sub_re, neg_re, one_re]; linarith)]
    have he1 : -((-s - 1 - z) + 1)⁻¹ - -((-s) + 1)⁻¹ = 1 / (s + z) + 1 / (1 - s) := by
      rw [show -s - 1 - z + 1 = -(s + z) by ring, show -s + 1 = 1 - s by ring,
        inv_neg, neg_neg, one_div, one_div]; ring
    have he2 : -((-s - z) + 1)⁻¹ - -((-s - 1) + 1)⁻¹ = -(1 / (1 - s - z) + 1 / s) := by
      rw [show -s - z + 1 = 1 - s - z by ring, show -s - 1 + 1 = -s by ring,
        inv_neg, neg_neg, one_div, one_div]; ring
    rw [he1, he2]; ring
  have hint_eq_sub : (B : ℂ) ^ (z / 2) *
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) * fieldSteenSeries F z ((x⁻¹ : ℝ) : ℂ) =
      (∫ x in Ioi (1 : ℝ),
        (x : ℂ) ^ (-s) * (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ)) +
      (C_pol * completedZetaOmega F (-z) * (1 / (s + z) + 1 / (1 - s)) +
        C_pol * completedZetaOmega F z * (1 / (1 - s - z) + 1 / s)) := by
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hcongr_inv,
      integral_add hi_negz hint_pol, hint_pol_val]
  have hpref_C : (2 / (4 * Real.pi : ℂ) ^ r₂) * C_pol =
      (2 : ℂ) ^ r₁ * (laurentLeadZero F : ℂ) := by
    have hrank : r₁ + 2 * r₂ = d := card_add_two_mul_card_eq_rank F
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h4pi_ne : (4 * Real.pi : ℂ) ^ r₂ ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hpi_ne)
    have hpow_2 : (2 : ℂ) * (2 : ℂ) ^ (d - 1) = (2 : ℂ) ^ r₁ * (4 : ℂ) ^ r₂ := by
      rw [← pow_succ', Nat.sub_add_cancel Module.finrank_pos,
        ← show r₁ + 2 * r₂ = Module.finrank ℚ F from hrank, pow_add,
        show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 r₂]
    dsimp only [C_pol]; rw [mul_pow] at h4pi_ne ⊢; field_simp [h4pi_ne, hpi_ne]
    linear_combination (laurentLeadZero F : ℂ) * hpow_2
  have hint_add : (∫ x in Ioi (1 : ℝ),
        ((x : ℂ) ^ (-s) * (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ) +
          (x : ℂ) ^ (s - 1) * (B : ℂ) ^ (z / 2) * fieldSteenSeries F z (x : ℂ))) =
      (∫ x in Ioi (1 : ℝ),
        (x : ℂ) ^ (-s) * (B : ℂ) ^ (-z / 2) * fieldSteenSeries F (-z) (x : ℂ)) +
      (B : ℂ) ^ (z / 2) * ∫ x in Ioi (1 : ℝ),
        (x : ℂ) ^ (s - 1) * fieldSteenSeries F z (x : ℂ) := by
    rw [← integral_const_mul, ← integral_add hi_negz hi_posz]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hdir, hsplit, hsub_inv, mul_add, mul_assoc (2 / (4 * Real.pi : ℂ) ^ r₂), hint_eq_sub,
    converseSplitContinuation_apply, hint_add]
  dsimp only [B, d, r₁, r₂] at hpref_C ⊢
  linear_combination
    (completedZetaOmega F (-z) * (1 / (s + z) + 1 / (1 - s)) +
      completedZetaOmega F z * (1 / (1 - s - z) + 1 / s)) * hpref_C

/-- Analytic continuation of Eq. (4.13) to $\mathbb{C} \setminus \{0, 1, -z, 1 - z\}$, derived
directly from a Ramanujan–Guinand transformation hypothesis `hId` on $(0, \infty)$ without
invoking `completedZetaOmega_one_sub` or `completedDedekindZeta_one_sub`. -/
theorem converseSplitContinuation_eq_completedZetaOmega_mul_of_guinandIota {z : ℂ}
    (hId : ∀ x : ℝ, 0 < x → guinandIota F z (x : ℂ) = guinandIota F (-z) (x⁻¹ : ℂ))
    {s : ℂ} (hs : s ∉ ({0, 1, -z, 1 - z} : Set ℂ)) :
    converseSplitContinuation F z s = completedZetaOmega F s * completedZetaOmega F (s + z) := by
  let S : Set ℂ := {0, 1, -z, 1 - z}; let U : Set ℂ := Sᶜ
  have hS_count : S.Countable := (Set.Finite.insert 0 (Set.Finite.insert 1
    (Set.Finite.insert (-z) (Set.finite_singleton (1 - z))))).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hconn : IsPreconnected U := (hS_count.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have han2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ completedZetaOmega F w * completedZetaOmega F (w + z))
      U := fun w hw ↦ by
    simp only [U, S, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
    rcases hw with ⟨hw0, hw1, hwnz, hw1mz⟩
    have hw_ne : w ∈ ({0, 1}ᶜ : Set ℂ) := by simp [hw0, hw1]
    have hwz_ne : w + z ∈ ({0, 1}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hwnz (eq_neg_of_add_eq_zero_left h), fun h ↦ hw1mz (by linear_combination h)⟩
    exact (analyticOnNhd_completedZetaOmega F w hw_ne).mul
      ((analyticOnNhd_completedZetaOmega F (w + z) hwz_ne).comp
        (f := fun u : ℂ ↦ u + z) (analyticAt_id.add analyticAt_const))
  let s₀ : ℂ := ((max 1 (1 - z.re) + 1 : ℝ) : ℂ)
  have hs₀_re1 : 1 < s₀.re := by
    simp only [s₀, Complex.ofReal_re]; linarith [le_max_left 1 (1 - z.re)]
  have hs₀_rez : 1 - z.re < s₀.re := by
    simp only [s₀, Complex.ofReal_re]; linarith [le_max_right 1 (1 - z.re)]
  have hs₀_mem : s₀ ∈ U := by
    simp only [U, S, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      have := congrArg Complex.re h <;> simp only [zero_re, one_re, neg_re, sub_re] at this <;>
      linarith
  have hopen_half : IsOpen {w : ℂ | 1 < w.re ∧ 1 - z.re < w.re} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hev : converseSplitContinuation F z =ᶠ[𝓝 s₀]
      fun w : ℂ ↦ completedZetaOmega F w * completedZetaOmega F (w + z) := by
    filter_upwards [hopen_half.mem_nhds ⟨hs₀_re1, hs₀_rez⟩] with w ⟨hw1, hwz⟩
    rw [← omegaPairDirichlet_eq_converseSplitContinuation_of_guinandIota F hId hw1 hwz,
      omegaPairDirichlet_eq_completedZetaOmega_mul F hw1 hwz]
  exact (analyticOnNhd_converseSplitContinuation F z).eqOn_of_preconnected_of_eventuallyEq
    han2 hconn hs₀_mem hev hs

/-- Analytic continuation identifying `converseSplitContinuation F z s` with
$\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)$ for $z \notin \{0, 1, -1\}$ and
$s \notin \{0, 1, -z, 1 - z\}$. -/
theorem converseSplitContinuation_eq_completedZetaOmega_mul {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hzm1 : z ≠ -1) {s : ℂ} (hs : s ∉ ({0, 1, -z, 1 - z} : Set ℂ)) :
    converseSplitContinuation F z s = completedZetaOmega F s * completedZetaOmega F (s + z) :=
  converseSplitContinuation_eq_completedZetaOmega_mul_of_guinandIota F
    (fun x hx ↦ guinandIota_eq F hz0 hz1 hzm1 (by simpa using hx)) hs

/-- **Theorem 2.2**: assuming the Ramanujan–Guinand
transformation `guinandIota F z x = guinandIota F (-z) x⁻¹` for real $x > 0$, the completed
product satisfies $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z) =
\Omega_{\mathbb{F}}(1 - s)\Omega_{\mathbb{F}}(1 - s - z)$ for every
$s \notin \{0, 1, -z, 1 - z\}$, derived via `converseSplitContinuation` without invoking
`completedZetaOmega_one_sub` or `completedDedekindZeta_one_sub`. -/
theorem completedZetaOmega_mul_one_sub_of_guinandIota {z : ℂ}
    (hId : ∀ x : ℝ, 0 < x → guinandIota F z (x : ℂ) = guinandIota F (-z) (x⁻¹ : ℂ))
    {s : ℂ} (hs : s ∉ ({0, 1, -z, 1 - z} : Set ℂ)) :
    completedZetaOmega F s * completedZetaOmega F (s + z) =
      completedZetaOmega F (1 - s) * completedZetaOmega F (1 - s - z) := by
  have hId_neg : ∀ x : ℝ, 0 < x →
      guinandIota F (-z) (x : ℂ) = guinandIota F (- -z) (x⁻¹ : ℂ) := fun x hx ↦ by
    have h := hId x⁻¹ (inv_pos.mpr hx)
    simp only [Complex.ofReal_inv, inv_inv] at h
    rw [neg_neg]; exact h.symm
  have hs_dual : 1 - s ∉ ({0, 1, -(-z), 1 - (-z)} : Set ℂ) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs ⊢
    rcases hs with ⟨hs0, hs1, hsnz, hs1mz⟩
    refine ⟨sub_ne_zero.mpr (Ne.symm hs1), fun h ↦ hs0 (by linear_combination -h),
      fun h ↦ hs1mz (by linear_combination -h), fun h ↦ hsnz (by linear_combination -h)⟩
  rw [← converseSplitContinuation_eq_completedZetaOmega_mul_of_guinandIota F hId hs,
    converseSplitContinuation_symm,
    converseSplitContinuation_eq_completedZetaOmega_mul_of_guinandIota F hId_neg hs_dual,
    show 1 - s + -z = 1 - s - z by ring]

end Theorem22

end Papers.arxiv_2608_07094
