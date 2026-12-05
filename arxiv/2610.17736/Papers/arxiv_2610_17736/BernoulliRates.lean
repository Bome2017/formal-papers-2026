module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17736.AdditiveConcentration
public import Papers.arxiv_2610_17736.Defs
public import Papers.arxiv_2610_17736.RefinedGilardoni

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bernoulli Sums: Exact CGF, Coordinate Constants, and Rényi Tail Rates (Section 5)

Formalizes Section 5 (`sec:bernoulliSums`, lines 571–700) and the rate/tail setup of Remark 3
(lines 864–867) of `arXiv:2610.17736v1`: product Bernoulli CGF (`eq:binary-cgf`), binary Rényi
divergence `binaryRenyiDiv`, coordinate transportation constant `bernoulliKappa` (`eq:binary-kappa`)
and Ordentlich–Weinberger identity $\kappa_1(p)=\psi(p)/2$, tilted parameter `bernoulliTiltedParam`
(`eq:binary-tilt`) and per-coordinate correction `bernoulliCoordCorrection`
(`eq:binary-correction`), exact Chernoff rate/tail (`eq:binary-chernoff`), KL rate/tail
(`eq:kearns-saul`), Rényi rates `bernoulliRenyiRate` (`eq:binary-rate`) and
`bernoulliRenyiRateGtOne` (Remark 3), tail bounds (`eq:binary-tail`), and $u = 1 - 2p$ upper bounds.

## Main declarations

* `bernoulliCenteredCoord`, `cgf_bernoulliCenteredCoord`: centered Bernoulli coordinate and
  exact log-MGF (`eq:binary-cgf`).
* `binaryRenyiDiv`, `bernoulliKappa`, `bernoulliKappa_one_eq`: binary Rényi divergence and
  coordinate constant $\kappa_\alpha(p)$ (`eq:binary-kappa`) with $\kappa_1(p) = \psi(p) / 2$.
* `bernoulliTiltedParam`, `tilted_bernoulliMeasure`, `bernoulliCoordCorrection`: exponential tilt
  parameter $q_\lambda$ (`eq:binary-tilt`) and per-coordinate correction (`eq:binary-correction`).
* `sSup_chernoff_bernoulli_eq_toReal_binaryKL`,
  `measureReal_bernoulliSampleMean_sub_ge_le_binaryKL`:
  exact Chernoff rate and tail bound (`eq:binary-chernoff`).
* `bernoulliKLRate`, `measureReal_bernoulliSampleMean_sub_ge_le_klRate`,
  `measureReal_bernoulliSampleMean_sub_ge_le_mcdiarmid`: KL–Pinsker and McDiarmid rates and tails.
* `bernoulliRenyiRate`, `bernoulliRenyiRateGtOne`,
  `measureReal_bernoulliSampleMean_sub_ge_le_renyiRate`,
  `measureReal_bernoulliSampleMean_sub_ge_le_renyiRateGtOne`: subcritical and supercritical Rényi
  rates (`eq:binary-rate`) and tail bounds (`eq:binary-tail`).

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`, Section 5):
  - `eq:binary-cgf`: `cgf_bernoulliCenteredCoord`, `cgf_bernoulliCenteredSum`.
  - `eq:binary-chernoff`: `sSup_chernoff_bernoulli_eq_toReal_binaryKL`,
    `measureReal_bernoulliSampleMean_sub_ge_le_binaryKL`.
  - `eq:kearns-saul`: `bernoulliKLRate`, `measureReal_bernoulliSampleMean_sub_ge_le_klRate`.
  - `eq:binary-kappa`, `eq:binary-tilt`, `eq:binary-correction`: `bernoulliKappa`,
    `bernoulliKappa_one_eq`, `bernoulliTiltedParam`, `bernoulliCoordCorrection`.
  - `eq:binary-tail`, `eq:binary-rate`: `bernoulliRenyiRate`,
    `measureReal_bernoulliSampleMean_sub_ge_le_renyiRate`.
  - Remark 3 (lines 864–867): `bernoulliRenyiRateGtOne`,
    `measureReal_bernoulliSampleMean_sub_ge_le_renyiRateGtOne`,
    `bernoulliRenyiRate_one_sub_two_mul_le`, `bernoulliRenyiRateGtOne_one_sub_two_mul_le`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_17736

/-! ### 1. Bernoulli observable, product CGF, and probability measures on `Bool` -/

/-- Numerical indicator `Bool → ℝ` mapping `true ↦ 1` and `false ↦ 0`. -/
def bernoulliIndicator (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `bernoulliIndicator`. -/
theorem bernoulliIndicator_def (b : Bool) : bernoulliIndicator b = if b then 1 else 0 := by rfl

/-- Evaluation `bernoulliIndicator true = 1`. -/
@[simp, grind =]
theorem bernoulliIndicator_true : bernoulliIndicator true = 1 := by rfl

/-- Evaluation `bernoulliIndicator false = 0`. -/
@[simp, grind =]
theorem bernoulliIndicator_false : bernoulliIndicator false = 0 := by rfl

/-- Measurability of `bernoulliIndicator`. -/
theorem measurable_bernoulliIndicator : Measurable bernoulliIndicator := fun _ _ ↦ trivial

/-- Range bound `bernoulliIndicator b ∈ [0, 1]`. -/
theorem bernoulliIndicator_mem_Icc (b : Bool) : bernoulliIndicator b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp

private lemma bernoulliMeasure_true_singleton (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl

private lemma bernoulliMeasure_false_singleton (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl

private lemma bernoulliMeasure_real_true_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_real_false_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

/-- Every probability measure `ρ` on `Bool` equals `bernoulliMeasure true false ⟨ρ.real {true}, _⟩`.
-/
theorem eq_bernoulliMeasure_of_isProbabilityMeasure (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    ρ = bernoulliMeasure true false ⟨ρ.real {true}, by simp⟩ := by
  set q : unitInterval := ⟨ρ.real {true}, by simp⟩
  refine Measure.ext fun s _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ s),
    ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliMeasure true false q) s),
    ← measureReal_def, ← measureReal_def]
  congr 1
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · rw [show s = univ by ext b; cases b <;> simp [ht, hf], probReal_univ, probReal_univ]
  · rw [show s = {true} by ext b; cases b <;> simp [ht, hf], bernoulliMeasure_real_true_singleton]
  · rw [show s = {true}ᶜ by ext b; cases b <;> simp [ht, hf],
      measureReal_compl (measurableSet_singleton true), probReal_univ,
      show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp,
      bernoulliMeasure_real_false_singleton]
  · rw [show s = ∅ by ext b; cases b <;> simp [ht, hf], measureReal_empty, measureReal_empty]

/-- For `(p : ℝ) ∈ (0, 1)`, every measure on `Bool` is absolutely continuous wrt `Ber(p)`. -/
theorem absolutelyContinuous_bernoulliMeasure_of_mem_Ioo (ρ : Measure Bool) {p : unitInterval}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) : ρ ≪ bernoulliMeasure true false p := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hnt : true ∉ s := fun ht ↦ by
    have hle := measure_mono (μ := bernoulliMeasure true false p) (singleton_subset_iff.mpr ht)
    rw [hs, bernoulliMeasure_true_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith [hp.1]
  have hnf : false ∉ s := fun hf ↦ by
    have hle := measure_mono (μ := bernoulliMeasure true false p) (singleton_subset_iff.mpr hf)
    rw [hs, bernoulliMeasure_false_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith [hp.2]
  rw [show s = ∅ by ext b; cases b <;> simp [hnt, hnf], measure_empty]

/-- Expectation of `bernoulliIndicator` under `bernoulliMeasure true false p` is `p`. -/
@[simp, grind =]
theorem integral_bernoulliIndicator (p : unitInterval) :
    ∫ b, bernoulliIndicator b ∂bernoulliMeasure true false p = (p : ℝ) := by
  rw [integral_bernoulliMeasure]; simp

/-- Centered single-coordinate Bernoulli observable $X_1 - p$ on `Bool`. -/
def bernoulliCenteredCoord (p : ℝ) (b : Bool) : ℝ := bernoulliIndicator b - p

/-- Definitional unfolding of `bernoulliCenteredCoord`. -/
theorem bernoulliCenteredCoord_def (p : ℝ) :
    bernoulliCenteredCoord p = fun b ↦ bernoulliIndicator b - p := by rfl

/-- Pointwise evaluation of `bernoulliCenteredCoord`. -/
@[simp, grind =]
theorem bernoulliCenteredCoord_apply (p : ℝ) (b : Bool) :
    bernoulliCenteredCoord p b = bernoulliIndicator b - p := by rfl

/-- Measurability of `bernoulliCenteredCoord p`. -/
theorem measurable_bernoulliCenteredCoord (p : ℝ) : Measurable (bernoulliCenteredCoord p) :=
  measurable_bernoulliIndicator.sub_const p

/-- Range bound `bernoulliCenteredCoord p b ∈ [-p, 1 - p]`. -/
theorem bernoulliCenteredCoord_mem_Icc (p : ℝ) (b : Bool) :
    bernoulliCenteredCoord p b ∈ Icc (-p) (1 - p) := by
  rw [bernoulliCenteredCoord_apply]
  exact ⟨by linarith [(bernoulliIndicator_mem_Icc b).1],
    by linarith [(bernoulliIndicator_mem_Icc b).2]⟩

/-- Expectation of `bernoulliCenteredCoord p` under `bernoulliMeasure true false q` equals `q - p`.
-/
theorem integral_bernoulliCenteredCoord_of_measure (p : ℝ) (q : unitInterval) :
    ∫ b, bernoulliCenteredCoord p b ∂bernoulliMeasure true false q = (q : ℝ) - p := by
  rw [integral_bernoulliMeasure]; simp; ring

/-- Zero-mean property of `bernoulliCenteredCoord p` under `bernoulliMeasure true false p`. -/
theorem integral_bernoulliCenteredCoord (p : unitInterval) :
    ∫ b, bernoulliCenteredCoord p b ∂bernoulliMeasure true false p = 0 := by
  rw [integral_bernoulliCenteredCoord_of_measure, sub_self]

private lemma bernoulliTiltDenom_pos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    0 < 1 - p + p * Real.exp l := by
  rcases hp.1.eq_or_lt with rfl | hp0
  · norm_num
  · linarith [sub_nonneg.mpr hp.2, mul_pos hp0 (Real.exp_pos l)]

/-- Moment-generating function of `bernoulliCenteredCoord p` under `bernoulliMeasure true false p`.
-/
theorem mgf_bernoulliCenteredCoord (p : unitInterval) (l : ℝ) :
    mgf (bernoulliCenteredCoord p) (bernoulliMeasure true false p) l =
      Real.exp (bernoulliCenteredCgf p l) := by
  have hden := bernoulliTiltDenom_pos p.2 l
  rw [mgf, integral_bernoulliMeasure, bernoulliCenteredCgf_apply, Real.exp_add, Real.exp_log hden]
  simp only [bernoulliCenteredCoord_apply, bernoulliIndicator_true, bernoulliIndicator_false,
    zero_sub, smul_eq_mul]
  rw [show Real.exp (l * (1 - (p : ℝ))) = Real.exp (-(p : ℝ) * l) * Real.exp l by
    rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (l * -(p : ℝ)) = Real.exp (-(p : ℝ) * l) by congr 1; ring]
  ring

/-- Single-coordinate CGF identity $k_p(\lambda) = \log(1 - p + p e^\lambda) - p\lambda$
(`eq:binary-cgf`). -/
theorem cgf_bernoulliCenteredCoord (p : unitInterval) (l : ℝ) :
    cgf (bernoulliCenteredCoord p) (bernoulliMeasure true false p) l =
      bernoulliCenteredCgf p l := by
  rw [cgf, mgf_bernoulliCenteredCoord, Real.log_exp]

/-- Centered Bernoulli sum $f(x) = \sum_{i=1}^n (X_i - p)$ on `Fin n → Bool` (line 572). -/
def bernoulliCenteredSum (n : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ :=
  additiveSum (fun _ : Fin n ↦ bernoulliCenteredCoord p) x

/-- Definitional unfolding of `bernoulliCenteredSum`. -/
theorem bernoulliCenteredSum_def (n : ℕ) (p : ℝ) :
    bernoulliCenteredSum n p = additiveSum (fun _ : Fin n ↦ bernoulliCenteredCoord p) := by rfl

/-- Pointwise evaluation of `bernoulliCenteredSum`. -/
@[simp, grind =]
theorem bernoulliCenteredSum_apply (n : ℕ) (p : ℝ) (x : Fin n → Bool) :
    bernoulliCenteredSum n p x = ∑ i : Fin n, (bernoulliIndicator (x i) - p) := by
  rw [bernoulliCenteredSum_def, additiveSum_apply]; simp

/-- Sample mean $\overline{X}_n = n^{-1} \sum_{i=1}^n X_i$ on `Fin n → Bool` (line 572). -/
noncomputable def bernoulliSampleMean (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (∑ i : Fin n, bernoulliIndicator (x i)) / (n : ℝ)

/-- Definitional unfolding of `bernoulliSampleMean`. -/
theorem bernoulliSampleMean_def (n : ℕ) (x : Fin n → Bool) :
    bernoulliSampleMean n x = (∑ i : Fin n, bernoulliIndicator (x i)) / (n : ℝ) := by rfl

/-- Range bound `bernoulliSampleMean n x ∈ [0, 1]` for `0 < n`. -/
theorem bernoulliSampleMean_mem_Icc {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    bernoulliSampleMean n x ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [bernoulliSampleMean_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (bernoulliIndicator_mem_Icc (x i)).1) hn'.le,
    (div_le_one hn').mpr ?_⟩
  exact (Finset.sum_le_sum fun i _ ↦ (bernoulliIndicator_mem_Icc (x i)).2).trans_eq (by simp)

/-- Scaling relation `bernoulliCenteredSum n p x = n * (bernoulliSampleMean n x - p)` for `0 < n`.
-/
theorem bernoulliCenteredSum_eq_mul_sampleMean_sub {n : ℕ} (hn : 0 < n) (p : ℝ)
    (x : Fin n → Bool) :
    bernoulliCenteredSum n p x = (n : ℝ) * (bernoulliSampleMean n x - p) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [bernoulliCenteredSum_apply, bernoulliSampleMean_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Deviation equivalence `u ≤ bernoulliSampleMean n x - p ↔ n * u ≤ bernoulliCenteredSum n p x`. -/
theorem sampleMean_sub_ge_iff_centeredSum_ge {n : ℕ} (hn : 0 < n) (p u : ℝ) (x : Fin n → Bool) :
    u ≤ bernoulliSampleMean n x - p ↔ (n : ℝ) * u ≤ bernoulliCenteredSum n p x := by
  rw [bernoulliCenteredSum_eq_mul_sampleMean_sub hn p x,
    mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn)]

/-- Zero-mean property of `bernoulliCenteredSum n p` under `Ber(p)^⊗n`. -/
theorem integral_bernoulliCenteredSum (n : ℕ) (p : unitInterval) :
    ∫ x, bernoulliCenteredSum n p x ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) =
      0 := by
  rw [bernoulliCenteredSum_def,
    integral_additiveSum_pi _ (fun _ ↦ measurable_bernoulliCenteredCoord p)
      (fun _ ↦ bernoulliCenteredCoord_mem_Icc p)]
  exact Finset.sum_eq_zero fun _ _ ↦ integral_bernoulliCenteredCoord p

/-- **Product Bernoulli CGF identity (`eq:binary-cgf`, line 574)**: $K(\lambda) = n k_p(\lambda)$.
-/
theorem cgf_bernoulliCenteredSum (n : ℕ) (p : unitInterval) (l : ℝ) :
    cgf (bernoulliCenteredSum n p) (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) l =
      (n : ℝ) * bernoulliCenteredCgf p l := by
  rw [bernoulliCenteredSum_def,
    cgf_additiveSum_pi _ (fun _ ↦ measurable_bernoulliCenteredCoord p)
      (fun _ ↦ bernoulliCenteredCoord_mem_Icc p) l]
  simp [cgf_bernoulliCenteredCoord]

/-! ### 2. Scalar binary Rényi divergence $d_\alpha(q \Vert p)$ -/

/-- **Scalar binary Rényi divergence** $d_\alpha(q \Vert p)$ between Bernoulli laws on `[0, 1]²`
(and `0` outside `[0, 1]²`). -/
noncomputable def binaryRenyiDiv (α q p : ℝ) : ℝ :=
  if h : q ∈ Icc (0 : ℝ) 1 ∧ p ∈ Icc (0 : ℝ) 1 then
    (renyiDiv (ENNReal.ofReal α) (bernoulliMeasure true false ⟨q, h.1⟩)
      (bernoulliMeasure true false ⟨p, h.2⟩)).toReal
  else 0

/-- Definitional unfolding of `binaryRenyiDiv`. -/
theorem binaryRenyiDiv_def (α q p : ℝ) :
    binaryRenyiDiv α q p =
      if h : q ∈ Icc (0 : ℝ) 1 ∧ p ∈ Icc (0 : ℝ) 1 then
        (renyiDiv (ENNReal.ofReal α) (bernoulliMeasure true false ⟨q, h.1⟩)
          (bernoulliMeasure true false ⟨p, h.2⟩)).toReal
      else 0 := by rfl

/-- Exact bridge to `InformationTheory.renyiDiv` on `unitInterval`. -/
theorem binaryRenyiDiv_eq_toReal_renyiDiv (α : ℝ) (q p : unitInterval) :
    binaryRenyiDiv α (q : ℝ) (p : ℝ) =
      (renyiDiv (ENNReal.ofReal α)
        (bernoulliMeasure true false q) (bernoulliMeasure true false p)).toReal := by
  rw [binaryRenyiDiv_def]; simp [q.2, p.2]

/-- Evaluation of `binaryRenyiDiv` when `q, p ∈ [0, 1]`. -/
theorem binaryRenyiDiv_of_mem_Icc (α : ℝ) {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    binaryRenyiDiv α q p =
      (renyiDiv (ENNReal.ofReal α) (bernoulliMeasure true false ⟨q, hq⟩)
        (bernoulliMeasure true false ⟨p, hp⟩)).toReal :=
  binaryRenyiDiv_eq_toReal_renyiDiv α ⟨q, hq⟩ ⟨p, hp⟩

/-- Vanishing on the diagonal: `binaryRenyiDiv α p p = 0`. -/
@[simp, grind =]
theorem binaryRenyiDiv_self (α p : ℝ) : binaryRenyiDiv α p p = 0 := by
  rw [binaryRenyiDiv_def]; split_ifs <;> simp

/-- Global nonnegativity `0 ≤ binaryRenyiDiv α q p`. -/
theorem binaryRenyiDiv_nonneg (α q p : ℝ) : 0 ≤ binaryRenyiDiv α q p := by
  rw [binaryRenyiDiv_def]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- At `α = 1`, `binaryRenyiDiv 1 q p = (binaryKL q p).toReal` on `unitInterval`. -/
theorem binaryRenyiDiv_one_eq_toReal_binaryKL (q p : unitInterval) :
    binaryRenyiDiv 1 (q : ℝ) (p : ℝ) = (binaryKL q p).toReal := by
  rw [binaryRenyiDiv_eq_toReal_renyiDiv, ENNReal.ofReal_one, renyiDiv_one, binaryKL_def]

/-- At `α = 1`, `binaryRenyiDiv 1 q p = (binaryKL ⟨q, hq⟩ ⟨p, hp⟩).toReal` on `[0, 1]²`. -/
theorem binaryRenyiDiv_one_of_mem_Icc {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    binaryRenyiDiv 1 q p = (binaryKL ⟨q, hq⟩ ⟨p, hp⟩).toReal :=
  binaryRenyiDiv_one_eq_toReal_binaryKL ⟨q, hq⟩ ⟨p, hp⟩

/-- Closed-form KL formula at `α = 1` for `q ∈ [0, 1]` and `p ∈ (0, 1)` (including `q = 0, 1`). -/
theorem binaryRenyiDiv_one_eq_log {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryRenyiDiv 1 q p = q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  let qI : unitInterval := ⟨q, hq⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  have hkl := binaryKL_of_pos_of_lt_one qI (q := pI) hp.1 hp.2
  have hnn : 0 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
    by_contra! hlt
    have h0 : binaryKL qI pI = 0 := hkl ▸ ENNReal.ofReal_eq_zero.mpr hlt.le
    have heq : q = p := congrArg Subtype.val (binaryKL_eq_zero_iff.mp h0)
    subst heq; simp at hlt
  rw [binaryRenyiDiv_one_of_mem_Icc hq pI.2, hkl]
  exact ENNReal.toReal_ofReal hnn

/-- Closed-form Hellinger integral of Bernoulli measures on `Bool` for `0 < α` and `0 < p < 1`. -/
theorem hellingerIntegral_bernoulliMeasure {α : ℝ} (hα : 0 < α) (q : unitInterval)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    hellingerIntegral α (bernoulliMeasure true false q) (bernoulliMeasure true false p) =
      ENNReal.ofReal ((q : ℝ) ^ α * (p : ℝ) ^ (1 - α) +
        (1 - (q : ℝ)) ^ α * (1 - (p : ℝ)) ^ (1 - α)) := by
  have hac := absolutelyContinuous_bernoulliMeasure_of_mem_Ioo (bernoulliMeasure true false q) hp
  have ht_pos : 0 < bernoulliMeasure true false p {true} := by
    rw [bernoulliMeasure_true_singleton]; exact ENNReal.ofReal_pos.mpr hp.1
  have hf_pos : 0 < bernoulliMeasure true false p {false} := by
    rw [bernoulliMeasure_false_singleton]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)
  have hfilt : Finset.univ.filter (fun b : Bool ↦ 0 < bernoulliMeasure true false p {b}) =
      Finset.univ := by
    ext b; cases b <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · exact iff_of_true hf_pos trivial
    · exact iff_of_true ht_pos trivial
  have hpow0 {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal x ^ α = ENNReal.ofReal (x ^ α) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hα, Real.zero_rpow hα.ne',
        ENNReal.ofReal_zero]
    · exact ENNReal.ofReal_rpow_of_pos hx_pos
  rw [hellingerIntegral_fintype_of_ac hα hac, hfilt, Fintype.sum_bool,
    bernoulliMeasure_true_singleton, bernoulliMeasure_true_singleton,
    bernoulliMeasure_false_singleton, bernoulliMeasure_false_singleton,
    hpow0 q.2.1, hpow0 (sub_nonneg.mpr q.2.2),
    ENNReal.ofReal_rpow_of_pos hp.1, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hp.2),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg q.2.1 α),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr q.2.2) α),
    ← ENNReal.ofReal_add
      (mul_nonneg (Real.rpow_nonneg q.2.1 α) (Real.rpow_nonneg hp.1.le (1 - α)))
      (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr q.2.2) α)
        (Real.rpow_nonneg (sub_pos.mpr hp.2).le (1 - α)))]

private lemma binaryHellingerSum_pos (α : ℝ) {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · have h2 : 0 < (1 - (0 : ℝ)) ^ α * (1 - p) ^ (1 - α) := by
      simp [Real.rpow_pos_of_pos (sub_pos.mpr hp.2)]
    linarith [mul_nonneg (Real.rpow_nonneg le_rfl α) (Real.rpow_nonneg hp.1.le (1 - α))]
  · linarith [mul_pos (Real.rpow_pos_of_pos hq0 α) (Real.rpow_pos_of_pos hp.1 (1 - α)),
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hq.2) α)
        (Real.rpow_nonneg (sub_pos.mpr hp.2).le (1 - α))]

/-- Closed-form `ℝ≥0∞` evaluation of `renyiDiv` between Bernoulli laws for `0 < α`, `α ≠ 1`. -/
theorem renyiDiv_bernoulliMeasure_eq_ofReal {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) (q : unitInterval)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    renyiDiv (ENNReal.ofReal α) (bernoulliMeasure true false q) (bernoulliMeasure true false p) =
      ENNReal.ofReal (Real.log ((q : ℝ) ^ α * (p : ℝ) ^ (1 - α) +
        (1 - (q : ℝ)) ^ α * (1 - (p : ℝ)) ^ (1 - α)) / (α - 1)) := by
  rw [renyiDiv_ofReal hα hα₁, hellingerIntegral_bernoulliMeasure hα q hp,
    ENNReal.log_ofReal_of_pos (binaryHellingerSum_pos α q.2 hp), ← EReal.coe_mul,
    EReal.real_coe_toENNReal, div_eq_inv_mul]

/-- Finiteness of `renyiDiv (ENNReal.ofReal α) (Ber q) (Ber p)` for all `0 < α` and `0 < p < 1`. -/
theorem renyiDiv_bernoulliMeasure_ne_top {α : ℝ} (hα : 0 < α) (q : unitInterval)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    renyiDiv (ENNReal.ofReal α) (bernoulliMeasure true false q) (bernoulliMeasure true false p) ≠
      ∞ := by
  by_cases hα₁ : α = 1
  · subst hα₁
    rw [ENNReal.ofReal_one, renyiDiv_one, ← binaryKL_def]
    exact binaryKL_ne_top_of_pos_of_lt_one q hp.1 hp.2
  · rw [renyiDiv_bernoulliMeasure_eq_ofReal hα hα₁ q hp]
    exact ENNReal.ofReal_ne_top

/-- **Closed-form formula for `binaryRenyiDiv α q p`** for `0 < α`, `α ≠ 1`, `q ∈ [0, 1]`,
and `p ∈ (0, 1)`. -/
theorem binaryRenyiDiv_eq_log {α q p : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α q p =
      Real.log (q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α)) / (α - 1) := by
  let qI : unitInterval := ⟨q, hq⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  set H : ℝ := q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α)
  have hH_pos : 0 < H := binaryHellingerSum_pos α hq hp
  have hH_eq := hellingerIntegral_bernoulliMeasure hα qI (p := pI) hp
  have hnn : 0 ≤ Real.log H / (α - 1) := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hH1 : H ≤ 1 := ENNReal.ofReal_le_one.mp
        (hH_eq ▸ hellingerIntegral_le_one (μ := bernoulliMeasure true false qI)
          (ν := bernoulliMeasure true false pI) hlt.le)
      exact div_nonneg_of_nonpos (Real.log_nonpos hH_pos.le hH1) (sub_nonpos.mpr hlt.le)
    · have h1H : 1 ≤ H := by
        have hge := one_le_hellingerIntegral (μ := bernoulliMeasure true false qI)
          (ν := bernoulliMeasure true false pI) hgt
        rw [hH_eq, ← ENNReal.ofReal_one] at hge
        exact (ENNReal.ofReal_le_ofReal_iff hH_pos.le).mp hge
      exact div_nonneg (Real.log_nonneg h1H) (sub_nonneg.mpr hgt.le)
  rw [binaryRenyiDiv_of_mem_Icc α hq pI.2,
    renyiDiv_bernoulliMeasure_eq_ofReal hα hα₁ qI (p := pI) hp]
  exact ENNReal.toReal_ofReal hnn

/-- Left-boundary evaluation `binaryRenyiDiv α 0 p = -log (1 - p)` for `0 < α` and `p ∈ (0, 1)`. -/
theorem binaryRenyiDiv_zero_left {α p : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α 0 p = -Real.log (1 - p) := by
  by_cases hα₁ : α = 1
  · subst hα₁
    rw [binaryRenyiDiv_one_eq_log ⟨le_rfl, zero_le_one⟩ hp]; simp [Real.log_inv, div_eq_mul_inv]
  · rw [binaryRenyiDiv_eq_log hα hα₁ ⟨le_rfl, zero_le_one⟩ hp, Real.zero_rpow hα.ne', zero_mul,
      zero_add, sub_zero, Real.one_rpow, one_mul, Real.log_rpow (sub_pos.mpr hp.2)]
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    field_simp [hne]; ring

/-- Left-boundary evaluation `binaryRenyiDiv α 1 p = -log p` for `0 < α` and `p ∈ (0, 1)`. -/
theorem binaryRenyiDiv_one_left {α p : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α 1 p = -Real.log p := by
  by_cases hα₁ : α = 1
  · subst hα₁
    rw [binaryRenyiDiv_one_eq_log ⟨zero_le_one, le_rfl⟩ hp]; simp [Real.log_inv, div_eq_mul_inv]
  · rw [binaryRenyiDiv_eq_log hα hα₁ ⟨zero_le_one, le_rfl⟩ hp, Real.one_rpow, one_mul, sub_self,
      Real.zero_rpow hα.ne', zero_mul, add_zero, Real.log_rpow hp.1]
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    field_simp [hne]; ring

/-- Strict positivity `0 < binaryRenyiDiv α q p` for `0 < α`, `q ∈ [0, 1]`, `p ∈ (0, 1)`, `q ≠ p`.
-/
theorem binaryRenyiDiv_pos_of_ne {α q p : ℝ} (hα : 0 < α) (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hne : q ≠ p) : 0 < binaryRenyiDiv α q p := by
  let qI : unitInterval := ⟨q, hq⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  have hne_meas : bernoulliMeasure true false qI ≠ bernoulliMeasure true false pI := fun hm ↦
    hne (by simpa [bernoulliMeasure_real_true_singleton] using
      congrArg (fun η : Measure Bool ↦ η.real {true}) hm)
  rw [binaryRenyiDiv_of_mem_Icc α hq pI.2]
  exact ENNReal.toReal_pos (renyiDiv_ofReal_pos_of_ne hne_meas hα).ne'
    (renyiDiv_bernoulliMeasure_ne_top hα qI (p := pI) hp)

/-- Order monotonicity of `binaryRenyiDiv` for `0 < α ≤ β`, `q ∈ [0, 1]`, and `p ∈ (0, 1)`. -/
theorem binaryRenyiDiv_mono {α β q p : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) : binaryRenyiDiv α q p ≤ binaryRenyiDiv β q p := by
  let qI : unitInterval := ⟨q, hq⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  rw [binaryRenyiDiv_of_mem_Icc α hq pI.2, binaryRenyiDiv_of_mem_Icc β hq pI.2]
  exact ENNReal.toReal_mono (renyiDiv_bernoulliMeasure_ne_top (hα.trans_le hαβ) qI (p := pI) hp)
    (renyiDiv_mono (ENNReal.ofReal_le_ofReal hαβ))

/-- Reflection symmetry `binaryRenyiDiv α (1 - q) (1 - p) = binaryRenyiDiv α q p`. -/
theorem binaryRenyiDiv_one_sub {α q p : ℝ} (hα : 0 < α) (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) : binaryRenyiDiv α (1 - q) (1 - p) = binaryRenyiDiv α q p := by
  have h1q : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩
  have h1p : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  by_cases hα₁ : α = 1
  · subst hα₁
    rw [binaryRenyiDiv_one_of_mem_Icc h1q ⟨h1p.1.le, h1p.2.le⟩,
      binaryRenyiDiv_one_of_mem_Icc hq ⟨hp.1.le, hp.2.le⟩]
    exact congrArg ENNReal.toReal (binaryKL_symm ⟨q, hq⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩)
  · rw [binaryRenyiDiv_eq_log hα hα₁ h1q h1p, binaryRenyiDiv_eq_log hα hα₁ hq hp,
      sub_sub_cancel, sub_sub_cancel, add_comm]

/-- Symmetric KL evaluation `binaryRenyiDiv 1 (1 - p) p = (1 - 2 * p) * log ((1 - p) / p)`. -/
theorem binaryRenyiDiv_one_one_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryRenyiDiv 1 (1 - p) p = (1 - 2 * p) * Real.log ((1 - p) / p) := by
  rw [binaryRenyiDiv_one_eq_log ⟨(sub_pos.mpr hp.2).le, by linarith [hp.1]⟩ hp,
    sub_sub_cancel, show p / (1 - p) = ((1 - p) / p)⁻¹ by field_simp, Real.log_inv]
  ring

/-- **Binary Legendre / Donsker–Varadhan inequality** on `q ∈ [0, 1]`, `p ∈ (0, 1)`. -/
theorem mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) (l : ℝ) :
    l * (q - p) - bernoulliCenteredCgf p l ≤ binaryRenyiDiv 1 q p := by
  let qI : unitInterval := ⟨q, hq⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  let ρ : Measure Bool := bernoulliMeasure true false qI
  let μ : Measure Bool := bernoulliMeasure true false pI
  let h : Bool → ℝ := fun b ↦ l * bernoulliCenteredCoord p b
  have hdonsker := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ρ) (ν := μ)
    ((integrable_of_mem_Icc (measurable_bernoulliCenteredCoord p)
      (bernoulliCenteredCoord_mem_Icc p)).const_mul l)
    (ProbabilityTheory.integrable_exp_mul_of_mem_Icc
      (measurable_bernoulliCenteredCoord p).aemeasurable
      (ae_of_all _ (bernoulliCenteredCoord_mem_Icc p)))
  have hfin : klDiv ρ μ ≠ ∞ := by
    rw [← binaryKL_def]; exact binaryKL_ne_top_of_pos_of_lt_one qI (q := pI) hp.1 hp.2
  have hreal : ∫ b, h b ∂ρ - Real.log (∫ b, Real.exp (h b) ∂μ) ≤ (klDiv ρ μ).toReal := by
    by_cases hnn : 0 ≤ ∫ b, h b ∂ρ - Real.log (∫ b, Real.exp (h b) ∂μ)
    · have hm := ENNReal.toReal_mono hfin hdonsker
      rwa [ENNReal.toReal_ofReal hnn] at hm
    · exact (not_le.mp hnn).le.trans ENNReal.toReal_nonneg
  have hint : ∫ b, h b ∂ρ = l * (q - p) := by
    dsimp [h]; rw [integral_const_mul, integral_bernoulliCenteredCoord_of_measure]
  have hlog : Real.log (∫ b, Real.exp (h b) ∂μ) = bernoulliCenteredCgf p l :=
    cgf_bernoulliCenteredCoord pI l
  have hkl : (klDiv ρ μ).toReal = binaryRenyiDiv 1 q p := by
    rw [← binaryKL_def, ← binaryRenyiDiv_one_eq_toReal_binaryKL qI pI]
  rwa [hint, hlog, hkl] at hreal

/-- `unitInterval` form of `mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one`. -/
theorem mul_sub_bernoulliCenteredCgf_le_toReal_binaryKL (q : unitInterval) {p : unitInterval}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (l : ℝ) :
    l * ((q : ℝ) - p) - bernoulliCenteredCgf p l ≤ (binaryKL q p).toReal := by
  rw [← binaryRenyiDiv_one_eq_toReal_binaryKL]
  exact mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one q.2 hp l

/-! ### 3. Coordinate constant $\kappa_\alpha(p)$ and Ordentlich–Weinberger identity -/

/-- **Binary Rényi coordinate transportation constant** $\kappa_\alpha(p)$ (`eq:binary-kappa`,
line 598), guarded by `0` outside `(0, 1)`. -/
noncomputable def bernoulliKappa (α p : ℝ) : ℝ :=
  if p ∈ Ioo (0 : ℝ) 1 then
    sSup ((fun q : ℝ ↦ (q - p) ^ 2 / (2 * binaryRenyiDiv α q p)) '' {q ∈ Icc (0 : ℝ) 1 | q ≠ p})
  else 0

/-- Definitional unfolding of `bernoulliKappa`. -/
theorem bernoulliKappa_def (α p : ℝ) :
    bernoulliKappa α p =
      if p ∈ Ioo (0 : ℝ) 1 then
        sSup ((fun q : ℝ ↦ (q - p) ^ 2 / (2 * binaryRenyiDiv α q p)) ''
          {q ∈ Icc (0 : ℝ) 1 | q ≠ p})
      else 0 := by rfl

/-- Unfolding of `bernoulliKappa α p` on `p ∈ (0, 1)` (`eq:binary-kappa`). -/
theorem bernoulliKappa_of_mem_Ioo (α : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    bernoulliKappa α p =
      sSup ((fun q : ℝ ↦ (q - p) ^ 2 / (2 * binaryRenyiDiv α q p)) ''
        {q ∈ Icc (0 : ℝ) 1 | q ≠ p}) := by
  rw [bernoulliKappa_def, ite_eq_left hp]

/-- Global nonnegativity `0 ≤ bernoulliKappa α p`. -/
theorem bernoulliKappa_nonneg (α p : ℝ) : 0 ≤ bernoulliKappa α p := by
  rw [bernoulliKappa_def]; split_ifs with hp
  · refine Real.sSup_nonneg fun _ ⟨q, _, hr⟩ ↦ hr ▸
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (binaryRenyiDiv_nonneg α q p))
  · exact le_rfl

/-- **Exact bridge from `bernoulliKappa` to `coordTransportConst`** for `0 < α`, `p : unitInterval`.
-/
theorem bernoulliKappa_eq_coordTransportConst {α : ℝ} (hα : 0 < α) (p : unitInterval) :
    bernoulliKappa α (p : ℝ) =
      coordTransportConst α (bernoulliMeasure true false p) (bernoulliCenteredCoord p) := by
  by_cases hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1
  · rw [bernoulliKappa_of_mem_Ioo α hp, coordTransportConst_def]
    set S₁ : Set ℝ := (fun q : ℝ ↦ (q - (p : ℝ)) ^ 2 / (2 * binaryRenyiDiv α q p)) ''
      {q ∈ Icc (0 : ℝ) 1 | q ≠ p}
    set S₂ : Set ℝ := (fun ρ : Measure Bool ↦
      (∫ b, bernoulliCenteredCoord p b ∂ρ -
          ∫ b, bernoulliCenteredCoord p b ∂bernoulliMeasure true false p) ^ 2 /
        (2 * (renyiDiv (ENNReal.ofReal α) ρ (bernoulliMeasure true false p)).toReal)) ''
      {ρ : Measure Bool | IsProbabilityMeasure ρ ∧ ρ ≪ bernoulliMeasure true false p ∧
        ρ ≠ bernoulliMeasure true false p ∧
        renyiDiv (ENNReal.ofReal α) ρ (bernoulliMeasure true false p) ≠ ∞}
    have hS_eq : S₁ = S₂ := by
      ext y; simp only [S₁, S₂, mem_image, mem_ofPred]
      constructor
      · rintro ⟨q, ⟨hq, hne⟩, rfl⟩
        let qI : unitInterval := ⟨q, hq⟩
        let ρ : Measure Bool := bernoulliMeasure true false qI
        have hne_ρ : ρ ≠ bernoulliMeasure true false p := fun hm ↦ hne (by
          simpa [ρ, bernoulliMeasure_real_true_singleton] using
            congrArg (fun η : Measure Bool ↦ η.real {true}) hm)
        refine ⟨ρ, ⟨inferInstance, absolutelyContinuous_bernoulliMeasure_of_mem_Ioo ρ hp, hne_ρ,
          renyiDiv_bernoulliMeasure_ne_top hα qI hp⟩, ?_⟩
        rw [integral_bernoulliCenteredCoord_of_measure, integral_bernoulliCenteredCoord, sub_zero,
          binaryRenyiDiv_eq_toReal_renyiDiv α qI p]
      · rintro ⟨ρ, ⟨hρ, _, hne_ρ, _⟩, rfl⟩
        have _ : IsProbabilityMeasure ρ := hρ
        let qI : unitInterval := ⟨ρ.real {true}, by simp⟩
        have hρ_eq : ρ = bernoulliMeasure true false qI :=
          eq_bernoulliMeasure_of_isProbabilityMeasure ρ
        refine ⟨qI, ⟨qI.2, fun hqp ↦ hne_ρ (by rw [hρ_eq]; congr 1; exact Subtype.ext hqp)⟩, ?_⟩
        rw [hρ_eq, integral_bernoulliCenteredCoord_of_measure, integral_bernoulliCenteredCoord,
          sub_zero, binaryRenyiDiv_eq_toReal_renyiDiv α qI p]
    rw [hS_eq]
    have hbdd_ins := coordTransportConst_bddAbove (μ := bernoulliMeasure true false p) hα
      (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p)
    have hbdd : BddAbove S₂ := hbdd_ins.mono (subset_insert 0 S₂)
    have hne_S₂ : S₂.Nonempty := hS_eq ▸ ⟨_, ⟨0, ⟨⟨le_rfl, zero_le_one⟩, hp.1.ne⟩, rfl⟩⟩
    have h0_le : 0 ≤ sSup S₂ := by
      obtain ⟨y, hy⟩ := hne_S₂
      have hy0 : 0 ≤ y := by
        rw [← hS_eq] at hy; obtain ⟨q, _, rfl⟩ := hy
        exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (binaryRenyiDiv_nonneg α q p))
      exact hy0.trans (le_csSup hbdd hy)
    exact le_antisymm (csSup_le_csSup hbdd_ins hne_S₂ (subset_insert 0 S₂))
      (csSup_le (insert_nonempty 0 S₂) fun y hy ↦ by
        rcases hy with rfl | hyS
        · exact h0_le
        · exact le_csSup hbdd hyS)
  · rw [bernoulliKappa_def, ite_eq_right hp]
    refine (le_antisymm ?_ (coordTransportConst_nonneg α _ _)).symm
    refine coordTransportConst_le_of_forall le_rfl fun ρ hρ hρμ hne _ ↦ ?_
    have _ : IsProbabilityMeasure ρ := hρ
    exfalso; apply hne
    rw [eq_bernoulliMeasure_of_isProbabilityMeasure ρ]; congr 1; apply Subtype.ext
    have hp_or : (p : ℝ) = 0 ∨ (p : ℝ) = 1 := by
      by_contra! h01
      exact hp ⟨lt_of_le_of_ne p.2.1 h01.1.symm, lt_of_le_of_ne p.2.2 h01.2⟩
    rcases hp_or with hp0 | hp1
    · have hρt : ρ {true} = 0 := hρμ (by rw [bernoulliMeasure_true_singleton, hp0]; simp)
      simp [measureReal_def, hρt, hp0]
    · have hρf : ρ {false} = 0 := hρμ (by rw [bernoulliMeasure_false_singleton, hp1]; simp)
      have hcomp := measureReal_compl (μ := ρ) (measurableSet_singleton true)
      rw [show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp, probReal_univ,
        measureReal_def, hρf, ENNReal.toReal_zero] at hcomp
      linarith

/-- Shift-invariant bridge to `coordTransportConst` for uncentered `bernoulliIndicator`. -/
theorem bernoulliKappa_eq_coordTransportConst_indicator {α : ℝ} (hα : 0 < α) (p : unitInterval) :
    bernoulliKappa α (p : ℝ) =
      coordTransportConst α (bernoulliMeasure true false p) bernoulliIndicator := by
  rw [bernoulliKappa_eq_coordTransportConst hα p, bernoulliCenteredCoord_def]
  simpa [sub_eq_add_neg] using
    coordTransportConst_add_const_of_mem_Icc α (bernoulliMeasure true false p)
      measurable_bernoulliIndicator bernoulliIndicator_mem_Icc (-(p : ℝ))

/-- **Total Bernoulli product constant identity (`eq:binary-kappa`, line 600)**:
$C_\alpha = n \kappa_\alpha(p)$. -/
theorem totalTransportConst_bernoulli (n : ℕ) {α : ℝ} (hα : 0 < α) (p : unitInterval) :
    totalTransportConst α (fun _ : Fin n ↦ bernoulliMeasure true false p)
      (fun _ : Fin n ↦ bernoulliCenteredCoord p) = (n : ℝ) * bernoulliKappa α p := by
  rw [totalTransportConst_def]; simp [bernoulliKappa_eq_coordTransportConst hα p]

/-- Direct bound `(q - p)^2 / (2 * binaryRenyiDiv α q p) ≤ bernoulliKappa α p` for `q ≠ p`. -/
theorem ratio_le_bernoulliKappa {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hne : q ≠ p) :
    (q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ bernoulliKappa α p := by
  let qI : unitInterval := ⟨q, hq⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  have hpos := binaryRenyiDiv_pos_of_ne hα hq hp hne
  rw [show bernoulliKappa α p = bernoulliKappa α (pI : ℝ) from rfl,
    bernoulliKappa_eq_coordTransportConst hα pI, div_le_iff₀ (mul_pos two_pos hpos)]
  have hsq := sq_integral_sub_le_two_mul_coordTransportConst
    (absolutelyContinuous_bernoulliMeasure_of_mem_Ioo (bernoulliMeasure true false qI) (p := pI) hp)
    hα (renyiDiv_bernoulliMeasure_ne_top hα qI (p := pI) hp)
    (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p)
  rw [integral_bernoulliCenteredCoord_of_measure, integral_bernoulliCenteredCoord, sub_zero,
    ← binaryRenyiDiv_eq_toReal_renyiDiv α qI pI] at hsq
  linarith

/-- Boundedness above of the ratio set defining `bernoulliKappa α p` for `0 < α`, `p ∈ (0, 1)`. -/
theorem bernoulliKappa_bddAbove {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    BddAbove ((fun q : ℝ ↦ (q - p) ^ 2 / (2 * binaryRenyiDiv α q p)) ''
      {q ∈ Icc (0 : ℝ) 1 | q ≠ p}) :=
  ⟨bernoulliKappa α p, fun _ ⟨_, ⟨hq, hne⟩, hr⟩ ↦ hr ▸ ratio_le_bernoulliKappa hα hp hq hne⟩

/-- Upper-bound criterion for `bernoulliKappa α p`. -/
theorem bernoulliKappa_le_of_forall {α p K : ℝ} (hK : 0 ≤ K)
    (h : ∀ q ∈ Icc (0 : ℝ) 1, q ≠ p → (q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ K) :
    bernoulliKappa α p ≤ K := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [bernoulliKappa_of_mem_Ioo α hp]
    refine csSup_le ⟨_, ⟨0, ⟨⟨le_rfl, zero_le_one⟩, hp.1.ne⟩, rfl⟩⟩ ?_
    rintro _ ⟨q, ⟨hq, hne⟩, rfl⟩; exact h q hq hne
  · rw [bernoulliKappa_def, ite_eq_right hp]; exact hK

/-- Order antitonicity: for `0 < α ≤ β`, `bernoulliKappa β p ≤ bernoulliKappa α p`. -/
theorem bernoulliKappa_anti_of_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (p : ℝ) :
    bernoulliKappa β p ≤ bernoulliKappa α p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
    rw [show bernoulliKappa β p = bernoulliKappa β (pI : ℝ) from rfl,
      show bernoulliKappa α p = bernoulliKappa α (pI : ℝ) from rfl,
      bernoulliKappa_eq_coordTransportConst (hα.trans_le hαβ) pI,
      bernoulliKappa_eq_coordTransportConst hα pI]
    exact coordTransportConst_anti_of_le hα hαβ (measurable_bernoulliCenteredCoord p)
      (bernoulliCenteredCoord_mem_Icc p)
  · simp [bernoulliKappa_def, hp]

/-- Symmetry `bernoulliKappa α (1 - p) = bernoulliKappa α p` for `0 < α`. -/
theorem bernoulliKappa_one_sub {α : ℝ} (hα : 0 < α) (p : ℝ) :
    bernoulliKappa α (1 - p) = bernoulliKappa α p := by
  have hle (r : ℝ) : bernoulliKappa α (1 - r) ≤ bernoulliKappa α r := by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · have h1r : 1 - r ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩
      refine bernoulliKappa_le_of_forall (bernoulliKappa_nonneg α r) fun q hq hne ↦ ?_
      have h1q : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩
      have hrat := ratio_le_bernoulliKappa hα hr h1q (fun heq ↦ hne (by linarith))
      have hsymm := binaryRenyiDiv_one_sub (α := α) hα hq h1r
      rw [sub_sub_cancel] at hsymm
      rwa [hsymm, show (1 - q - r) ^ 2 = (q - (1 - r)) ^ 2 by ring] at hrat
    · have h1r : 1 - r ∉ Ioo (0 : ℝ) 1 := fun h ↦ hr ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [bernoulliKappa_def, hr, h1r]
  exact le_antisymm (hle p) (by simpa using hle (1 - p))

/-- **Ordentlich–Weinberger KL identity (`bernoulliKappa_one_eq`, line 585)**: for `p ∈ (0, 1)`,
$\kappa_1(p) = \psi(p) / 2$. -/
theorem bernoulliKappa_one_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    bernoulliKappa 1 p = logMeanWeight p / 2 := by
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  have hle : bernoulliKappa 1 p ≤ logMeanWeight p / 2 := by
    rw [show bernoulliKappa 1 p = bernoulliKappa 1 (pI : ℝ) from rfl,
      bernoulliKappa_eq_coordTransportConst_indicator one_pos pI]
    simpa [integral_bernoulliIndicator] using coordTransportConst_one_le_unit
      (bernoulliMeasure true false pI) measurable_bernoulliIndicator bernoulliIndicator_mem_Icc
  have hge : logMeanWeight p / 2 ≤ bernoulliKappa 1 p := by
    have hks : kearnsSaulConst p ≤ bernoulliKappa 1 p / 2 := by
      refine kearnsSaulConst_le_of_forall_mgf_le (p := pI) fun t ↦ ?_
      rw [mgf_sub_bernoulliMeasure]
      refine Real.exp_le_exp.mpr ?_
      have hcgf := cgf_additiveSum_le_kl (fun _ : Fin 1 ↦ bernoulliMeasure true false pI)
        (fun _ ↦ measurable_bernoulliCenteredCoord p) (fun _ ↦ bernoulliCenteredCoord_mem_Icc p)
        (integral_bernoulliCenteredSum 1 pI) t
      rw [← bernoulliCenteredSum_def 1 p, cgf_bernoulliCenteredSum 1 pI t,
        totalTransportConst_bernoulli 1 one_pos pI] at hcgf
      norm_num at hcgf; linarith
    rw [logMeanWeight_eq_four_mul_kearnsSaulConst ⟨hp.1.le, hp.2.le⟩]; linarith
  exact le_antisymm hle hge

/-- Kearns–Saul form `bernoulliKappa 1 p = 2 * kearnsSaulConst p` on `(0, 1)`. -/
theorem bernoulliKappa_one_eq_two_mul_kearnsSaulConst {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    bernoulliKappa 1 p = 2 * kearnsSaulConst p := by
  rw [bernoulliKappa_one_eq hp, logMeanWeight_eq_four_mul_kearnsSaulConst ⟨hp.1.le, hp.2.le⟩]; ring

/-- Strict positivity `0 < bernoulliKappa 1 p` for `p ∈ (0, 1)`. -/
theorem bernoulliKappa_one_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < bernoulliKappa 1 p := by
  rw [bernoulliKappa_one_eq hp]; exact div_pos (logMeanWeight_pos hp) two_pos

/-- Uniform Pinsker bound `bernoulliKappa 1 p ≤ 1 / 4` for all `p : ℝ` (line 585). -/
theorem bernoulliKappa_one_le_quarter (p : ℝ) : bernoulliKappa 1 p ≤ 1 / 4 := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [bernoulliKappa_one_eq hp]; linarith [logMeanWeight_le_half p]
  · rw [bernoulliKappa_def, ite_eq_right hp]; norm_num

/-! ### 4. Tilted Bernoulli parameter $q_\lambda$ and coordinate correction $E_\alpha(\lambda)/n$ -/

/-- **Tilted Bernoulli parameter** $q_\lambda = p e^\lambda / (1 - p + p e^\lambda)$
(`eq:binary-tilt`, line 605). -/
noncomputable def bernoulliTiltedParam (p l : ℝ) : ℝ :=
  p * Real.exp l / (1 - p + p * Real.exp l)

/-- Definitional unfolding of `bernoulliTiltedParam`. -/
theorem bernoulliTiltedParam_def (p l : ℝ) :
    bernoulliTiltedParam p l = p * Real.exp l / (1 - p + p * Real.exp l) := by rfl

/-- At `l = 0`, `bernoulliTiltedParam p 0 = p`. -/
@[simp, grind =]
theorem bernoulliTiltedParam_zero (p : ℝ) : bernoulliTiltedParam p 0 = p := by
  simp [bernoulliTiltedParam_def]

/-- Complement formula `1 - bernoulliTiltedParam p l = (1 - p) / (1 - p + p * exp l)` on `[0, 1]`.
-/
theorem one_sub_bernoulliTiltedParam {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    1 - bernoulliTiltedParam p l = (1 - p) / (1 - p + p * Real.exp l) := by
  rw [bernoulliTiltedParam_def, one_sub_div (bernoulliTiltDenom_pos hp l).ne']; ring

/-- For `p ∈ [0, 1]`, `bernoulliTiltedParam p l ∈ [0, 1]`. -/
theorem bernoulliTiltedParam_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    bernoulliTiltedParam p l ∈ Icc (0 : ℝ) 1 := by
  have hden := bernoulliTiltDenom_pos hp l
  refine ⟨div_nonneg (mul_nonneg hp.1 (Real.exp_nonneg l)) hden.le, ?_⟩
  rw [← sub_nonneg, one_sub_bernoulliTiltedParam hp l]
  exact div_nonneg (sub_nonneg.mpr hp.2) hden.le

/-- For `p ∈ (0, 1)`, `bernoulliTiltedParam p l ∈ (0, 1)`. -/
theorem bernoulliTiltedParam_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (l : ℝ) :
    bernoulliTiltedParam p l ∈ Ioo (0 : ℝ) 1 := by
  have hden := bernoulliTiltDenom_pos ⟨hp.1.le, hp.2.le⟩ l
  refine ⟨div_pos (mul_pos hp.1 (Real.exp_pos l)) hden, ?_⟩
  rw [← sub_pos, one_sub_bernoulliTiltedParam ⟨hp.1.le, hp.2.le⟩ l]
  exact div_pos (sub_pos.mpr hp.2) hden

/-- At `l = 2 * bernoulliLogOdds p`, `bernoulliTiltedParam p (2 * bernoulliLogOdds p) = 1 - p`. -/
theorem bernoulliTiltedParam_two_mul_bernoulliLogOdds {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    bernoulliTiltedParam p (2 * bernoulliLogOdds p) = 1 - p := by
  have hexp : Real.exp (2 * bernoulliLogOdds p) = ((1 - p) / p) ^ 2 := by
    rw [show (2 : ℝ) * bernoulliLogOdds p = ((2 : ℕ) : ℝ) * bernoulliLogOdds p by norm_num,
      Real.exp_nat_mul, exp_bernoulliLogOdds hp]
  rw [bernoulliTiltedParam_def, hexp]; field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']; ring

/-- Derivative of `bernoulliCenteredCgf p` at `l` is `bernoulliTiltedParam p l - p` (line 607). -/
theorem hasDerivAt_bernoulliCenteredCgf {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    HasDerivAt (bernoulliCenteredCgf p) (bernoulliTiltedParam p l - p) l := by
  have hlin : HasDerivAt (fun x ↦ -p * x) (-p) l := by simpa using (hasDerivAt_id l).const_mul (-p)
  have hden : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp l) l :=
    (((Real.hasDerivAt_exp l).const_mul p).const_add (1 - p)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hlog : HasDerivAt (fun x ↦ Real.log (1 - p + p * Real.exp x))
      (bernoulliTiltedParam p l) l := by
    simpa [bernoulliTiltedParam_def] using hden.log (bernoulliTiltDenom_pos hp l).ne'
  refine ((hlin.add hlog).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x ↦ bernoulliCenteredCgf_apply p x

/-- `deriv` form of `hasDerivAt_bernoulliCenteredCgf`. -/
theorem deriv_bernoulliCenteredCgf {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    deriv (bernoulliCenteredCgf p) l = bernoulliTiltedParam p l - p :=
  (hasDerivAt_bernoulliCenteredCgf hp l).deriv

/-- Derivative of `bernoulliTiltedParam p` at `l` is `q_l * (1 - q_l)`. -/
theorem hasDerivAt_bernoulliTiltedParam {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    HasDerivAt (bernoulliTiltedParam p)
      (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l)) l := by
  have hden_ne := (bernoulliTiltDenom_pos hp l).ne'
  have hnum : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp l) l :=
    (Real.hasDerivAt_exp l).const_mul p
  have hden : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp l) l :=
    (((Real.hasDerivAt_exp l).const_mul p).const_add (1 - p)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((hnum.div hden hden_ne).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ bernoulliTiltedParam_def p x)
  rw [one_sub_bernoulliTiltedParam hp l, bernoulliTiltedParam_def]
  field_simp [hden_ne]; ring

/-- Strict monotonicity of `l ↦ bernoulliTiltedParam p l` for `p ∈ (0, 1)`. -/
theorem strictMono_bernoulliTiltedParam {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictMono (bernoulliTiltedParam p) := by
  refine strictMono_of_deriv_pos fun l ↦ ?_
  rw [(hasDerivAt_bernoulliTiltedParam ⟨hp.1.le, hp.2.le⟩ l).deriv]
  have hq := bernoulliTiltedParam_mem_Ioo hp l
  exact mul_pos hq.1 (sub_pos.mpr hq.2)

/-- **Measure-theoretic exponential tilt of `bernoulliMeasure`** (`eq:binary-tilt`, lines 604–606).
-/
theorem tilted_bernoulliMeasure (p : unitInterval) (l : ℝ) :
    (bernoulliMeasure true false p).tilted (fun b ↦ l * bernoulliCenteredCoord p b) =
      bernoulliMeasure true false
        ⟨bernoulliTiltedParam p l, bernoulliTiltedParam_mem_Icc p.2 l⟩ := by
  set ν := (bernoulliMeasure true false p).tilted (fun b ↦ l * bernoulliCenteredCoord p b)
  have hl := mem_interior_integrableExpSet_of_mem_Icc (η := bernoulliMeasure true false p)
    (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p) l
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (interior_subset hl)
  have hν_eq := eq_bernoulliMeasure_of_isProbabilityMeasure ν
  have hmean₁ : ∫ b, bernoulliCenteredCoord p b ∂ν = bernoulliTiltedParam p l - p := by
    rw [integral_tilted_eq_deriv_cgf hl,
      show cgf (bernoulliCenteredCoord p) (bernoulliMeasure true false p) = bernoulliCenteredCgf p
        from funext (cgf_bernoulliCenteredCoord p),
      deriv_bernoulliCenteredCgf p.2 l]
  have hmean₂ : ∫ b, bernoulliCenteredCoord p b ∂ν = ν.real {true} - p := by
    conv_lhs => rw [hν_eq]
    exact integral_bernoulliCenteredCoord_of_measure p ⟨ν.real {true}, by simp⟩
  rw [hν_eq]; congr 1; apply Subtype.ext; dsimp; linarith

/-- **Per-coordinate Bernoulli Rényi correction** $E_\alpha(\lambda)/n$ (`eq:binary-correction`,
lines 609–612), guarded by its continuous value `0` at `α = 1`. -/
noncomputable def bernoulliCoordCorrection (α p l : ℝ) : ℝ :=
  if α = 1 then 0
  else l * (bernoulliTiltedParam p l - p) -
    (bernoulliCenteredCgf p l - bernoulliCenteredCgf p (α * l)) / (1 - α)

/-- Definitional unfolding of `bernoulliCoordCorrection`. -/
theorem bernoulliCoordCorrection_def (α p l : ℝ) :
    bernoulliCoordCorrection α p l =
      if α = 1 then 0
      else l * (bernoulliTiltedParam p l - p) -
        (bernoulliCenteredCgf p l - bernoulliCenteredCgf p (α * l)) / (1 - α) := by rfl

/-- At `α = 1`, `bernoulliCoordCorrection 1 p l = 0`. -/
@[simp, grind =]
theorem bernoulliCoordCorrection_one (p l : ℝ) : bernoulliCoordCorrection 1 p l = 0 := by
  simp [bernoulliCoordCorrection_def]

/-- At `l = 0`, `bernoulliCoordCorrection α p 0 = 0`. -/
@[simp, grind =]
theorem bernoulliCoordCorrection_zero_right (α p : ℝ) : bernoulliCoordCorrection α p 0 = 0 := by
  simp [bernoulliCoordCorrection_def]

/-- Closed-form formula (`eq:binary-correction`) for `α ≠ 1`. -/
theorem bernoulliCoordCorrection_of_ne_one {α : ℝ} (hα₁ : α ≠ 1) (p l : ℝ) :
    bernoulliCoordCorrection α p l =
      l * (bernoulliTiltedParam p l - p) -
        (bernoulliCenteredCgf p l - bernoulliCenteredCgf p (α * l)) / (1 - α) := by
  rw [bernoulliCoordCorrection_def, ite_eq_right hα₁]

/-- Single-coordinate bridge to `renyiCorrection` for all `0 < α` and `p : unitInterval`. -/
theorem renyiCorrection_bernoulliCoord {α : ℝ} (hα : 0 < α) (p : unitInterval) (l : ℝ) :
    renyiCorrection α (bernoulliMeasure true false p) (bernoulliCenteredCoord p) l =
      bernoulliCoordCorrection α p l := by
  by_cases hα₁ : α = 1
  · subst hα₁; simp
  · have hl := mem_interior_integrableExpSet_of_mem_Icc (η := bernoulliMeasure true false p)
      (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p) l
    have hαl := interior_subset (mem_interior_integrableExpSet_of_mem_Icc
      (η := bernoulliMeasure true false p) (measurable_bernoulliCenteredCoord p)
      (bernoulliCenteredCoord_mem_Icc p) (α * l))
    rw [renyiCorrection_eq_cgf hα hα₁ hl hαl,
      show cgf (bernoulliCenteredCoord p) (bernoulliMeasure true false p) = bernoulliCenteredCgf p
        from funext (cgf_bernoulliCenteredCoord p),
      deriv_bernoulliCenteredCgf p.2 l, bernoulliCoordCorrection_of_ne_one hα₁]

/-- **Exact product correction bridge (`eq:binary-correction`, line 609)**. -/
theorem renyiCorrection_bernoulli_pi (n : ℕ) {α : ℝ} (hα : 0 < α) (p : unitInterval) (l : ℝ) :
    renyiCorrection α (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p)
      (bernoulliCenteredSum n p) l = (n : ℝ) * bernoulliCoordCorrection α p l := by
  rw [bernoulliCenteredSum_def,
    renyiCorrection_additiveSum_pi _ hα (fun _ ↦ measurable_bernoulliCenteredCoord p)
      (fun _ ↦ bernoulliCenteredCoord_mem_Icc p) l]
  simp [renyiCorrection_bernoulliCoord hα p l]

/-- Nonnegativity of `bernoulliCoordCorrection α p l` for `0 < α ≤ 1` and `p ∈ [0, 1]`. -/
theorem bernoulliCoordCorrection_nonneg_of_le_one {α p : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) : 0 ≤ bernoulliCoordCorrection α p l := by
  let pI : unitInterval := ⟨p, hp⟩
  rw [← renyiCorrection_bernoulliCoord hα₀ pI l]
  exact renyiCorrection_nonneg_of_le_one hα₁
    (mem_interior_integrableExpSet_of_mem_Icc (η := bernoulliMeasure true false pI)
      (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p) l)

/-- Nonpositivity of `bernoulliCoordCorrection α p l` for `1 ≤ α` and `p ∈ [0, 1]`. -/
theorem bernoulliCoordCorrection_nonpos_of_one_le {α p : ℝ} (hα₁ : 1 ≤ α)
    (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) : bernoulliCoordCorrection α p l ≤ 0 := by
  let pI : unitInterval := ⟨p, hp⟩
  rw [← renyiCorrection_bernoulliCoord (zero_lt_one.trans_le hα₁) pI l]
  exact renyiCorrection_nonpos_of_one_le hα₁
    (interior_subset (mem_interior_integrableExpSet_of_mem_Icc (η := bernoulliMeasure true false pI)
      (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p) l))
    (interior_subset (mem_interior_integrableExpSet_of_mem_Icc (η := bernoulliMeasure true false pI)
      (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p) (α * l)))

/-- Continuity of `α ↦ bernoulliCoordCorrection α p l` at `α = 1` (`Tendsto ... (𝓝 1) (𝓝 0)`). -/
theorem tendsto_bernoulliCoordCorrection_nhds_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    Tendsto (fun α : ℝ ↦ bernoulliCoordCorrection α p l) (𝓝 1) (𝓝 0) := by
  have hd : HasDerivAt (fun α : ℝ ↦ bernoulliCenteredCgf p (α * l))
      (l * (bernoulliTiltedParam p l - p)) 1 :=
    (((hasDerivAt_bernoulliCenteredCgf hp (1 * l)).comp 1
      ((hasDerivAt_id (1 : ℝ)).mul_const l)).congr_deriv (by simp [mul_comm])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hslope : Tendsto (fun α : ℝ ↦
      (bernoulliCenteredCgf p l - bernoulliCenteredCgf p (α * l)) / (1 - α))
      (𝓝[≠] 1) (𝓝 (l * (bernoulliTiltedParam p l - p))) := by
    refine hd.tendsto_slope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
    have h1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
    have h2 : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    simp only [slope_def_field, one_mul]; field_simp [h1, h2]; ring
  have hpunct : Tendsto (fun α : ℝ ↦ bernoulliCoordCorrection α p l) (𝓝[≠] 1) (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := l * (bernoulliTiltedParam p l - p))).sub hslope
    rw [sub_self] at hsub
    exact hsub.congr' (eventually_nhdsWithin_of_forall fun α hα ↦
      (bernoulliCoordCorrection_of_ne_one hα p l).symm)
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpunct ε hε
  refine ⟨δ, hδ, fun {α} hdist ↦ ?_⟩
  by_cases hα : α = 1
  · subst hα; simpa using hε
  · exact hclose hα hdist

/-- **Single-coordinate Bernoulli log-MGF bound from Theorem 2 (`eq:mgf-bound`)**. -/
theorem bernoulliCenteredCgf_le_bernoulliKappa_sub_coordCorrection {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) (l : ℝ) :
    bernoulliCenteredCgf p l ≤
      bernoulliKappa α p * l ^ 2 / 2 - bernoulliCoordCorrection α p l := by
  let pI : unitInterval := ⟨p, hp⟩
  have hcgf := cgf_additiveSum_le (fun _ : Fin 1 ↦ bernoulliMeasure true false pI) hα
    (fun _ ↦ measurable_bernoulliCenteredCoord p) (fun _ ↦ bernoulliCenteredCoord_mem_Icc p)
    (integral_bernoulliCenteredSum 1 pI) l
  rw [← bernoulliCenteredSum_def 1 p, cgf_bernoulliCenteredSum 1 pI l,
    totalTransportConst_bernoulli 1 hα pI, renyiCorrection_bernoulli_pi 1 hα pI l] at hcgf
  norm_num at hcgf; exact hcgf

/-! ### 5. Exact Chernoff, KL–Pinsker, and Rényi rate functions and tail bounds -/

/-- Boundedness above of the Bernoulli Chernoff objective on `(0, ∞)` for `0 ≤ u ≤ 1 - p`. -/
theorem chernoff_bernoulli_bddAbove {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - p) :
    BddAbove ((fun l : ℝ ↦ l * u - bernoulliCenteredCgf p l) '' Ioi 0) :=
  ⟨binaryRenyiDiv 1 (p + u) p, fun _ ⟨l, _, hr⟩ ↦ hr ▸ by
    have hb := mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one (q := p + u)
      ⟨by linarith [hp.1], by linarith⟩ hp l
    simpa using hb⟩

private lemma chernoff_bernoulli_attain {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 - p) :
    ∃ l > (0 : ℝ), l * u - bernoulliCenteredCgf p l = binaryRenyiDiv 1 (p + u) p := by
  set q : ℝ := p + u
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  set r : ℝ := q * (1 - p) / (p * (1 - q))
  have hr_gt1 : 1 < r := by
    dsimp [r]; rw [one_lt_div (mul_pos hp.1 h1q)]; dsimp [q]; nlinarith [hu0]
  refine ⟨Real.log r, Real.log_pos hr_gt1, ?_⟩
  have hexp : Real.exp (Real.log r) = r := Real.exp_log (zero_lt_one.trans hr_gt1)
  have hden : 1 - p + p * r = (1 - p) / (1 - q) := by
    dsimp [r]; field_simp [hp.1.ne', h1q.ne']; ring
  have hlog_r : Real.log r = Real.log q + Real.log (1 - p) - (Real.log p + Real.log (1 - q)) := by
    dsimp [r]
    rw [Real.log_div (mul_pos hq.1 h1p).ne' (mul_pos hp.1 h1q).ne',
      Real.log_mul hq.1.ne' h1p.ne', Real.log_mul hp.1.ne' h1q.ne']
  have hu_eq : u = q - p := by dsimp [q]; ring
  rw [bernoulliCenteredCgf_apply, hexp, hden,
    binaryRenyiDiv_one_eq_log ⟨hq.1.le, hq.2.le⟩ hp, hu_eq, hlog_r,
    Real.log_div h1p.ne' h1q.ne', Real.log_div hq.1.ne' hp.1.ne', Real.log_div h1q.ne' h1p.ne']
  ring

/-- **Exact Bernoulli Chernoff rate (`eq:binary-chernoff`, lines 578–583)**. -/
theorem sSup_chernoff_bernoulli_eq_toReal_binaryKL {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 - p) :
    sSup ((fun l : ℝ ↦ l * u - bernoulliCenteredCgf p l) '' Ioi 0) =
      (binaryKL ⟨p + u, ⟨by linarith [hp.1], by linarith⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal := by
  rw [← binaryRenyiDiv_one_of_mem_Icc ⟨by linarith [hp.1], by linarith⟩ ⟨hp.1.le, hp.2.le⟩]
  obtain ⟨l, hl, heval⟩ := chernoff_bernoulli_attain hp hu0 hu1
  refine le_antisymm (csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_) ?_
  · rintro _ ⟨s, _, rfl⟩
    have hb := mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one (q := p + u)
      ⟨by linarith [hp.1], by linarith⟩ hp s
    simpa using hb
  · exact heval ▸ le_csSup (chernoff_bernoulli_bddAbove hp hu0.le hu1.le) ⟨l, hl, rfl⟩

/-- **Exact Bernoulli Chernoff tail bound (`eq:binary-chernoff`, lines 579–583)**. -/
theorem measureReal_bernoulliSampleMean_sub_ge_le_binaryKL {n : ℕ} (hn : 0 < n)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1 - (p : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {x | u ≤ bernoulliSampleMean n x - p} ≤
      Real.exp (-(n : ℝ) *
        (binaryKL ⟨(p : ℝ) + u, ⟨by linarith [hp.1], by linarith⟩⟩ p).toReal) := by
  obtain ⟨l, hl, heval⟩ := chernoff_bernoulli_attain hp hu0 hu1
  let qI : unitInterval := ⟨(p : ℝ) + u, ⟨by linarith [hp.1], by linarith⟩⟩
  have hset : {x : Fin n → Bool | u ≤ bernoulliSampleMean n x - p} =
      {x : Fin n → Bool | (n : ℝ) * u ≤ bernoulliCenteredSum n p x} := by
    ext x; exact sampleMean_sub_ge_iff_centeredSum_ge hn p u x
  have hint : Integrable (fun ω ↦ Real.exp (l * bernoulliCenteredSum n p ω))
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) := by
    rw [bernoulliCenteredSum_def]
    exact interior_subset (mem_interior_integrableExpSet_additiveSum _
      (fun _ ↦ measurable_bernoulliCenteredCoord p) (fun _ ↦ bernoulliCenteredCoord_mem_Icc p) l)
  rw [hset]
  refine (ProbabilityTheory.measure_ge_le_exp_cgf (X := bernoulliCenteredSum n p) ((n : ℝ) * u)
    hl.le hint).trans (Real.exp_le_exp.mpr ?_)
  rw [cgf_bernoulliCenteredSum n p l, show (binaryKL qI p).toReal = binaryRenyiDiv 1 ((p : ℝ) + u) p
    from (binaryRenyiDiv_one_eq_toReal_binaryKL qI p).symm, ← heval]
  linarith

/-- **Ordentlich–Weinberger / Kearns–Saul KL rate function** $I_D(u) = u^2 / (2 \kappa_1(p))$
(`eq:kearns-saul`, line 587). -/
noncomputable def bernoulliKLRate (p u : ℝ) : ℝ := u ^ 2 / (2 * bernoulliKappa 1 p)

/-- Definitional unfolding of `bernoulliKLRate`. -/
theorem bernoulliKLRate_def (p u : ℝ) : bernoulliKLRate p u = u ^ 2 / (2 * bernoulliKappa 1 p) := by
  rfl

/-- Nonnegativity `0 ≤ bernoulliKLRate p u`. -/
theorem bernoulliKLRate_nonneg (p u : ℝ) : 0 ≤ bernoulliKLRate p u :=
  div_nonneg (sq_nonneg u) (mul_nonneg zero_le_two (bernoulliKappa_nonneg 1 p))

/-- Strict positivity `0 < bernoulliKLRate p u` for `p ∈ (0, 1)` and `u ≠ 0`. -/
theorem bernoulliKLRate_pos {p u : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hu : u ≠ 0) :
    0 < bernoulliKLRate p u :=
  div_pos (sq_pos_of_ne_zero hu) (mul_pos two_pos (bernoulliKappa_one_pos hp))

/-- Formula `bernoulliKLRate p u = u^2 / logMeanWeight p` for `p ∈ (0, 1)`. -/
theorem bernoulliKLRate_eq_div_logMeanWeight {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    bernoulliKLRate p u = u ^ 2 / logMeanWeight p := by
  rw [bernoulliKLRate_def, bernoulliKappa_one_eq hp]; ring

/-- Closed-form formula for `bernoulliKLRate p u` when `p ∈ (0, 1)` and `p ≠ 1 / 2`. -/
theorem bernoulliKLRate_eq_of_ne_half {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hne : p ≠ 1 / 2)
    (u : ℝ) : bernoulliKLRate p u = u ^ 2 * Real.log ((1 - p) / p) / (1 - 2 * p) := by
  rw [bernoulliKLRate_eq_div_logMeanWeight hp, logMeanWeight_of_mem_Ioo_of_ne hp hne,
    div_div_eq_mul_div]

/-- Midpoint evaluation `bernoulliKLRate (1 / 2) u = 2 * u^2`. -/
theorem bernoulliKLRate_half (u : ℝ) : bernoulliKLRate (1 / 2) u = 2 * u ^ 2 := by
  rw [bernoulliKLRate_eq_div_logMeanWeight ⟨by norm_num, by norm_num⟩, logMeanWeight_half]; ring

/-- Improvement of `bernoulliKLRate` over McDiarmid's rate `2 * u^2` for `p ∈ (0, 1)` (line 585). -/
theorem two_mul_sq_le_bernoulliKLRate {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    2 * u ^ 2 ≤ bernoulliKLRate p u := by
  rw [bernoulliKLRate_eq_div_logMeanWeight hp, le_div_iff₀ (logMeanWeight_pos hp)]
  nlinarith [sq_nonneg u, logMeanWeight_le_half p]

/-- Attainment of `bernoulliKLRate p u` at `l₀ = u / bernoulliKappa 1 p`. -/
theorem bernoulliKLRate_eq_at_opt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    (u / bernoulliKappa 1 p) * u - bernoulliKappa 1 p * (u / bernoulliKappa 1 p) ^ 2 / 2 =
      bernoulliKLRate p u := by
  have hk := (bernoulliKappa_one_pos hp).ne'
  rw [bernoulliKLRate_def]; field_simp [hk]; ring

/-- Variational characterization of `bernoulliKLRate p u` on `(0, ∞)` for `p ∈ (0, 1)`, `0 < u`. -/
theorem bernoulliKLRate_eq_sSup {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    bernoulliKLRate p u =
      sSup ((fun l : ℝ ↦ l * u - bernoulliKappa 1 p * l ^ 2 / 2) '' Ioi 0) := by
  have hk := bernoulliKappa_one_pos hp
  have hub (l : ℝ) : l * u - bernoulliKappa 1 p * l ^ 2 / 2 ≤ bernoulliKLRate p u := by
    rw [bernoulliKLRate_def, le_div_iff₀ (mul_pos two_pos hk)]
    nlinarith [sq_nonneg (bernoulliKappa 1 p * l - u)]
  refine le_antisymm ?_ ?_
  · rw [← bernoulliKLRate_eq_at_opt hp u]
    exact le_csSup ⟨bernoulliKLRate p u, fun _ ⟨l, _, hr⟩ ↦ hr ▸ hub l⟩
      ⟨u / bernoulliKappa 1 p, div_pos hu hk, rfl⟩
  · refine csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨l, _, rfl⟩; exact hub l

/-- Upper bound `bernoulliKLRate p u ≤ d(p + u ‖ p)` for `p ∈ (0, 1)` and `p + u ∈ [0, 1]`. -/
theorem bernoulliKLRate_le_toReal_binaryKL {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) :
    bernoulliKLRate p u ≤
      (binaryKL ⟨p + u, ⟨hpu0, hpu1⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal := by
  let l₀ : ℝ := u / bernoulliKappa 1 p
  have hcgf := bernoulliCenteredCgf_le_bernoulliKappa_sub_coordCorrection ⟨hp.1.le, hp.2.le⟩
    one_pos l₀
  rw [bernoulliCoordCorrection_one, sub_zero] at hcgf
  have hleg := mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one ⟨hpu0, hpu1⟩ hp l₀
  rw [← binaryRenyiDiv_one_of_mem_Icc ⟨hpu0, hpu1⟩ ⟨hp.1.le, hp.2.le⟩,
    ← bernoulliKLRate_eq_at_opt hp u]
  linarith

/-- **Exact coincidence of `bernoulliKLRate` and binary KL at `u = 1 - 2 * p`** (Remark 3). -/
theorem bernoulliKLRate_one_sub_two_mul {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    bernoulliKLRate p (1 - 2 * p) =
      (binaryKL ⟨1 - p, ⟨by linarith, by linarith⟩⟩ ⟨p, ⟨hp0.le, by linarith⟩⟩).toReal := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  rw [← binaryRenyiDiv_one_of_mem_Icc ⟨by linarith, by linarith⟩ ⟨hp0.le, by linarith⟩,
    binaryRenyiDiv_one_one_sub hp, bernoulliKLRate_eq_of_ne_half hp hp2.ne]
  have h12 : 1 - 2 * p ≠ 0 := by linarith
  field_simp [h12]

/-- **KL–Pinsker / Ordentlich–Weinberger Bernoulli tail bound** (lines 585–589). -/
theorem measureReal_bernoulliSampleMean_sub_ge_le_klRate {n : ℕ} (hn : 0 < n)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {x | u ≤ bernoulliSampleMean n x - p} ≤
      Real.exp (-(n : ℝ) * bernoulliKLRate p u) := by
  let l₀ : ℝ := u / bernoulliKappa 1 p
  have hl₀ : 0 ≤ l₀ := div_nonneg hu (bernoulliKappa_one_pos hp).le
  have hset : {x : Fin n → Bool | u ≤ bernoulliSampleMean n x - p} =
      {x : Fin n → Bool | (n : ℝ) * u ≤ bernoulliCenteredSum n p x} := by
    ext x; exact sampleMean_sub_ge_iff_centeredSum_ge hn p u x
  rw [hset, bernoulliCenteredSum_def]
  refine (measureReal_additiveSum_ge_le_exp_of_pos
    (fun _ : Fin n ↦ bernoulliMeasure true false p) one_pos
    (fun _ ↦ measurable_bernoulliCenteredCoord p) (fun _ ↦ bernoulliCenteredCoord_mem_Icc p)
    (integral_bernoulliCenteredSum n p) ((n : ℝ) * u) hl₀).trans (Real.exp_le_exp.mpr ?_)
  rw [totalTransportConst_bernoulli n one_pos p, renyiCorrection_one]
  have hopt := bernoulliKLRate_eq_at_opt hp u
  dsimp [l₀] at *; nlinarith

/-- **McDiarmid / Hoeffding Bernoulli tail bound** `Pr(X̄_n - p ≥ u) ≤ exp(-2 * n * u^2)`
(line 585). -/
theorem measureReal_bernoulliSampleMean_sub_ge_le_mcdiarmid {n : ℕ} (hn : 0 < n)
    {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {x | u ≤ bernoulliSampleMean n x - p} ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  (measureReal_bernoulliSampleMean_sub_ge_le_klRate hn hp hu).trans <|
    Real.exp_le_exp.mpr <| by
      nlinarith [two_mul_sq_le_bernoulliKLRate hp u, (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]

/-- **Bernoulli Rényi rate function** $I_{\mathrm{R}}(u)$ (`eq:binary-rate`, lines 621–626). -/
noncomputable def bernoulliRenyiRate (p u : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, ∃ l > (0 : ℝ),
    r = l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l}

/-- Definitional unfolding of `bernoulliRenyiRate`. -/
theorem bernoulliRenyiRate_def (p u : ℝ) :
    bernoulliRenyiRate p u =
      sSup {r : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, ∃ l > (0 : ℝ),
        r = l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l} := by rfl

/-- **Supercritical Bernoulli Rényi rate function** for `1 < α` (Remark 3, lines 864–867). -/
noncomputable def bernoulliRenyiRateGtOne (p u : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ α > (1 : ℝ), ∃ l > (0 : ℝ),
    r = l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l}

/-- Definitional unfolding of `bernoulliRenyiRateGtOne`. -/
theorem bernoulliRenyiRateGtOne_def (p u : ℝ) :
    bernoulliRenyiRateGtOne p u =
      sSup {r : ℝ | ∃ α > (1 : ℝ), ∃ l > (0 : ℝ),
        r = l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l} := by rfl

/-- Pointwise dominance of every Rényi rate objective by `d(p + u ‖ p)`. -/
theorem bernoulliRenyiObj_le_toReal_binaryKL {α p u : ℝ} (hα : 0 < α) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) (l : ℝ) :
    l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l ≤
      (binaryKL ⟨p + u, ⟨hpu0, hpu1⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal := by
  have hcgf := bernoulliCenteredCgf_le_bernoulliKappa_sub_coordCorrection ⟨hp.1.le, hp.2.le⟩ hα l
  have hleg := mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one ⟨hpu0, hpu1⟩ hp l
  rw [← binaryRenyiDiv_one_of_mem_Icc ⟨hpu0, hpu1⟩ ⟨hp.1.le, hp.2.le⟩]
  linarith

/-- `BddAbove` of the objective set defining `bernoulliRenyiRate p u` when `p + u ∈ [0, 1]`. -/
theorem bernoulliRenyiRate_bddAbove {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) :
    BddAbove {r : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, ∃ l > (0 : ℝ),
      r = l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l} := by
  refine ⟨(binaryKL ⟨p + u, ⟨hpu0, hpu1⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal, ?_⟩
  rintro _ ⟨α, hα, l, _, rfl⟩
  exact bernoulliRenyiObj_le_toReal_binaryKL hα.1 hp hpu0 hpu1 l

/-- `BddAbove` of the objective set defining `bernoulliRenyiRateGtOne p u` when `p + u ∈ [0, 1]`. -/
theorem bernoulliRenyiRateGtOne_bddAbove {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) :
    BddAbove {r : ℝ | ∃ α > (1 : ℝ), ∃ l > (0 : ℝ),
      r = l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l} := by
  refine ⟨(binaryKL ⟨p + u, ⟨hpu0, hpu1⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal, ?_⟩
  rintro _ ⟨α, hα, l, _, rfl⟩
  exact bernoulliRenyiObj_le_toReal_binaryKL (zero_lt_one.trans hα) hp hpu0 hpu1 l

/-- Lower-bound introduction lemma for `bernoulliRenyiRate p u`. -/
theorem le_bernoulliRenyiRate {p u α l : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) :
    l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l ≤
      bernoulliRenyiRate p u := by
  rw [bernoulliRenyiRate_def]
  exact le_csSup (bernoulliRenyiRate_bddAbove hp hpu0 hpu1) ⟨α, hα, l, hl, rfl⟩

/-- Lower-bound introduction lemma for `bernoulliRenyiRateGtOne p u`. -/
theorem le_bernoulliRenyiRateGtOne {p u α l : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) (hα : 1 < α) (hl : 0 < l) :
    l * u - bernoulliKappa α p * l ^ 2 / 2 + bernoulliCoordCorrection α p l ≤
      bernoulliRenyiRateGtOne p u := by
  rw [bernoulliRenyiRateGtOne_def]
  exact le_csSup (bernoulliRenyiRateGtOne_bddAbove hp hpu0 hpu1) ⟨α, hα, l, hl, rfl⟩

/-- Upper bound `bernoulliRenyiRate p u ≤ d(p + u ‖ p)` for `p ∈ (0, 1)` and `p + u ∈ [0, 1]`. -/
theorem bernoulliRenyiRate_le_toReal_binaryKL {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) :
    bernoulliRenyiRate p u ≤
      (binaryKL ⟨p + u, ⟨hpu0, hpu1⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal := by
  rw [bernoulliRenyiRate_def]
  refine csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, l, _, rfl⟩
  exact bernoulliRenyiObj_le_toReal_binaryKL hα.1 hp hpu0 hpu1 l

/-- Upper bound `bernoulliRenyiRateGtOne p u ≤ d(p + u ‖ p)` for `p ∈ (0, 1)`, `p + u ∈ [0, 1]`. -/
theorem bernoulliRenyiRateGtOne_le_toReal_binaryKL {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hpu0 : 0 ≤ p + u) (hpu1 : p + u ≤ 1) :
    bernoulliRenyiRateGtOne p u ≤
      (binaryKL ⟨p + u, ⟨hpu0, hpu1⟩⟩ ⟨p, ⟨hp.1.le, hp.2.le⟩⟩).toReal := by
  rw [bernoulliRenyiRateGtOne_def]
  refine csSup_le ⟨_, ⟨2, by norm_num, 1, one_pos, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, l, _, rfl⟩
  exact bernoulliRenyiObj_le_toReal_binaryKL (zero_lt_one.trans hα) hp hpu0 hpu1 l

/-- Nonnegativity `0 ≤ bernoulliRenyiRate p u` for `p ∈ (0, 1)` and `0 ≤ u ≤ 1 - p`. -/
theorem bernoulliRenyiRate_nonneg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 - p) : 0 ≤ bernoulliRenyiRate p u := by
  by_contra! hneg
  set K : ℝ := bernoulliKappa (1 / 2) p
  have hK : 0 ≤ K := bernoulliKappa_nonneg (1 / 2) p
  let l : ℝ := min 1 (-bernoulliRenyiRate p u / (K + 1))
  have hl_pos : 0 < l := lt_min one_pos (div_pos (neg_pos.mpr hneg) (by linarith))
  have hl1 : l ≤ 1 := min_le_left _ _
  have hl2 : l * (K + 1) ≤ -bernoulliRenyiRate p u :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hle := le_bernoulliRenyiRate (u := u) hp (by linarith [hp.1]) (by linarith)
    ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩ hl_pos
  have hcorr := bernoulliCoordCorrection_nonneg_of_le_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) ⟨hp.1.le, hp.2.le⟩ l
  have hsq : l ^ 2 ≤ l := by nlinarith [hl_pos]
  nlinarith [mul_nonneg hl_pos.le hu0, mul_le_mul_of_nonneg_left hsq hK]

private lemma sSup_tail_bound {n : ℕ} {P : Measure (Fin n → Bool)} {E : Set (Fin n → Bool)}
    {S : Set ℝ} (hn : 0 < n) (hS_ne : S.Nonempty)
    (hbound : ∀ r ∈ S, P.real E ≤ Real.exp (-(n : ℝ) * r)) :
    P.real E ≤ Real.exp (-(n : ℝ) * sSup S) := by
  rcases measureReal_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp hpos]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : sSup S ≤ -Real.log (P.real E) / (n : ℝ) :=
      csSup_le hS_ne fun r hr ↦ (le_div_iff₀ hn').mpr
        (by linarith [(Real.log_le_iff_le_exp hpos).mpr (hbound r hr)])
    linarith [(le_div_iff₀ hn').mp hle]

/-- **Bernoulli Rényi tail bound (`eq:binary-tail`, lines 615–626)**. -/
theorem measureReal_bernoulliSampleMean_sub_ge_le_renyiRate {n : ℕ} (hn : 0 < n)
    (p : unitInterval) (u : ℝ) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {x | u ≤ bernoulliSampleMean n x - p} ≤
      Real.exp (-(n : ℝ) * bernoulliRenyiRate p u) := by
  rw [bernoulliRenyiRate_def]
  refine sSup_tail_bound hn ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, l, hl, rfl⟩
  rw [show {x : Fin n → Bool | u ≤ bernoulliSampleMean n x - p} =
    {x : Fin n → Bool | (n : ℝ) * u ≤ bernoulliCenteredSum n p x} from
    Set.ext fun x ↦ sampleMean_sub_ge_iff_centeredSum_ge hn p u x, bernoulliCenteredSum_def]
  refine (measureReal_additiveSum_ge_le_exp_of_pos
    (fun _ : Fin n ↦ bernoulliMeasure true false p) hα.1
    (fun _ ↦ measurable_bernoulliCenteredCoord p) (fun _ ↦ bernoulliCenteredCoord_mem_Icc p)
    (integral_bernoulliCenteredSum n p) ((n : ℝ) * u) hl.le).trans (Real.exp_le_exp.mpr ?_)
  rw [totalTransportConst_bernoulli n hα.1 p, ← bernoulliCenteredSum_def,
    renyiCorrection_bernoulli_pi n hα.1 p l]; linarith

/-- **Supercritical Bernoulli Rényi tail bound (`1 < α`, Remark 3, lines 864–867)**. -/
theorem measureReal_bernoulliSampleMean_sub_ge_le_renyiRateGtOne {n : ℕ} (hn : 0 < n)
    (p : unitInterval) (u : ℝ) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {x | u ≤ bernoulliSampleMean n x - p} ≤
      Real.exp (-(n : ℝ) * bernoulliRenyiRateGtOne p u) := by
  rw [bernoulliRenyiRateGtOne_def]
  refine sSup_tail_bound hn ⟨_, ⟨2, by norm_num, 1, one_pos, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, l, hl, rfl⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [show {x : Fin n → Bool | u ≤ bernoulliSampleMean n x - p} =
    {x : Fin n → Bool | (n : ℝ) * u ≤ bernoulliCenteredSum n p x} from
    Set.ext fun x ↦ sampleMean_sub_ge_iff_centeredSum_ge hn p u x, bernoulliCenteredSum_def]
  refine (measureReal_additiveSum_ge_le_exp_of_pos
    (fun _ : Fin n ↦ bernoulliMeasure true false p) hα0
    (fun _ ↦ measurable_bernoulliCenteredCoord p) (fun _ ↦ bernoulliCenteredCoord_mem_Icc p)
    (integral_bernoulliCenteredSum n p) ((n : ℝ) * u) hl.le).trans (Real.exp_le_exp.mpr ?_)
  rw [totalTransportConst_bernoulli n hα0 p, ← bernoulliCenteredSum_def,
    renyiCorrection_bernoulli_pi n hα0 p l]; linarith

/-- Intended-domain non-vacuity: for `0 < n`, `0 < (p : ℝ)`, and `u ≤ 1 - p`, the upper-tail event
`{x | u ≤ bernoulliSampleMean n x - p}` has strictly positive probability `≥ p ^ n > 0`. -/
theorem measureReal_bernoulliSampleMean_sub_ge_pos {n : ℕ} (hn : 0 < n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) {u : ℝ} (hu1 : u ≤ 1 - (p : ℝ)) :
    0 < (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
      {x | u ≤ bernoulliSampleMean n x - p} := by
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hx₁_mem : x₁ ∈ {x : Fin n → Bool | u ≤ bernoulliSampleMean n x - p} := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hm : bernoulliSampleMean n x₁ = 1 := by
      rw [bernoulliSampleMean_def]; simp [x₁, div_self hn0]
    simp only [mem_ofPred, hm, hu1]
  have hsing : ({x₁} : Set (Fin n → Bool)) = univ.pi (fun _ : Fin n ↦ ({true} : Set Bool)) := by
    ext x; simp [x₁, funext_iff]
  have hpos_real : 0 < (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {x₁} := by
    rw [measureReal_def, hsing, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      bernoulliMeasure_true_singleton, ← ENNReal.ofReal_pow hp0.le,
      ENNReal.toReal_ofReal (pow_nonneg hp0.le n)]
    exact pow_pos hp0 n
  exact hpos_real.trans_le (measureReal_mono (singleton_subset_iff.mpr hx₁_mem)
    (measure_ne_top _ _))

/-- **Upper bound at `u = 1 - 2 * p` for `0 < α < 1` (Remark 3, lines 865–866)**. -/
theorem bernoulliRenyiRate_one_sub_two_mul_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    bernoulliRenyiRate p (1 - 2 * p) ≤ bernoulliKLRate p (1 - 2 * p) := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  rw [bernoulliKLRate_one_sub_two_mul hp0 hp2]
  exact (bernoulliRenyiRate_le_toReal_binaryKL hp (u := 1 - 2 * p) (by linarith)
    (by linarith)).trans_eq (by congr 2; apply Subtype.ext; ring)

/-- **Upper bound at `u = 1 - 2 * p` for `1 < α` (Remark 3, lines 865–866)**. -/
theorem bernoulliRenyiRateGtOne_one_sub_two_mul_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    bernoulliRenyiRateGtOne p (1 - 2 * p) ≤ bernoulliKLRate p (1 - 2 * p) := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  rw [bernoulliKLRate_one_sub_two_mul hp0 hp2]
  exact (bernoulliRenyiRateGtOne_le_toReal_binaryKL hp (u := 1 - 2 * p) (by linarith)
    (by linarith)).trans_eq (by congr 2; apply Subtype.ext; ring)

/-- Supercritical Rényi rate dominates `bernoulliKLRate` for `p ∈ (0, 1)` and `0 < u ≤ 1 - p`. -/
theorem bernoulliKLRate_le_bernoulliRenyiRateGtOne {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 - p) :
    bernoulliKLRate p u ≤ bernoulliRenyiRateGtOne p u := by
  by_contra! hlt
  set ε : ℝ := bernoulliKLRate p u - bernoulliRenyiRateGtOne p u
  set l₀ : ℝ := u / bernoulliKappa 1 p
  have hl₀ : 0 < l₀ := div_pos hu0 (bernoulliKappa_one_pos hp)
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp
    (tendsto_bernoulliCoordCorrection_nhds_one ⟨hp.1.le, hp.2.le⟩ l₀) ε (sub_pos.mpr hlt)
  let α : ℝ := 1 + δ / 2
  have hα_gt1 : 1 < α := by dsimp [α]; linarith
  have hdist : dist α 1 < δ := by
    rw [Real.dist_eq]; dsimp [α]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hc : -ε < bernoulliCoordCorrection α p l₀ :=
    neg_lt_of_abs_lt (by simpa [Real.dist_eq] using hclose hdist)
  have hkap : bernoulliKappa α p ≤ bernoulliKappa 1 p :=
    bernoulliKappa_anti_of_le one_pos hα_gt1.le p
  have hle := le_bernoulliRenyiRateGtOne (u := u) hp (by linarith [hp.1]) (by linarith) hα_gt1 hl₀
  have hopt := bernoulliKLRate_eq_at_opt hp u
  have hquad : bernoulliKappa α p * l₀ ^ 2 / 2 ≤ bernoulliKappa 1 p * l₀ ^ 2 / 2 := by
    nlinarith [sq_nonneg l₀]
  dsimp [l₀, ε] at *; linarith

end Papers.arxiv_2610_17736
