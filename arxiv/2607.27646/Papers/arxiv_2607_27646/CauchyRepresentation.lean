/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Ruei Lin, "Metric Rigidity in Anchored
   Sobolev Spaces on Intervals", arXiv:2607.27646v1, https://arxiv.org/abs/2607.27646. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.27646/README.md.
-/

public import Papers.arxiv_2607_27646.AtomicLp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Cauchy Integral Representation, Banach Completeness, and Positive Tingley Problem

This module completes the function-space foundations of `AnchoredSobolev k p hab hx₀` and states
the positive-sphere variant of Tingley's extension problem:

1. **Banach completeness (`AnchoredSobolev.instCompleteSpace`)**: `AnchoredSobolev k p hab hx₀` is
   a complete normed space over `ℂ` for all `1 ≤ p ≤ ∞`.
2. **Complex $L^p$ function value (`AnchoredSobolev.value`)**: canonical embedding of
   `AnchoredSobolev k p hab hx₀` into `Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))` with
   linearity and real/imaginary projection lemmas.
3. **Cauchy single-integral formula (`cauchyIntegral`, `iteratedIntegral_eq_cauchyIntegral`,
   `iteratedIntegral_derivs_of_cauchy`, `complexCauchyIntegral`,
   `AnchoredSobolev.value_ae_eq_taylor_add_cauchyIntegral`)**: equivalence between the `k`-fold
   iterated interval integral from `x₀` and Cauchy's single-integral operator
   $$R_k g(x) = \frac{1}{(k - 1)!} \int_{x_0}^x (x - t)^{k - 1} g(t)\,dt,$$
   the lower-order derivative identity $D^j(R_k g) = R_{k - j} g$ on `[a, b]` for `j < k`, and the
   almost-everywhere complex Taylor--Cauchy representation of every anchored Sobolev function.
4. **Positive-sphere Tingley problem (`PositiveTingleyProblem`)**: general formulation of the
   extension problem for surjective isometries between positive unit spheres of ordered normed
   spaces.

## Main declarations

* `Papers.«arxiv-2607.27646».AnchoredSobolev.instCompleteSpace`
* `Papers.«arxiv-2607.27646».AnchoredSobolev.value`
* `Papers.«arxiv-2607.27646».cauchyIntegral`
* `Papers.«arxiv-2607.27646».iteratedIntegral_eq_cauchyIntegral`
* `Papers.«arxiv-2607.27646».iteratedIntegral_derivs_of_cauchy`
* `Papers.«arxiv-2607.27646».exists_wkp_cauchyIntegral`
* `Papers.«arxiv-2607.27646».complexCauchyIntegral`
* `Papers.«arxiv-2607.27646».AnchoredSobolev.value_ae_eq_taylor_add_cauchyIntegral`
* `Papers.«arxiv-2607.27646».PositiveTingleyProblem`

## Source correspondence

* `METRIC_RIGIDITY_IN_ANCHORED_SOBOLEV_SPACES_ON_INTERVALS.tex`
  (`arXiv:2607.27646v1`, Section 1 and Section 2): `\label{Tingley}`, Banach space property of
  $(W^{k,p}_\mathbb{C}(\Omega), \|\cdot\|_{k,p})$, Cauchy operator $R_k g$ and derivative formula
  $D^j(R_k g)$ in the proof of `\label{prop:2.1}` (lines 225--250), and equation
  `(2.2)`.
-/

public section

namespace Papers.arxiv_2607_27646

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped ComplexOrder ContDiff ENNReal Interval NNReal

section CompletenessAndValue

/-- With the anchored Sobolev norm, `AnchoredSobolev k p hab hx₀` is a complete normed space
(Banach space) for all `1 ≤ p ≤ ∞`. -/
instance AnchoredSobolev.instCompleteSpace {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b x₀ : ℝ} {hab : a < b} {hx₀ : x₀ ∈ Set.Ioo a b} :
    CompleteSpace (AnchoredSobolev k p hab hx₀) :=
  (anchoredSobolevToLpEquiv k (p := p) hab hx₀).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Underlying complex `L^p(a, b)` function value `f.re + i f.im` of an element of
`AnchoredSobolev k p hab hx₀`. -/
noncomputable def AnchoredSobolev.value {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b x₀ : ℝ} {hab : a < b} {hx₀ : x₀ ∈ Set.Ioo a b}
    (f : AnchoredSobolev k p hab hx₀) :
    Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ)) :=
  Lp.ofRealLI ℂ p _ (Wkp.value k f.re) + Complex.I • Lp.ofRealLI ℂ p _ (Wkp.value k f.im)

namespace AnchoredSobolev

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
  {hab : a < b} {hx₀ : x₀ ∈ Set.Ioo a b}

theorem value_def (f : AnchoredSobolev k p hab hx₀) :
    f.value =
      Lp.ofRealLI ℂ p _ (Wkp.value k f.re) + Complex.I • Lp.ofRealLI ℂ p _ (Wkp.value k f.im) := by
  unfold value
  rfl

@[simp]
theorem value_zero : (0 : AnchoredSobolev k p hab hx₀).value = 0 := by
  have hz : Wkp.value k (0 : Wkp volume (intervalOpen a b) p k) = 0 := by
    simpa only [zero_smul] using Wkp.value_smul k (0 : ℝ) (0 : Wkp volume (intervalOpen a b) p k)
  rw [value_def, zero_re, zero_im, hz, (Lp.ofRealLI ℂ p _).map_zero, smul_zero, add_zero]

@[simp]
theorem value_add (f g : AnchoredSobolev k p hab hx₀) :
    (f + g).value = f.value + g.value := by
  simp only [value_def, add_re, add_im, Wkp.value_add, map_add, smul_add]
  abel

@[simp]
theorem reCLM_value (f : AnchoredSobolev k p hab hx₀) :
    Lp.reCLM ℂ p _ f.value = Wkp.value k f.re := by
  rw [value_def, (Lp.reCLM ℂ p _).map_add, Lp.reCLM_ofRealLI,
    ← RCLike.I_to_complex, Lp.reCLM_I_smul_ofRealLI, add_zero]

@[simp]
theorem imCLM_value (f : AnchoredSobolev k p hab hx₀) :
    Lp.imCLM ℂ p _ f.value = Wkp.value k f.im := by
  rw [value_def, (Lp.imCLM ℂ p _).map_add, Lp.imCLM_ofRealLI,
    ← RCLike.I_to_complex, Lp.imCLM_I_smul_ofRealLI Complex.I_im, zero_add]

theorem coeFn_value (f : AnchoredSobolev k p hab hx₀) :
    (f.value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ ⟨Wkp.value k f.re x, Wkp.value k f.im x⟩ := by
  have hμ : volume.restrict (intervalOpen a b : Set ℝ) = volume.restrict (Set.Ioo a b) := by
    rw [coe_intervalOpen]
  rw [← hμ, value_def]
  filter_upwards [Lp.coeFn_add (Lp.ofRealLI ℂ p _ (Wkp.value k f.re))
      (Complex.I • Lp.ofRealLI ℂ p _ (Wkp.value k f.im)),
    Lp.coeFn_ofRealLI (𝕜 := ℂ) (Wkp.value k f.re),
    Lp.coeFn_smul Complex.I (Lp.ofRealLI ℂ p _ (Wkp.value k f.im)),
    Lp.coeFn_ofRealLI (𝕜 := ℂ) (Wkp.value k f.im)] with x ha hre hs him
  rw [ha, Pi.add_apply, hre, hs, Pi.smul_apply, him, smul_eq_mul]
  apply Complex.ext <;> simp

@[simp]
theorem value_smul (c : ℂ) (f : AnchoredSobolev k p hab hx₀) :
    (c • f).value = c • f.value := by
  have hiff : ∀ P : ℝ → Prop,
      (∀ᵐ x ∂volume.restrict (intervalOpen a b : Set ℝ), P x) ↔
        (∀ᵐ x ∂volume.restrict (Set.Ioo a b), P x) := fun P ↦ by rw [coe_intervalOpen]
  have hsub : ∀ u v : Wkp volume (intervalOpen a b) p k,
      Wkp.value k (u - v) = Wkp.value k u - Wkp.value k v := fun u v ↦ by
    rw [sub_eq_add_neg, Wkp.value_add, ← neg_one_smul ℝ v, Wkp.value_smul, neg_one_smul,
      ← sub_eq_add_neg]
  ext1
  refine (hiff _).mpr ?_
  have hre : (Wkp.value k (c • f).re : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ c.re * Wkp.value k f.re x - c.im * Wkp.value k f.im x := (hiff _).mp <| by
    rw [smul_re, hsub, Wkp.value_smul, Wkp.value_smul]
    filter_upwards [Lp.coeFn_sub (c.re • Wkp.value k f.re) (c.im • Wkp.value k f.im),
      Lp.coeFn_smul c.re (Wkp.value k f.re), Lp.coeFn_smul c.im (Wkp.value k f.im)]
      with x hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have him : (Wkp.value k (c • f).im : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ c.re * Wkp.value k f.im x + c.im * Wkp.value k f.re x := (hiff _).mp <| by
    rw [smul_im, Wkp.value_add, Wkp.value_smul, Wkp.value_smul]
    filter_upwards [Lp.coeFn_add (c.re • Wkp.value k f.im) (c.im • Wkp.value k f.re),
      Lp.coeFn_smul c.re (Wkp.value k f.im), Lp.coeFn_smul c.im (Wkp.value k f.re)]
      with x ha h1 h2
    rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hrhs : ((c • f.value : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo a b)] fun x ↦ c * f.value x := (hiff _).mp <| by
    filter_upwards [Lp.coeFn_smul c f.value] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [(c • f).coeFn_value, f.coeFn_value, hre, him, hrhs] with x h1 h2 h3 h4 h5
  rw [h1, h5, h2, h3, h4]
  apply Complex.ext <;> simp

end AnchoredSobolev

end CompletenessAndValue

section CauchyRepresentation

private lemma intervalOpen_eq (a b : ℝ) : intervalOpen a b = ⟨Set.Ioo a b, isOpen_Ioo⟩ :=
  Opens.ext (coe_intervalOpen a b)

/-- Cauchy single-integral remainder operator `R_k g`: for `k = 0`, `cauchyIntegral x₀ 0 g = g`,
and for `k = m + 1`,
`cauchyIntegral x₀ (m + 1) g x = (1 / m! : ℝ) * ∫ t in x₀..x, (x - t) ^ m * g t`. -/
noncomputable def cauchyIntegral (x₀ : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | m + 1, g => fun x ↦ (1 / (Nat.factorial m : ℝ)) * ∫ t in x₀..x, (x - t) ^ m * g t

@[simp]
theorem cauchyIntegral_zero (x₀ : ℝ) (g : ℝ → ℝ) : cauchyIntegral x₀ 0 g = g := by
  unfold cauchyIntegral
  rfl

@[simp]
theorem cauchyIntegral_succ (x₀ : ℝ) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    cauchyIntegral x₀ (m + 1) g x =
      (1 / (Nat.factorial m : ℝ)) * ∫ t in x₀..x, (x - t) ^ m * g t := by
  unfold cauchyIntegral
  rfl

theorem cauchyIntegral_succ_self (x₀ : ℝ) (m : ℕ) (g : ℝ → ℝ) :
    cauchyIntegral x₀ (m + 1) g x₀ = 0 := by
  simp

private noncomputable def binomMonomial (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / (Nat.factorial n : ℝ)

private lemma contDiff_binomMonomial (n : ℕ) : ContDiff ℝ ∞ (binomMonomial n) :=
  ((contDiff_id (𝕜 := ℝ)).pow n).div_const (Nat.factorial n : ℝ)

private lemma fderiv_binomMonomial_succ (n : ℕ) (x : ℝ) :
    fderiv ℝ (binomMonomial (n + 1)) x 1 = binomMonomial n x := by
  have hd : HasDerivAt (binomMonomial (n + 1)) (binomMonomial n x) x := by
    unfold binomMonomial
    convert (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ) using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  rw [hd.hasFDerivAt.fderiv]
  simp

private lemma fderiv_binomMonomial_zero (x : ℝ) :
    fderiv ℝ (binomMonomial 0) x 1 = 0 := by
  have heq : binomMonomial 0 = fun _ : ℝ ↦ (1 : ℝ) := by ext; simp [binomMonomial]
  rw [heq]
  simp

private lemma sub_pow_div_factorial (n : ℕ) (x t : ℝ) :
    (1 / (Nat.factorial n : ℝ)) * (x - t) ^ n =
      ∑ i ∈ Finset.range (n + 1), binomMonomial (n - i) x * ((-t) ^ i / (Nat.factorial i : ℝ)) := by
  have hexp : (x - t) ^ n =
      ∑ i ∈ Finset.range (n + 1), (-t) ^ i * x ^ (n - i) * (n.choose i : ℝ) := by
    simpa [sub_eq_add_neg, add_comm] using add_pow (-t) x n
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (n - i) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hci : (n.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have hfi : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfni : (Nat.factorial (n - i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  unfold binomMonomial
  rw [← hchoose]
  field_simp

private lemma integrableOn_smul_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b))
    {g : ℝ → E} (hg : IntegrableOn g (Set.Ioo a b) volume) :
    IntegrableOn (fun t ↦ φ t • g t) (Set.Ioo a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine hg.bdd_smul C ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private lemma intervalIntegrable_of_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {a b x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    {h : ℝ → E} (hh : IntegrableOn h (Set.Ioo a b) volume) :
    IntervalIntegrable h volume x₀ x :=
  intervalIntegrable_iff.mpr <| ((integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp hh).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₀ hx))

private lemma intervalIntegrable_sum {ι : Type*} {x₀ x : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume x₀ x) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume x₀ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum {ι : Type*} {x₀ x : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume x₀ x) :
    (∫ t in x₀..x, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in x₀..x, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have htail : ∀ i ∈ s, IntervalIntegrable (f i) volume x₀ x :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s))
        (intervalIntegrable_sum s htail), ih htail]

private lemma continuousOn_sum {ι : Type*} {s : Set ℝ} (u : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j u hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j u)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cauchyIntegral_eq_binom_sum {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo a b) volume) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    cauchyIntegral x₀ (m + 1) g x =
      ∑ i ∈ Finset.range (m + 1),
        binomMonomial (m - i) x * ∫ t in x₀..x, ((-t) ^ i / (Nat.factorial i : ℝ)) * g t := by
  have hterm_int : ∀ i ∈ Finset.range (m + 1),
      IntervalIntegrable
        (fun t ↦ binomMonomial (m - i) x * (((-t) ^ i / (Nat.factorial i : ℝ)) * g t))
        volume x₀ x := fun i _ ↦ by
    have hint : IntegrableOn (fun t ↦ ((-t) ^ i / (Nat.factorial i : ℝ)) * g t)
        (Set.Ioo a b) volume :=
      integrableOn_smul_of_continuousOn_Icc ((continuousOn_id.neg.pow i).div_const _) hg
    exact (intervalIntegrable_of_integrableOn_Ioo hx₀ hx hint).const_mul _
  have hfun : (fun t ↦ (1 / (Nat.factorial m : ℝ)) * ((x - t) ^ m * g t)) =
      fun t ↦ ∑ i ∈ Finset.range (m + 1),
        binomMonomial (m - i) x * (((-t) ^ i / (Nat.factorial i : ℝ)) * g t) := by
    ext t
    rw [← mul_assoc, sub_pow_div_factorial m x t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cauchyIntegral_succ, ← intervalIntegral.integral_const_mul, hfun,
    intervalIntegral_sum (Finset.range (m + 1)) hterm_int]
  exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _

private lemma continuousOn_cauchyIntegral {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo a b) volume) (m : ℕ) :
    ContinuousOn (cauchyIntegral x₀ (m + 1) g) (Set.Icc a b) := by
  refine (continuousOn_sum (Finset.range (m + 1)) fun i _ ↦ ?_).congr
    fun x hx ↦ cauchyIntegral_eq_binom_sum hx₀ hg m hx
  have hint_i : IntegrableOn (fun t ↦ ((-t) ^ i / (Nat.factorial i : ℝ)) * g t)
      (Set.Ioo a b) volume :=
    integrableOn_smul_of_continuousOn_Icc ((continuousOn_id.neg.pow i).div_const _) hg
  exact (contDiff_binomMonomial (m - i)).continuous.continuousOn.mul
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint_i hx₀)

private lemma hasWeakLineDerivOn_cauchyIntegral {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo a b) volume) (m : ℕ) :
    HasWeakLineDerivOn volume (intervalOpen a b)
      (cauchyIntegral x₀ (m + 1) g) (cauchyIntegral x₀ m g) 1 := by
  cases m with
  | zero =>
      have heq : cauchyIntegral x₀ 1 g = fun x ↦ ∫ t in x₀..x, g t := by ext; simp
      rw [intervalOpen_eq, heq, cauchyIntegral_zero]
      exact TauCeti.hasWeakLineDerivOn_intervalIntegral hg.locallyIntegrableOn hx₀
  | succ m =>
      let h : ℕ → ℝ → ℝ := fun i t ↦ ((-t) ^ i / (Nat.factorial i : ℝ)) * g t
      let F : ℕ → ℝ → ℝ := fun i x ↦ ∫ t in x₀..x, h i t
      have hh_int : ∀ i, IntegrableOn (h i) (Set.Ioo a b) volume := fun i ↦
        integrableOn_smul_of_continuousOn_Icc ((continuousOn_id.neg.pow i).div_const _) hg
      have hF_deriv : ∀ i, HasWeakLineDerivOn volume (intervalOpen a b) (F i) (h i) 1 := fun i ↦ by
        rw [intervalOpen_eq]
        exact TauCeti.hasWeakLineDerivOn_intervalIntegral (hh_int i).locallyIntegrableOn hx₀
      have hsum := HasWeakLineDerivOn.sum (Finset.range (m + 2)) fun i _ ↦
        (hF_deriv i).contDiff_smul (contDiff_binomMonomial (m + 1 - i))
      have hu_ae : (fun x ↦ ∑ i ∈ Finset.range (m + 2), binomMonomial (m + 1 - i) x • F i x)
          =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)] cauchyIntegral x₀ (m + 2) g := by
        rw [coe_intervalOpen]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simpa only [smul_eq_mul] using (cauchyIntegral_eq_binom_sum
          (Ioo_subset_Icc_self hx₀) hg (m + 1) (Ioo_subset_Icc_self hx)).symm
      have hdu_ae : (fun x ↦ ∑ i ∈ Finset.range (m + 2),
            (binomMonomial (m + 1 - i) x • h i x +
              fderiv ℝ (binomMonomial (m + 1 - i)) x 1 • F i x))
          =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)] cauchyIntegral x₀ (m + 1) g := by
        rw [coe_intervalOpen]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Finset.sum_add_distrib]
        have hdiag : ∑ i ∈ Finset.range (m + 2), binomMonomial (m + 1 - i) x • h i x = 0 := by
          have heq : ∑ i ∈ Finset.range (m + 2), binomMonomial (m + 1 - i) x • h i x =
              (∑ i ∈ Finset.range (m + 2),
                binomMonomial (m + 1 - i) x * ((-x) ^ i / (Nat.factorial i : ℝ))) * g x := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [h, smul_eq_mul, mul_assoc]
          rw [heq, ← sub_pow_div_factorial (m + 1) x x, sub_self, zero_pow (Nat.succ_ne_zero m),
            mul_zero, zero_mul]
        have hrem : ∑ i ∈ Finset.range (m + 2),
              fderiv ℝ (binomMonomial (m + 1 - i)) x 1 • F i x =
            cauchyIntegral x₀ (m + 1) g x := by
          rw [Finset.sum_range_succ, Nat.sub_self, fderiv_binomMonomial_zero, zero_smul, add_zero,
            cauchyIntegral_eq_binom_sum (Ioo_subset_Icc_self hx₀) hg m (Ioo_subset_Icc_self hx)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hsub_eq : m + 1 - i = (m - i) + 1 :=
            Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
          rw [hsub_eq, fderiv_binomMonomial_succ, smul_eq_mul]
        rw [hdiag, zero_add, hrem]
      exact (hsum.congr_ae hu_ae).congr_ae_deriv hdu_ae

/-- For every `g` integrable on `(a, b)` and `x₀ ∈ (a, b)`, `iteratedIntegral x₀ k g` agrees
with the single-integral Cauchy formula `cauchyIntegral x₀ k g` at every `x ∈ [a, b]`
(and everywhere for `k = 0, 1`). -/
theorem iteratedIntegral_eq_cauchyIntegral {a b x₀ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo a b) volume) :
    ∀ (k : ℕ), ∀ x ∈ Set.Icc a b, iteratedIntegral x₀ k g x = cauchyIntegral x₀ k g x
  | 0, _, _ => rfl
  | m + 1, x, hx => by
      have ih := iteratedIntegral_eq_cauchyIntegral hab hx₀ hg m
      have h1 : HasWeakLineDerivOn volume (intervalOpen a b)
          (iteratedIntegral x₀ (m + 1) g) (cauchyIntegral x₀ m g) 1 := by
        refine (hasWeakLineDerivOn_iteratedIntegral hx₀ hg m).congr_ae_deriv ?_
        rw [coe_intervalOpen]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ih t (Ioo_subset_Icc_self ht)
      have h2 := hasWeakLineDerivOn_cauchyIntegral hx₀ hg m
      have hdiff : HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
          (iteratedIntegral x₀ (m + 1) g - cauchyIntegral x₀ (m + 1) g) 0 1 := by
        rw [← intervalOpen_eq]
        simpa only [sub_self] using h1.sub h2
      obtain ⟨c, hc⟩ := hdiff.exists_ae_eq_const
      have hcont_diff : ContinuousOn
          (iteratedIntegral x₀ (m + 1) g - cauchyIntegral x₀ (m + 1) g) (Set.Icc a b) :=
        (continuousOn_iteratedIntegral (Ioo_subset_Icc_self hx₀) hg m).sub
          (continuousOn_cauchyIntegral (Ioo_subset_Icc_self hx₀) hg m)
      have heqOn : Set.EqOn
          (iteratedIntegral x₀ (m + 1) g - cauchyIntegral x₀ (m + 1) g)
          (fun _ : ℝ ↦ c) (Set.Icc a b) :=
        (Measure.eqOn_open_of_ae_eq hc isOpen_Ioo
          (hcont_diff.mono Ioo_subset_Icc_self) continuousOn_const).of_subset_closure
          hcont_diff continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
      have hc0 : c = 0 := by
        simpa using (heqOn (Ioo_subset_Icc_self hx₀)).symm
      have hxx := heqOn hx
      rwa [Pi.sub_apply, hc0, sub_eq_zero] at hxx

private lemma integrableOn_lp_real_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (g : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    IntegrableOn (g : ℝ → ℝ) (Set.Ioo a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (intervalOpen a b : Set ℝ)) :=
    ⟨by simp [coe_intervalOpen, Real.volume_Ioo]⟩
  simpa [IntegrableOn, coe_intervalOpen] using (Lp.memLp g).integrable Fact.out

private lemma realWeakDerivLp_ae_eq_cauchyIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) {k : ℕ}
    (g : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ)))
    (u : Wkp volume (intervalOpen a b) p k)
    (hu : (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] cauchyIntegral x₀ k g) :
    ∀ (j : ℕ) (hj : j ≤ k),
      (realWeakDerivLp j hj u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
        cauchyIntegral x₀ (k - j) g
  | 0, hj => by simpa only [realWeakDerivLp_zero, Nat.sub_zero] using hu
  | j + 1, hj => by
      have hiff : ∀ P : ℝ → Prop,
          (∀ᵐ x ∂volume.restrict (intervalOpen a b : Set ℝ), P x) ↔
            (∀ᵐ x ∂volume.restrict (Set.Ioo a b), P x) := fun P ↦ by rw [coe_intervalOpen]
      have ih := realWeakDerivLp_ae_eq_cauchyIntegral hx₀ g u hu j (Nat.le_of_succ_le hj)
      have h1 : HasWeakLineDerivOn volume (intervalOpen a b)
          (cauchyIntegral x₀ (k - j) g) (realWeakDerivLp (j + 1) hj u) 1 :=
        (realWeakDerivLp_hasWeakLineDerivOn j hj u).congr_ae ((hiff _).mpr ih)
      have hsub_eq : k - j = (k - (j + 1)) + 1 := by omega
      have h2 : HasWeakLineDerivOn volume (intervalOpen a b)
          (cauchyIntegral x₀ (k - j) g) (cauchyIntegral x₀ (k - (j + 1)) g) 1 := by
        rw [hsub_eq]
        exact hasWeakLineDerivOn_cauchyIntegral hx₀ (integrableOn_lp_real_Ioo g) (k - (j + 1))
      exact (hiff _).mp (h1.ae_eq h2)

/-- If `u : Wkp volume (intervalOpen a b) p k` represents `cauchyIntegral x₀ k g` for
`g ∈ L^p(a, b)`, then for every `j < k` the continuous representative of its `j`-th weak
derivative on `[a, b]` agrees everywhere on `[a, b]` with `cauchyIntegral x₀ (k - j) g`. -/
theorem iteratedIntegral_derivs_of_cauchy {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b) {k : ℕ}
    (g : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ)))
    (u : Wkp volume (intervalOpen a b) p k)
    (hu : (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] cauchyIntegral x₀ k g)
    (j : ℕ) (hj : j < k) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    realContRep j hj u x = cauchyIntegral x₀ (k - j) g x := by
  have hae := realWeakDerivLp_ae_eq_cauchyIntegral hx₀ g u hu j hj.le
  have hsub_eq : k - j = (k - j - 1) + 1 := by omega
  have hcont : ContinuousOn (cauchyIntegral x₀ (k - j) g) (Set.Icc a b) := by
    rw [hsub_eq]
    exact continuousOn_cauchyIntegral (Ioo_subset_Icc_self hx₀)
      (integrableOn_lp_real_Ioo g) (k - j - 1)
  exact (eqOn_Icc_realContRep hab j hj u hcont hae hx).symm

/-- Existence of a `W^{k,p}(a, b)` element realizing the Cauchy remainder `cauchyIntegral x₀ k g`,
with vanishing base-point evaluations `< k`, `k`-th weak derivative `g`, and continuous
lower-order weak derivatives `cauchyIntegral x₀ (k - j) g` on `[a, b]`. -/
theorem exists_wkp_cauchyIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b) (k : ℕ)
    (g : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    ∃ u : Wkp volume (intervalOpen a b) p k,
      (∀ (j : ℕ) (hj : j < k), realDerivAt x₀ j hj u = 0) ∧
      realWeakDerivLp k le_rfl u = g ∧
      (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] cauchyIntegral x₀ k g ∧
      ∀ (j : ℕ) (hj : j < k), ∀ x ∈ Set.Icc a b,
        realContRep j hj u x = cauchyIntegral x₀ (k - j) g x := by
  obtain ⟨u, hpts, htop, hae_iter⟩ := exists_wkp_iteratedIntegral hab hx₀ k g
  have hae : (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] cauchyIntegral x₀ k g := by
    filter_upwards [hae_iter, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, iteratedIntegral_eq_cauchyIntegral hab hx₀ (integrableOn_lp_real_Ioo g) k x
      (Ioo_subset_Icc_self hmem)]
  exact ⟨u, hpts, htop, hae, fun j hj x hx ↦ iteratedIntegral_derivs_of_cauchy hab hx₀ g u hae
    j hj hx⟩

private lemma wkp_value_ae_eq_taylorPoly_add_cauchyIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b x₀ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b) {k : ℕ}
    (u : Wkp volume (intervalOpen a b) p k) :
    (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ taylorPoly x₀ (fun j : Fin k ↦ realDerivAt x₀ j.1 j.2 u) x +
        cauchyIntegral x₀ k (realWeakDerivLp k le_rfl u) x := by
  let c : Fin k → ℝ := fun j ↦ realDerivAt x₀ j.1 j.2 u
  let g : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ)) := realWeakDerivLp k le_rfl u
  obtain ⟨u_poly, hpoly_pts, hpoly_top, hpoly_ae⟩ :=
    exists_wkp_taylorPoly (p := p) hab (Ioo_subset_Icc_self hx₀) k c
  obtain ⟨u_int, hint_pts, hint_top, hint_ae⟩ :=
    exists_wkp_iteratedIntegral (p := p) hab hx₀ k g
  have hu_eq : u = u_poly + u_int := by
    refine eq_of_realDerivAt_eq_of_realWeakDerivLp_eq hab (Ioo_subset_Icc_self hx₀)
      (fun j hj ↦ ?_) ?_
    · rw [realDerivAt_add hab (Ioo_subset_Icc_self hx₀), hpoly_pts j hj, hint_pts j hj, add_zero]
    · rw [realWeakDerivLp_add, hpoly_top, hint_top, zero_add]
  have hval_add : (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      (Wkp.value k u_poly : ℝ → ℝ) + (Wkp.value k u_int : ℝ → ℝ) := by
    have hμ : volume.restrict (intervalOpen a b : Set ℝ) = volume.restrict (Set.Ioo a b) := by
      rw [coe_intervalOpen]
    rw [hu_eq, Wkp.value_add, ← hμ]
    exact Lp.coeFn_add _ _
  filter_upwards [hval_add, hpoly_ae, hint_ae, ae_restrict_mem measurableSet_Ioo]
    with x h1 h2 h3 hx
  rw [h1, Pi.add_apply, h2, h3,
    iteratedIntegral_eq_cauchyIntegral hab hx₀ (integrableOn_lp_real_Ioo g) k x
      (Ioo_subset_Icc_self hx)]

/-- Complex Cauchy single-integral operator `R_k g` for `g : ℝ → ℂ`: for `k = 0`, `g`, and for
`k = m + 1`, `x ↦ (1 / m! : ℂ) * ∫ t in x₀..x, ((x - t : ℝ) : ℂ) ^ m * g t`. -/
noncomputable def complexCauchyIntegral (x₀ : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, g => g
  | m + 1, g => fun x ↦ (1 / (Nat.factorial m : ℂ)) * ∫ t in x₀..x, ((x - t : ℝ) : ℂ) ^ m * g t

@[simp]
theorem complexCauchyIntegral_zero (x₀ : ℝ) (g : ℝ → ℂ) : complexCauchyIntegral x₀ 0 g = g := by
  unfold complexCauchyIntegral
  rfl

@[simp]
theorem complexCauchyIntegral_succ (x₀ : ℝ) (m : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    complexCauchyIntegral x₀ (m + 1) g x =
      (1 / (Nat.factorial m : ℂ)) * ∫ t in x₀..x, ((x - t : ℝ) : ℂ) ^ m * g t := by
  unfold complexCauchyIntegral
  rfl

theorem complexCauchyIntegral_succ_self (x₀ : ℝ) (m : ℕ) (g : ℝ → ℂ) :
    complexCauchyIntegral x₀ (m + 1) g x₀ = 0 := by
  simp

private lemma cauchyIntegral_congr_ae_Ioo {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {g₁ g₂ : ℝ → ℝ} (hae : g₁ =ᵐ[volume.restrict (Set.Ioo a b)] g₂) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    cauchyIntegral x₀ (m + 1) g₁ x = cauchyIntegral x₀ (m + 1) g₂ x := by
  have hae_Icc : g₁ =ᵐ[volume.restrict (Set.Icc a b)] g₂ :=
    (ae_restrict_iff' measurableSet_Icc).mpr <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae,
        Ioo_ae_eq_Icc (a := a) (b := b)] with t ht hmem ht_icc
      exact ht (hmem.mpr ht_icc)
  have hae_uIoc : (fun t ↦ (x - t) ^ m * g₁ t) =ᵐ[volume.restrict (uIoc x₀ x)]
      fun t ↦ (x - t) ^ m * g₂ t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₀ hx)) hae_Icc] with t ht
    rw [ht]
  rw [cauchyIntegral_succ, cauchyIntegral_succ,
    intervalIntegral.integral_congr_ae_restrict hae_uIoc]

private lemma complexCauchyIntegral_succ_eq_mk {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ioo a b) volume) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    complexCauchyIntegral x₀ (m + 1) g x =
      ⟨cauchyIntegral x₀ (m + 1) (fun t ↦ (g t).re) x,
        cauchyIntegral x₀ (m + 1) (fun t ↦ (g t).im) x⟩ := by
  have hterm_int : IntervalIntegrable (fun t ↦ ((x - t : ℝ) : ℂ) ^ m * g t) volume x₀ x := by
    have hsmul : IntegrableOn (fun t ↦ (x - t) ^ m • g t) (Set.Ioo a b) volume :=
      integrableOn_smul_of_continuousOn_Icc ((continuousOn_const.sub continuousOn_id).pow m) hg
    have heq : (fun t ↦ ((x - t : ℝ) : ℂ) ^ m * g t) = fun t ↦ (x - t) ^ m • g t := by
      ext t
      rw [← Complex.ofReal_pow, Complex.real_smul]
    rw [heq]
    exact intervalIntegrable_of_integrableOn_Ioo hx₀ hx hsmul
  have hcast : (1 / (Nat.factorial m : ℂ)) = ((1 / (Nat.factorial m : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  apply Complex.ext
  · have hcomm := Complex.reCLM.intervalIntegral_comp_comm hterm_int
    rw [complexCauchyIntegral_succ, hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change (1 / (Nat.factorial m : ℝ)) * Complex.reCLM (∫ t in x₀..x, _) = _
    rw [← hcomm, cauchyIntegral_succ]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change ((((x - t : ℝ) : ℂ) ^ m * g t)).re = (x - t) ^ m * (g t).re
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · have hcomm := Complex.imCLM.intervalIntegral_comp_comm hterm_int
    rw [complexCauchyIntegral_succ, hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    change (1 / (Nat.factorial m : ℝ)) * Complex.imCLM (∫ t in x₀..x, _) = _
    rw [← hcomm, cauchyIntegral_succ]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change ((((x - t : ℝ) : ℂ) ^ m * g t)).im = (x - t) ^ m * (g t).im
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]

/-- Every `f : AnchoredSobolev k p hab hx₀` satisfies the complex Taylor and Cauchy integral
representation `f(x) = ∑_{j < k} f^{(j)}(x₀) (x - x₀)^j / j! + R_k(f^{(k)})(x)` almost
everywhere on `(a, b)`. -/
theorem AnchoredSobolev.value_ae_eq_taylor_add_cauchyIntegral
    {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ} {hab : a < b} {hx₀ : x₀ ∈ Set.Ioo a b}
    (f : AnchoredSobolev k p hab hx₀) :
    (f.value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun x ↦ ∑ j : Fin k, f.derivAt j * (((x - x₀) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
        complexCauchyIntegral x₀ k (f.topDeriv : ℝ → ℂ) x := by
  have hμ : volume.restrict (intervalOpen a b : Set ℝ) = volume.restrict (Set.Ioo a b) := by
    rw [coe_intervalOpen]
  have htop_ae : (f.topDeriv : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t ↦ ⟨realWeakDerivLp k le_rfl f.re t, realWeakDerivLp k le_rfl f.im t⟩ := by
    rw [← hμ, AnchoredSobolev.topDeriv_def]
    filter_upwards [Lp.coeFn_add (Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.re))
        (Complex.I • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)),
      Lp.coeFn_ofRealLI (𝕜 := ℂ) (realWeakDerivLp k le_rfl f.re),
      Lp.coeFn_smul Complex.I (Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)),
      Lp.coeFn_ofRealLI (𝕜 := ℂ) (realWeakDerivLp k le_rfl f.im)] with t ha hre hs him
    rw [ha, Pi.add_apply, hre, hs, Pi.smul_apply, him, smul_eq_mul]
    apply Complex.ext <;> simp
  cases k with
  | zero =>
      filter_upwards [f.coeFn_value, htop_ae] with x hval htop
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, complexCauchyIntegral_zero]
      rw [hval, htop]
      simp [realWeakDerivLp_zero]
  | succ m =>
      have hre_val := wkp_value_ae_eq_taylorPoly_add_cauchyIntegral hab hx₀ f.re
      have him_val := wkp_value_ae_eq_taylorPoly_add_cauchyIntegral hab hx₀ f.im
      have htop_int : IntegrableOn (f.topDeriv : ℝ → ℂ) (Set.Ioo a b) volume := by
        have hfin : IsFiniteMeasure (volume.restrict (intervalOpen a b : Set ℝ)) :=
          ⟨by simp [coe_intervalOpen, Real.volume_Ioo]⟩
        simpa [IntegrableOn, coe_intervalOpen] using (Lp.memLp f.topDeriv).integrable Fact.out
      have hre_top_ae : (fun t ↦ (f.topDeriv t).re) =ᵐ[volume.restrict (Set.Ioo a b)]
          realWeakDerivLp (m + 1) le_rfl f.re := by
        filter_upwards [htop_ae] with t ht using congrArg Complex.re ht
      have him_top_ae : (fun t ↦ (f.topDeriv t).im) =ᵐ[volume.restrict (Set.Ioo a b)]
          realWeakDerivLp (m + 1) le_rfl f.im := by
        filter_upwards [htop_ae] with t ht using congrArg Complex.im ht
      filter_upwards [f.coeFn_value, hre_val, him_val, ae_restrict_mem measurableSet_Ioo]
        with x hval hre him hx
      rw [hval, complexCauchyIntegral_succ_eq_mk (Ioo_subset_Icc_self hx₀) htop_int m
        (Ioo_subset_Icc_self hx),
        cauchyIntegral_congr_ae_Ioo (Ioo_subset_Icc_self hx₀) hre_top_ae m (Ioo_subset_Icc_self hx),
        cauchyIntegral_congr_ae_Ioo (Ioo_subset_Icc_self hx₀) him_top_ae m (Ioo_subset_Icc_self hx)]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, AnchoredSobolev.derivAt_re]
        rw [hre, taylorPoly_apply]
      · simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, AnchoredSobolev.derivAt_im]
        rw [him, taylorPoly_apply]

end CauchyRepresentation

section PositiveTingley

/-- Positive-sphere variant of Tingley's problem for a pair of partially ordered normed spaces
`E` and `F` over `𝕜`: every surjective isometry `T : positiveUnitSphere E → positiveUnitSphere F`
extends to a surjective `𝕜`-linear isometry `Φ : E ≃ₗᵢ[𝕜] F`. -/
def PositiveTingleyProblem (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [PartialOrder F] : Prop :=
  ∀ T : NormedSpace.positiveUnitSphere E → NormedSpace.positiveUnitSphere F,
    Function.Surjective T → Isometry T →
    ∃ Φ : E ≃ₗᵢ[𝕜] F, ∀ x : NormedSpace.positiveUnitSphere E, Φ x.1 = (T x).1

theorem positiveTingleyProblem_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [PartialOrder F] :
    PositiveTingleyProblem 𝕜 E F =
      ∀ T : NormedSpace.positiveUnitSphere E → NormedSpace.positiveUnitSphere F,
        Function.Surjective T → Isometry T →
        ∃ Φ : E ≃ₗᵢ[𝕜] F, ∀ x : NormedSpace.positiveUnitSphere E, Φ x.1 = (T x).1 := by
  unfold PositiveTingleyProblem
  rfl

@[simp]
theorem positiveTingleyProblem_iff (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [PartialOrder F] :
    PositiveTingleyProblem 𝕜 E F ↔
      ∀ T : NormedSpace.positiveUnitSphere E → NormedSpace.positiveUnitSphere F,
        Function.Surjective T → Isometry T →
        ∃ Φ : E ≃ₗᵢ[𝕜] F, ∀ x : NormedSpace.positiveUnitSphere E, Φ x.1 = (T x).1 := by
  unfold PositiveTingleyProblem
  rfl

end PositiveTingley

end Papers.arxiv_2607_27646
