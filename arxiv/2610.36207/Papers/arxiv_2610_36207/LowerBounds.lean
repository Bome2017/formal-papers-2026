/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.WTTripleTransforms

/-!
# Analytic Lower Bounds on WT-Triples

Formalization of the analytic lower bounds on WT-triples from Section `\label{sec:lowerbounds}` of
`main.tex` (`arXiv:2610.36207`):

* General test-function lower bound `2 * μ - ν - σ ≤ α + β`.
* Universal lower bound `1 / 2 < α * β` and `√2 < 2 * √(α * β)`, proved for every WT-triple using
  automatic continuity of `E[w * t]` for square-integrable compactly supported witnesses.
* Sharpness-attained lower bounds `3 ≤ (α + 2 * υ) * β` and `2 ≤ (α + υ) * β`, both attained by
  `(1, 1, 1)`.

## Main declarations

* `Papers.arxiv_2610_36207.wtTriple_sum_ge_of_lowerBound`: general test-function lower bound
  `2 * μ - ν - σ ≤ α + β`.
* `Papers.arxiv_2610_36207.IsWTTriple.one_half_lt_mul`: universal strict bound
  `1 / 2 < α * β` and `Real.sqrt 2 < 2 * Real.sqrt (α * β)`.
* `Papers.arxiv_2610_36207.IsWTTriple.three_le_add_two_mul_mul`,
  `Papers.arxiv_2610_36207.IsWTTriple.two_le_add_mul`,
  `Papers.arxiv_2610_36207.isWTTriple_delta_bounds_tight`: tight bounds
  `3 ≤ (α + 2 * υ) * β` and `2 ≤ (α + υ) * β`.

## Source correspondence

Corresponds to Section `\label{sec:lowerbounds}` (`\label{thm:lower bound}`, the unnamed
`α * β > 1 / 2` theorem, and `\label{thm:Delta lb}`) of `main.tex`
(`arXiv:2610.36207`).

## Formalization Notes

* In `\label{thm:lower bound}`, the proof assumes `f ≥ 0` and writes
  `E[⟨f, t * w⟩] ≥ ⟨f, 1_{(0,σ)}⟩`, which tacitly requires either `supp(f) ⊆ [0, σ]` or
  `E[w * t] ≥ 0` outside `(0, σ)`. Restricting `f` to `f₀ = (Set.Ioo 0 σ).indicator f` gives
  `0 ≤ f₀ ≤ f` (hence `0 ≤ f₀ * ~f₀ ≤ f * ~f` and `E[‖f₀ * ~w‖₂²] ≤ E[‖f * ~w‖₂²]`) while
  vanishing outside `(0, σ)`, establishing the theorem verbatim without extra support or sign
  hypotheses.
* For `IsWTTriple.one_half_lt_mul` and `\label{thm:Delta lb}`, square-integrability and compact
  support of `w i, t i` give continuity of `E[w * t]` automatically, and normalized symmetric box
  mollifiers replace formal Dirac deltas directly.
-/

@[expose] public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set
open scoped Topology

section PrivateHelpers

private lemma ae_notMem_singleton (a : ℝ) : ∀ᵐ y ∂volume, y ≠ a :=
  ae_iff.mpr (by convert (Set.toFinite ({a} : Set ℝ)).measure_zero volume using 2; ext y; simp)

private lemma integrable_mul_realConv_of_sq_integrable {f g h : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) (hh_meas : AEStronglyMeasurable h volume)
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (hh2 : Integrable (fun x ↦ h x ^ 2)) :
    Integrable (fun x ↦ f x * Real.realConv g h x) :=
  integrable_mul_of_integrable_of_bdd hf
    (continuous_realConv_of_sq_integrable hg_meas hh_meas hg2 hh2).aestronglyMeasurable
    ⟨√(∫ x : ℝ, g x ^ 2) * √(∫ x : ℝ, h x ^ 2), abs_realConv_le_sqrt hg_meas hh_meas hg2 hh2⟩

private lemma integrable_mul_expected_realConv_w_t {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t t' : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ p w t)
    (ht'_meas : ∀ i, AEStronglyMeasurable (t' i) volume)
    (ht'_sq : ∀ i, Integrable (fun x ↦ t' i x ^ 2)) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun y : ℝ ↦ f y * ∑ i : Fin K, p i * Real.realConv (w i) (t' i) y) := by
  have hsum : (fun y : ℝ ↦ f y * ∑ i : Fin K, p i * Real.realConv (w i) (t' i) y) =
      fun y : ℝ ↦ ∑ i : Fin K, p i * (f y * Real.realConv (w i) (t' i) y) := by
    ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_mul_realConv_of_sq_integrable hf (hw.w_meas i) (ht'_meas i)
      (hw.w_sq_int i) (ht'_sq i)).const_mul (p i)

private lemma integrable_mul_expected_realConv_w_tilde_w {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ p w t)
    {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun x : ℝ ↦ g x * ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x) := by
  have hsum : (fun x : ℝ ↦ g x * ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x) =
      fun x : ℝ ↦ ∑ i : Fin K, p i * (g x * Real.realConv (w i) (tilde (w i)) x) := by
    ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hmeas : AEStronglyMeasurable (Real.realConv (w i) (tilde (w i))) volume :=
    (continuous_realConv_of_sq_integrable (hw.w_meas i)
      (aestronglyMeasurable_tilde_iff.mpr (hw.w_meas i)) (hw.w_sq_int i)
      (by simp_rw [tilde_apply]; exact (hw.w_sq_int i).comp_neg)).aestronglyMeasurable
  exact (integrable_mul_of_integrable_of_bdd hg hmeas
    ⟨∫ y : ℝ, w i y ^ 2, abs_realConv_tilde_le (hw.w_meas i) (hw.w_sq_int i)⟩).const_mul (p i)

private lemma expected_realConv_tilde_mul_eq {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t t' : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ p w t)
    (ht'_meas : ∀ i, AEStronglyMeasurable (t' i) volume) (ht'_int : ∀ i, Integrable (t' i))
    (ht'_sq : ∀ i, Integrable (fun x ↦ t' i x ^ 2))
    {f : ℝ → ℝ} (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2)) :
    ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x =
      ∫ y : ℝ, f y * ∑ i : Fin K, p i * Real.realConv (w i) (t' i) y := by
  have hadj (i : Fin K) : ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x =
      ∫ y : ℝ, f y * Real.realConv (w i) (t' i) y := by
    rw [integral_realConv_tilde_mul_of_sq_integrable hf.aestronglyMeasurable (hw.w_meas i)
      hf2 (hw.w_sq_int i) (ht'_int i), Real.realConv_comm]
  have hint (i : Fin K) : Integrable (fun y : ℝ ↦ p i * (f y * Real.realConv (w i) (t' i) y)) :=
    (integrable_mul_realConv_of_sq_integrable hf (hw.w_meas i) (ht'_meas i)
      (hw.w_sq_int i) (ht'_sq i)).const_mul (p i)
  have hsum : (fun y : ℝ ↦ f y * ∑ i : Fin K, p i * Real.realConv (w i) (t' i) y) =
      fun y : ℝ ↦ ∑ i : Fin K, p i * (f y * Real.realConv (w i) (t' i) y) := by
    ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hadj i]

private lemma expected_realConv_tilde_sq_eq {υ α β σ : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ p w t)
    {f : ℝ → ℝ} (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2)) :
    ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 =
      ∫ x : ℝ, Real.realConv f (tilde f) x *
        ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x := by
  have hsq (i : Fin K) : ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 =
      ∫ x : ℝ, Real.realConv f (tilde f) x * Real.realConv (w i) (tilde (w i)) x :=
    integral_realConv_tilde_sq_eq_of_sq_integrable hf hf2 (hw.integrable_w i) (hw.w_sq_int i)
  have hff_int : Integrable (Real.realConv f (tilde f)) :=
    Real.integrable_realConv hf (integrable_tilde hf)
  have hint (i : Fin K) : Integrable
      (fun x : ℝ ↦ p i * (Real.realConv f (tilde f) x * Real.realConv (w i) (tilde (w i)) x)) :=
    (integrable_mul_of_integrable_of_bdd hff_int
      (continuous_realConv_of_sq_integrable (hw.w_meas i)
        (aestronglyMeasurable_tilde_iff.mpr (hw.w_meas i)) (hw.w_sq_int i)
        (by simp_rw [tilde_apply]; exact (hw.w_sq_int i).comp_neg)).aestronglyMeasurable
      ⟨∫ y : ℝ, w i y ^ 2, abs_realConv_tilde_le (hw.w_meas i) (hw.w_sq_int i)⟩).const_mul (p i)
  have hsum : (fun x : ℝ ↦ Real.realConv f (tilde f) x *
      ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x) =
      fun x : ℝ ↦ ∑ i : Fin K, p i *
        (Real.realConv f (tilde f) x * Real.realConv (w i) (tilde (w i)) x) := by
    ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hsq i]

private lemma csb_expected_realConv_le {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i)
    {w t' : Fin K → ℝ → ℝ}
    (hw_meas : ∀ i, AEStronglyMeasurable (w i) volume) (hw_int : ∀ i, Integrable (w i))
    (hw_sq : ∀ i, Integrable (fun x ↦ w i x ^ 2))
    (ht'_meas : ∀ i, AEStronglyMeasurable (t' i) volume)
    (ht'_sq : ∀ i, Integrable (fun x ↦ t' i x ^ 2))
    {f : ℝ → ℝ} (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2)) :
    (∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x) ^ 2 ≤
      (∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) *
        (∑ i : Fin K, p i * ∫ x : ℝ, t' i x ^ 2) := by
  let a : Fin K → ℝ := fun i ↦ √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2)
  let b : Fin K → ℝ := fun i ↦ √(∫ x : ℝ, t' i x ^ 2)
  have ha_sq (i : Fin K) : a i ^ 2 = ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb_sq (i : Fin K) : b i ^ 2 = ∫ x : ℝ, t' i x ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hterm (i : Fin K) :
      |∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x| ≤ a i * b i := by
    have hwt_meas : AEStronglyMeasurable (tilde (w i)) volume :=
      aestronglyMeasurable_tilde_iff.mpr (hw_meas i)
    have hwt_sq : Integrable (fun x ↦ tilde (w i) x ^ 2) := by
      simp_rw [tilde_apply]; exact (hw_sq i).comp_neg
    have hfw_meas : AEStronglyMeasurable (Real.realConv f (tilde (w i))) volume :=
      (continuous_realConv_of_sq_integrable hf.aestronglyMeasurable hwt_meas hf2
        hwt_sq).aestronglyMeasurable
    have hfw_sq : Integrable (fun x ↦ Real.realConv f (tilde (w i)) x ^ 2) :=
      integrable_sq_of_integrable_of_bdd (Real.integrable_realConv hf (integrable_tilde (hw_int i)))
        ⟨√(∫ x : ℝ, f x ^ 2) * √(∫ x : ℝ, w i x ^ 2),
          abs_realConv_tilde_le_sqrt hf.aestronglyMeasurable (hw_meas i) hf2 (hw_sq i)⟩
    have hcs := sq_integral_mul_le hfw_meas (ht'_meas i) hfw_sq (ht'_sq i)
    rw [← ha_sq i, ← hb_sq i, ← mul_pow] at hcs
    exact abs_le.mpr (abs_le_of_sq_le_sq' hcs
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have habs_le : |∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x| ≤
      ∑ i : Fin K, p i * a i * b i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hp i), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hterm i) (hp i)
  have hsq_le : (∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x) ^ 2 ≤
      (∑ i : Fin K, p i * a i * b i) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hdisc := sq_sum_mul_mul_le (Finset.univ : Finset (Fin K)) (fun i _ ↦ hp i) (a := a) (b := b)
  simpa only [ha_sq, hb_sq] using hsq_le.trans hdisc

end PrivateHelpers

section LowerBoundTheorem

/-- General test-function lower bound on `α + β`: for any WT-triple witness `(σ; p, w, t)` and any
nonnegative integrable and square-integrable `f : ℝ → ℝ` with `μ ≤ ∫_{(0, σ)} f` and
`∫ (f * ~W)^2 ≤ ν + ∫ W^2` for all unit-mass square-integrable windows `W` supported in `[0, υ]`,
one has `2 * μ - ν - σ ≤ α + β`. -/
theorem wtTriple_sum_ge_of_lowerBound {υ α β σ μ ν : ℝ} {K : ℕ} {p : Fin K → ℝ}
    {w t : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ p w t)
    {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Integrable f)
    (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hμ : μ ≤ ∫ x : ℝ, f x * (Set.Ioo 0 σ).indicator (1 : ℝ → ℝ) x)
    (hν : ∀ W : ℝ → ℝ, AEStronglyMeasurable W volume → Integrable (fun x ↦ W x ^ 2) →
      (∀ x, x ∉ Set.Icc 0 υ → W x = 0) → ∫ x : ℝ, W x = 1 →
      ∫ x : ℝ, Real.realConv f (tilde W) x ^ 2 ≤ ν + ∫ x : ℝ, W x ^ 2) :
    2 * μ - ν - σ ≤ α + β := by
  let f₀ : ℝ → ℝ := (Set.Ioo 0 σ).indicator f
  have hf₀_nonneg (x : ℝ) : 0 ≤ f₀ x := Set.indicator_nonneg (fun y _ ↦ hf_nonneg y) x
  have hf₀_le (x : ℝ) : f₀ x ≤ f x := by
    by_cases hx : x ∈ Set.Ioo 0 σ <;> simp [f₀, hx, hf_nonneg x]
  have hf₀_eq_mul : f₀ = fun x : ℝ ↦ f x * (Set.Ioo 0 σ).indicator (1 : ℝ → ℝ) x := by
    ext x; by_cases hx : x ∈ Set.Ioo 0 σ <;> simp [f₀, hx]
  have hf₀ : Integrable f₀ := hf.indicator measurableSet_Ioo
  have hf₀2 : Integrable (fun x ↦ f₀ x ^ 2) := by
    have hsq : (fun x : ℝ ↦ f₀ x ^ 2) = (Set.Ioo 0 σ).indicator (fun x ↦ f x ^ 2) := by
      ext x; by_cases hx : x ∈ Set.Ioo 0 σ <;> simp [f₀, hx]
    rw [hsq]; exact hf2.indicator measurableSet_Ioo
  have hM_nonneg : 0 ≤ ∫ x : ℝ, f₀ x := integral_nonneg hf₀_nonneg
  have hμ_le_M : μ ≤ ∫ x : ℝ, f₀ x := by rwa [hf₀_eq_mul]
  have hconv_mono (x : ℝ) : Real.realConv f₀ (tilde f₀) x ≤ Real.realConv f (tilde f) x := by
    rw [Real.realConv_def, Real.realConv_def]
    have h0_int : Integrable (fun y : ℝ ↦ f₀ y * tilde f₀ (x - y)) :=
      integrable_mul_of_sq_integrable hf₀.aestronglyMeasurable
        ((aestronglyMeasurable_tilde_iff.mpr hf₀.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
        hf₀2 (by simp_rw [tilde_apply]; exact (hf₀2.comp_neg).comp_sub_left x)
    have hf_int : Integrable (fun y : ℝ ↦ f y * tilde f (x - y)) :=
      integrable_mul_of_sq_integrable hf.aestronglyMeasurable
        ((aestronglyMeasurable_tilde_iff.mpr hf.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
        hf2 (by simp_rw [tilde_apply]; exact (hf2.comp_neg).comp_sub_left x)
    exact integral_mono h0_int hf_int fun y ↦
      mul_le_mul (hf₀_le y) (by simpa [tilde_apply] using hf₀_le (y - x))
        (tilde_nonneg hf₀_nonneg (x - y)) (hf_nonneg y)
  have hRHS : ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f₀ (tilde (w i)) x ^ 2 ≤ ν + β := by
    rw [expected_realConv_tilde_sq_eq hw hf₀ hf₀2]
    calc ∫ x : ℝ, Real.realConv f₀ (tilde f₀) x *
            ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x
        ≤ ∫ x : ℝ, Real.realConv f (tilde f) x *
            ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x :=
          integral_mono
            (integrable_mul_expected_realConv_w_tilde_w hw
              (Real.integrable_realConv hf₀ (integrable_tilde hf₀)))
            (integrable_mul_expected_realConv_w_tilde_w hw
              (Real.integrable_realConv hf (integrable_tilde hf))) fun x ↦
            mul_le_mul_of_nonneg_right (hconv_mono x) (hw.expected_ww_nonneg x)
      _ = ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 :=
          (expected_realConv_tilde_sq_eq hw hf hf2).symm
      _ ≤ ∑ i : Fin K, p i * (ν + ∫ x : ℝ, w i x ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (hν (w i) (hw.w_meas i) (hw.w_sq_int i) (fun _ ↦ hw.w_supp i) (hw.w_int1 i))
            (hw.p_nonneg i)
      _ = ν + ∑ i : Fin K, p i * ∫ x : ℝ, w i x ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_p_eq_one, one_mul]
      _ ≤ ν + β := by linarith [hw.sum_w_sq_le]
  have hLHS : ∫ x : ℝ, f₀ x ≤
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f₀ (tilde (w i)) x * t i x := by
    rw [expected_realConv_tilde_mul_eq hw hw.t_meas hw.integrable_t hw.t_sq_int hf₀ hf₀2]
    refine integral_mono hf₀ (integrable_mul_expected_realConv_w_t hw hw.t_meas hw.t_sq_int hf₀)
      fun y ↦ ?_
    by_cases hy : y ∈ Set.Ioo 0 σ
    · exact le_mul_of_one_le_right (hf₀_nonneg y) (hw.one_le_expected_wt hy)
    · simp [f₀, hy]
  have hCSB := csb_expected_realConv_le hw.p_nonneg hw.w_meas hw.integrable_w hw.w_sq_int
    hw.t_meas hw.t_sq_int hf₀ hf₀2
  have hM_sq : (∫ x : ℝ, f₀ x) ^ 2 ≤ (ν + β) * (σ + α) := by
    have h1 := pow_le_pow_left₀ hM_nonneg hLHS 2
    have h0_rhs : 0 ≤ ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f₀ (tilde (w i)) x ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h0_t : 0 ≤ ∑ i : Fin K, p i * ∫ x : ℝ, t i x ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)
    exact h1.trans (hCSB.trans (mul_le_mul hRHS hw.sum_t_sq_le h0_t (h0_rhs.trans hRHS)))
  have hsa : 0 < σ + α := add_pos hw.pos_sigma hw.pos_alpha
  have hnb : 0 ≤ ν + β := by
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos hlt hsa, sq_nonneg (∫ x : ℝ, f₀ x)]
  nlinarith [sq_nonneg ((ν + β) - (σ + α)),
    sq_nonneg ((ν + β + (σ + α)) - 2 * ∫ x : ℝ, f₀ x), hM_nonneg, hnb, hsa]

end LowerBoundTheorem

section BoxMollifierLowerBounds

private lemma abs_boxMollifier_le {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |boxMollifier η x| ≤ (2 * η)⁻¹ := by
  rw [boxMollifier_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  refine mul_le_of_le_one_right (inv_nonneg.mpr (by linarith)) ?_
  by_cases hx : x ∈ Set.Ioo (-η) η <;> simp [hx]

private lemma integrable_boxMollifier_sq {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ boxMollifier η x ^ 2) :=
  integrable_sq_of_integrable_of_bdd (integrable_boxMollifier η) ⟨(2 * η)⁻¹, abs_boxMollifier_le hη⟩

private lemma realConv_add_tilde_add {u v : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu2 : Integrable (fun x ↦ u x ^ 2)) (hv2 : Integrable (fun x ↦ v x ^ 2))
    (hsum2 : Integrable (fun x ↦ (u x + v x) ^ 2)) (x : ℝ) :
    Real.realConv (fun y ↦ u y + v y) (tilde (fun y ↦ u y + v y)) x =
      (Real.realConv u (tilde u) x + Real.realConv u (tilde v) x) +
        (Real.realConv v (tilde u) x + Real.realConv v (tilde v) x) := by
  have hut : AEStronglyMeasurable (tilde u) volume := aestronglyMeasurable_tilde_iff.mpr hu_meas
  have hvt : AEStronglyMeasurable (tilde v) volume := aestronglyMeasurable_tilde_iff.mpr hv_meas
  have hut2 : Integrable (fun y ↦ tilde u y ^ 2) := by simp_rw [tilde_apply]; exact hu2.comp_neg
  have hvt2 : Integrable (fun y ↦ tilde v y ^ 2) := by simp_rw [tilde_apply]; exact hv2.comp_neg
  have hst2 : Integrable (fun y ↦ tilde (fun z ↦ u z + v z) y ^ 2) := by
    simp_rw [tilde_apply]; exact hsum2.comp_neg
  rw [realConv_add_left_of_sq_integrable hu_meas hv_meas
      (aestronglyMeasurable_tilde_iff.mpr
        (show AEStronglyMeasurable (fun y ↦ u y + v y) volume from hu_meas.add hv_meas))
      hu2 hv2 hst2 x,
    show tilde (fun y ↦ u y + v y) = fun y ↦ tilde u y + tilde v y from rfl,
    realConv_add_right_of_sq_integrable hu_meas hut hvt hu2 hut2 hvt2 x,
    realConv_add_right_of_sq_integrable hv_meas hut hvt hv2 hut2 hvt2 x]

private lemma realConv_smul_left (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    Real.realConv (fun y ↦ c * f y) g x = c * Real.realConv f g x := by
  rw [Real.realConv_def, Real.realConv_def, ← integral_const_mul]; congr 1; ext y; ring

private lemma realConv_smul_right (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    Real.realConv f (fun y ↦ c * g y) x = c * Real.realConv f g x := by
  rw [Real.realConv_comm, realConv_smul_left, Real.realConv_comm]

private lemma realConv_boxMollifier_tilde_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 ≤ Real.realConv (boxMollifier η) (tilde (boxMollifier η)) x := by
  rw [Real.realConv_def]
  exact integral_nonneg fun y ↦ mul_nonneg (boxMollifier_nonneg hη y)
    (tilde_nonneg (boxMollifier_nonneg hη) (x - y))

private lemma integral_realConv_boxMollifier_tilde_self {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, Real.realConv (boxMollifier η) (tilde (boxMollifier η)) x = 1 := by
  rw [integral_realConv_self_tilde (integrable_boxMollifier η), integral_boxMollifier hη, one_pow]

private lemma realConv_boxMollifier_sub_tilde_self (η a x : ℝ) :
    Real.realConv (fun y ↦ boxMollifier η (y - a)) (tilde (fun y ↦ boxMollifier η (y - a))) x =
      Real.realConv (boxMollifier η) (tilde (boxMollifier η)) x := by
  rw [Real.realConv_def, Real.realConv_def,
    ← integral_add_right_eq_self (fun y : ℝ ↦ boxMollifier η (y - a) *
      tilde (fun z ↦ boxMollifier η (z - a)) (x - y)) a]
  congr 1; ext y; simp only [tilde_apply, add_sub_cancel_right]; congr 2; ring

private lemma realConv_boxMollifier_sub_tilde_eq_zero {υ η a b x : ℝ}
    (hx : |x| ≤ υ) (hsep : υ + 2 * η ≤ |a - b|) :
    Real.realConv (fun y ↦ boxMollifier η (y - a))
      (tilde (fun y ↦ boxMollifier η (y - b))) x = 0 := by
  rw [Real.realConv_def]
  have hzero : (fun y : ℝ ↦ boxMollifier η (y - a) *
      tilde (fun z ↦ boxMollifier η (z - b)) (x - y)) = fun _ ↦ 0 := by
    ext y
    by_cases hya : |y - a| < η
    · have hyb : η ≤ |y - x - b| := by
        have htri : |a - b| ≤ |a - y| + |y - x - b| + |x| := by
          calc |a - b| = |(a - y) + (y - x - b) + x| := by ring_nf
            _ ≤ |(a - y) + (y - x - b)| + |x| := abs_add_le _ _
            _ ≤ |a - y| + |y - x - b| + |x| := by gcongr; exact abs_add_le _ _
        rw [abs_sub_comm a y] at htri; linarith
      rw [tilde_apply, show -(x - y) - b = y - x - b by ring,
        boxMollifier_eq_zero_of_le hyb, mul_zero]
    · simp [boxMollifier_eq_zero_of_le (le_of_not_gt hya)]
  rw [hzero, integral_zero]

private lemma realConv_boxMollifier_pair_sum_stepIndicator {υ η x : ℝ}
    (hη0 : 0 < η) (hηυ : 2 * η < υ) (hx : x ∈ Set.Icc (-υ) υ) :
    Real.realConv (fun y ↦ boxMollifier η y + boxMollifier η (y - 2 * υ))
      (tilde (stepIndicator 0 (2 * υ))) x = 1 := by
  let g : ℝ → ℝ := stepIndicator 0 (2 * υ)
  let m₁ : ℝ → ℝ := boxMollifier η
  let m₂ : ℝ → ℝ := fun y ↦ boxMollifier η (y - 2 * υ)
  have hm₁ : Integrable m₁ := integrable_boxMollifier η
  have hm₂ : Integrable m₂ := hm₁.comp_sub_right (2 * υ)
  have hg2 : Integrable (fun y ↦ g y ^ 2) := by
    rw [show (fun y ↦ g y ^ 2) = g from funext fun y ↦ stepIndicator_sq 0 (2 * υ) y]
    exact integrable_stepIndicator 0 (2 * υ)
  rw [realConv_add_left_of_sq_integrable hm₁.aestronglyMeasurable hm₂.aestronglyMeasurable
    (aestronglyMeasurable_tilde_iff.mpr (measurable_stepIndicator 0 (2 * υ)).aestronglyMeasurable)
    (integrable_boxMollifier_sq hη0) ((integrable_boxMollifier_sq hη0).comp_sub_right (2 * υ))
    (by simp_rw [tilde_apply]; exact hg2.comp_neg)]
  have hshift : Real.realConv m₂ (tilde g) x = ∫ y : ℝ, m₁ y * g (y + 2 * υ - x) := by
    rw [Real.realConv_def,
      ← integral_add_right_eq_self (fun y : ℝ ↦ m₂ y * tilde g (x - y)) (2 * υ)]
    congr 1; ext y; dsimp only [m₁, m₂]; simp only [tilde_apply, add_sub_cancel_right]
    congr 2; ring
  have h1 : Real.realConv m₁ (tilde g) x = ∫ y : ℝ, m₁ y * g (y - x) := by
    rw [Real.realConv_def]; congr 1; ext y; simp [tilde_apply]
  have hi1 : Integrable (fun y : ℝ ↦ m₁ y * g (y - x)) :=
    integrable_mul_of_integrable_of_bdd hm₁
      ((measurable_stepIndicator 0 (2 * υ)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume x).quasiMeasurePreserving)
      ⟨1, fun _ ↦ by dsimp only [g]; exact abs_stepIndicator_le_one 0 (2 * υ) _⟩
  have hi2 : Integrable (fun y : ℝ ↦ m₁ y * g (y + 2 * υ - x)) :=
    integrable_mul_of_integrable_of_bdd hm₁
      (((measurable_stepIndicator 0 (2 * υ)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (2 * υ - x)).quasiMeasurePreserving).congr
        (ae_of_all _ fun y ↦ by
          dsimp only [g, Function.comp_def]; rw [show y + (2 * υ - x) = y + 2 * υ - x by ring]))
      ⟨1, fun _ ↦ by dsimp only [g]; exact abs_stepIndicator_le_one 0 (2 * υ) _⟩
  rw [h1, hshift, ← integral_add hi1 hi2]
  have hfun : (fun y : ℝ ↦ m₁ y * g (y - x) + m₁ y * g (y + 2 * υ - x)) = m₁ := by
    ext y; dsimp only [g]
    by_cases hy : |y| < η
    · have hy_abs := abs_lt.mp hy
      rcases le_or_gt 0 (y - x) with hge | hlt
      · rw [stepIndicator_of_mem ⟨hge, by linarith [hy_abs.2, hx.1]⟩,
          stepIndicator_of_notMem fun hm ↦ by linarith [hm.2]]; ring
      · rw [stepIndicator_of_notMem fun hm ↦ by linarith [hm.1],
          stepIndicator_of_mem ⟨by linarith [hy_abs.1, hx.2], by linarith⟩]; ring
    · simp [boxMollifier_eq_zero_of_le (le_of_not_gt hy), m₁]
  rw [hfun, integral_boxMollifier hη0]

private noncomputable def intervalPlusEndpointMollifier (υ α η : ℝ) (y : ℝ) : ℝ :=
  stepIndicator 0 (2 * υ) y + α * (boxMollifier η y + boxMollifier η (y - 2 * υ))

private lemma integrable_intervalPlusEndpointMollifier (υ α η : ℝ) :
    Integrable (intervalPlusEndpointMollifier υ α η) :=
  (integrable_stepIndicator 0 (2 * υ)).add
    (((integrable_boxMollifier η).add
      ((integrable_boxMollifier η).comp_sub_right (2 * υ))).const_mul α)

private lemma integrable_sq_intervalPlusEndpointMollifier (υ α : ℝ) {η : ℝ} (hη0 : 0 < η) :
    Integrable (fun y : ℝ ↦ intervalPlusEndpointMollifier υ α η y ^ 2) := by
  refine integrable_sq_of_integrable_of_bdd (integrable_intervalPlusEndpointMollifier υ α η)
    ⟨1 + |α| * (2 * (2 * η)⁻¹), fun y ↦ ?_⟩
  dsimp only [intervalPlusEndpointMollifier]
  calc |stepIndicator 0 (2 * υ) y + α * (boxMollifier η y + boxMollifier η (y - 2 * υ))|
      ≤ |stepIndicator 0 (2 * υ) y| + |α * (boxMollifier η y + boxMollifier η (y - 2 * υ))| :=
        abs_add_le _ _
    _ ≤ 1 + |α| * ((2 * η)⁻¹ + (2 * η)⁻¹) := by
        refine add_le_add (abs_stepIndicator_le_one 0 (2 * υ) y) ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
          (add_le_add (abs_boxMollifier_le hη0 _) (abs_boxMollifier_le hη0 _))) (abs_nonneg _)
    _ = 1 + |α| * (2 * (2 * η)⁻¹) := by ring

private lemma one_half_lt_mul_rhs {υ α β η : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ α β (2 * υ) p w t) (hη0 : 0 < η) (hηυ : 2 * η < υ) :
    ∑ i : Fin K, p i * ∫ x : ℝ,
      Real.realConv (intervalPlusEndpointMollifier υ α η) (tilde (w i)) x ^ 2 ≤
        2 * υ + 2 * α + 2 * α ^ 2 * β := by
  have hυ := hw.pos_upsilon
  let g : ℝ → ℝ := stepIndicator 0 (2 * υ)
  let m₁ : ℝ → ℝ := boxMollifier η
  let m₂ : ℝ → ℝ := fun y ↦ boxMollifier η (y - 2 * υ)
  let m : ℝ → ℝ := fun y ↦ m₁ y + m₂ y
  let fη : ℝ → ℝ := intervalPlusEndpointMollifier υ α η
  let Eww : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x
  have hg_int : Integrable g := integrable_stepIndicator 0 (2 * υ)
  have hg_sq : Integrable (fun x ↦ g x ^ 2) := by
    rw [show (fun x ↦ g x ^ 2) = g from funext fun x ↦ stepIndicator_sq 0 (2 * υ) x]; exact hg_int
  have hm₁_int : Integrable m₁ := integrable_boxMollifier η
  have hm₂_int : Integrable m₂ := hm₁_int.comp_sub_right (2 * υ)
  have hm_int : Integrable m := hm₁_int.add hm₂_int
  have hm₁_sq : Integrable (fun y ↦ m₁ y ^ 2) := integrable_boxMollifier_sq hη0
  have hm₂_sq : Integrable (fun y ↦ m₂ y ^ 2) := hm₁_sq.comp_sub_right (2 * υ)
  have hm_sq : Integrable (fun y ↦ m y ^ 2) :=
    integrable_sq_of_integrable_of_bdd hm_int ⟨2 * (2 * η)⁻¹, fun y ↦
      (abs_add_le _ _).trans ((add_le_add (abs_boxMollifier_le hη0 y)
        (abs_boxMollifier_le hη0 (y - 2 * υ))).trans_eq (by ring))⟩
  have hfη_int : Integrable fη := integrable_intervalPlusEndpointMollifier υ α η
  have hfη_sq : Integrable (fun y ↦ fη y ^ 2) :=
    integrable_sq_intervalPlusEndpointMollifier υ α hη0
  have hfη_tilde_le (x : ℝ) (hx : x ∈ Set.Icc (-υ) υ) :
      Real.realConv fη (tilde fη) x ≤
        2 * υ + 2 * α + 2 * α ^ 2 * Real.realConv m₁ (tilde m₁) x := by
    have hgm_eq : Real.realConv g (tilde m) x = 1 := by
      have hsym : Real.realConv g (tilde m) x = Real.realConv m (tilde g) (-x) := by
        rw [Real.realConv_def, Real.realConv_def,
          ← integral_add_right_eq_self (fun y : ℝ ↦ g y * tilde m (x - y)) x]
        congr 1; ext y; simp only [tilde_apply]
        rw [show -(x - (y + x)) = y by ring, show -(-x - y) = y + x by ring, mul_comm]
      rw [hsym]
      exact realConv_boxMollifier_pair_sum_stepIndicator hη0 hηυ
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmg_eq : Real.realConv m (tilde g) x = 1 :=
      realConv_boxMollifier_pair_sum_stepIndicator hη0 hηυ hx
    have hmm_eq : Real.realConv m (tilde m) x = 2 * Real.realConv m₁ (tilde m₁) x := by
      have hx_abs : |x| ≤ υ := abs_le.mpr hx
      have h12 : Real.realConv m₁ (tilde m₂) x = 0 := by
        simpa [m₁, m₂] using realConv_boxMollifier_sub_tilde_eq_zero hx_abs
          (η := η) (a := 0) (b := 2 * υ) (by rw [abs_of_nonpos (by linarith)]; linarith)
      have h21 : Real.realConv m₂ (tilde m₁) x = 0 := by
        simpa [m₁, m₂] using realConv_boxMollifier_sub_tilde_eq_zero hx_abs
          (η := η) (a := 2 * υ) (b := 0) (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [realConv_add_tilde_add hm₁_int.aestronglyMeasurable hm₂_int.aestronglyMeasurable
          hm₁_sq hm₂_sq hm_sq x, h12, h21, realConv_boxMollifier_sub_tilde_self η (2 * υ) x]; ring
    have hgg_le : Real.realConv g (tilde g) x ≤ 2 * υ := by
      rw [show g = stepIndicator 0 (2 * υ) from rfl,
        realConv_stepIndicator_tilde_self (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (tent_le_one _)
    have hm_smul_sq : Integrable (fun y ↦ (α * m y) ^ 2) := by
      simpa [mul_pow] using hm_sq.const_mul (α ^ 2)
    have hdec := realConv_add_tilde_add hg_int.aestronglyMeasurable
      (hm_int.const_mul α).aestronglyMeasurable hg_sq hm_smul_sq hfη_sq x
    have h_tf : tilde (fun y ↦ α * m y) = fun y ↦ α * tilde m y := rfl
    rw [show (fun y ↦ g y + α * m y) = fη from rfl, h_tf] at hdec
    simp only [realConv_smul_left, realConv_smul_right] at hdec
    rw [hdec, hgm_eq, hmg_eq, hmm_eq]; linarith
  rw [expected_realConv_tilde_sq_eq hw hfη_int hfη_sq]
  have hEww_int : Integrable Eww := integrable_finsetSum Finset.univ fun i _ ↦
    (Real.integrable_realConv (hw.integrable_w i)
      (integrable_tilde (hw.integrable_w i))).const_mul (p i)
  have hm1_Eww_int : Integrable (fun x : ℝ ↦ Real.realConv m₁ (tilde m₁) x * Eww x) :=
    integrable_mul_expected_realConv_w_tilde_w hw
      (Real.integrable_realConv hm₁_int (integrable_tilde hm₁_int))
  have hfη_Eww_int : Integrable (fun x : ℝ ↦ Real.realConv fη (tilde fη) x * Eww x) :=
    integrable_mul_expected_realConv_w_tilde_w hw
      (Real.integrable_realConv hfη_int (integrable_tilde hfη_int))
  have hdom : ∫ x : ℝ, Real.realConv fη (tilde fη) x * Eww x ≤
      ∫ x : ℝ, (2 * υ + 2 * α) * Eww x +
        2 * α ^ 2 * (Real.realConv m₁ (tilde m₁) x * Eww x) := by
    refine integral_mono hfη_Eww_int ((hEww_int.const_mul (2 * υ + 2 * α)).add
      (hm1_Eww_int.const_mul (2 * α ^ 2))) fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc (-υ) υ
    · exact (mul_le_mul_of_nonneg_right (hfη_tilde_le x hx)
        (hw.expected_ww_nonneg x)).trans_eq (by ring)
    · have hE0 : Eww x = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [hw.realConv_w_tilde_w_eq_zero_of_notMem i hx, mul_zero]
      simp [Eww, hE0]
  have hm1_Eww_le : ∫ x : ℝ, Real.realConv m₁ (tilde m₁) x * Eww x ≤ β := by
    calc ∫ x : ℝ, Real.realConv m₁ (tilde m₁) x * Eww x
        ≤ ∫ x : ℝ, Real.realConv m₁ (tilde m₁) x * β :=
          integral_mono hm1_Eww_int
            ((Real.integrable_realConv hm₁_int (integrable_tilde hm₁_int)).mul_const β) fun x ↦
            mul_le_mul_of_nonneg_left (hw.expected_realConv_w_tilde_w_le x)
              (realConv_boxMollifier_tilde_nonneg hη0 x)
      _ = β := by rw [integral_mul_const, integral_realConv_boxMollifier_tilde_self hη0, one_mul]
  calc ∫ x : ℝ, Real.realConv fη (tilde fη) x * Eww x
      ≤ (2 * υ + 2 * α) * (∫ x : ℝ, Eww x) +
          2 * α ^ 2 * ∫ x : ℝ, Real.realConv m₁ (tilde m₁) x * Eww x :=
        hdom.trans_eq (by
          rw [integral_add (hEww_int.const_mul _) (hm1_Eww_int.const_mul _),
            integral_const_mul, integral_const_mul])
    _ ≤ (2 * υ + 2 * α) * 1 + 2 * α ^ 2 * β := by
        rw [hw.integral_expected_realConv_w_tilde_w]; gcongr
    _ = 2 * υ + 2 * α + 2 * α ^ 2 * β := by ring

private lemma one_half_lt_mul_lhs {υ α β η : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ α β (2 * υ) p w t) (hη0 : 0 < η) :
    2 * υ + α * (∫ y : ℝ, boxMollifier η y * ∑ i : Fin K, p i * Real.realConv (w i) (t i) y) +
        α * (∫ y : ℝ,
          boxMollifier η (y - 2 * υ) * ∑ i : Fin K, p i * Real.realConv (w i) (t i) y) ≤
      ∑ i : Fin K, p i * ∫ x : ℝ,
        Real.realConv (intervalPlusEndpointMollifier υ α η) (tilde (w i)) x * t i x := by
  have hυ := hw.pos_upsilon
  let g : ℝ → ℝ := stepIndicator 0 (2 * υ)
  let m₁ : ℝ → ℝ := boxMollifier η
  let m₂ : ℝ → ℝ := fun y ↦ boxMollifier η (y - 2 * υ)
  let Ewt : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) x
  have hg_int : Integrable g := integrable_stepIndicator 0 (2 * υ)
  have hm₁_int : Integrable m₁ := integrable_boxMollifier η
  have hm₂_int : Integrable m₂ := hm₁_int.comp_sub_right (2 * υ)
  rw [expected_realConv_tilde_mul_eq hw hw.t_meas hw.integrable_t hw.t_sq_int
    (integrable_intervalPlusEndpointMollifier υ α η)
    (integrable_sq_intervalPlusEndpointMollifier υ α hη0)]
  have h1 := integrable_mul_expected_realConv_w_t hw hw.t_meas hw.t_sq_int hg_int
  have h2 := integrable_mul_expected_realConv_w_t hw hw.t_meas hw.t_sq_int hm₁_int
  have h3 := integrable_mul_expected_realConv_w_t hw hw.t_meas hw.t_sq_int hm₂_int
  have hg_le : 2 * υ ≤ ∫ y : ℝ, g y * Ewt y := by
    rw [show 2 * υ = ∫ y : ℝ, g y by
      rw [show g = stepIndicator 0 (2 * υ) from rfl, integral_stepIndicator, sub_zero,
        max_eq_right (by linarith)]]
    refine integral_mono hg_int h1 fun y ↦ ?_
    dsimp only [g]
    by_cases hy : y ∈ Set.Ico 0 (2 * υ)
    · rw [stepIndicator_of_mem hy, one_mul]
      exact hw.one_le_expected_realConv_w_t_Icc ⟨hy.1, hy.2.le⟩
    · rw [stepIndicator_of_notMem hy, zero_mul]
  calc 2 * υ + α * (∫ y : ℝ, m₁ y * Ewt y) + α * (∫ y : ℝ, m₂ y * Ewt y)
      ≤ (∫ y : ℝ, g y * Ewt y) + α * (∫ y : ℝ, m₁ y * Ewt y) + α * (∫ y : ℝ, m₂ y * Ewt y) := by
        linarith
    _ = (∫ y : ℝ, g y * Ewt y + α * (m₁ y * Ewt y)) + ∫ y : ℝ, α * (m₂ y * Ewt y) := by
        rw [integral_add h1 (h2.const_mul α), integral_const_mul, integral_const_mul]
    _ = ∫ y : ℝ, (g y * Ewt y + α * (m₁ y * Ewt y)) + α * (m₂ y * Ewt y) :=
        (integral_add (h1.add (h2.const_mul α)) (h3.const_mul α)).symm
    _ = ∫ y : ℝ, intervalPlusEndpointMollifier υ α η y * Ewt y := by
        congr 1; ext y; dsimp only [intervalPlusEndpointMollifier, g, m₁, m₂]; ring

/-- Universal strict lower bound: every WT-triple `(υ, α, β)` satisfies `1 / 2 < α * β` and
`Real.sqrt 2 < 2 * Real.sqrt (α * β)`. -/
theorem IsWTTriple.one_half_lt_mul {υ α β : ℝ} (h : IsWTTriple υ α β) :
    1 / 2 < α * β ∧ Real.sqrt 2 < 2 * Real.sqrt (α * β) := by
  have hυ := h.pos_upsilon
  have hα := h.pos_alpha
  have hβ := h.pos_beta
  obtain ⟨K, p, w, t, hw⟩ := h.exists_witness_of_two_mul_le le_rfl
  let Ewt : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) x
  have hEwt_cont : Continuous Ewt := hw.continuous_expected_realConv_w_t
  let L : ℝ → ℝ := fun η ↦
    2 * υ + α * (∫ y : ℝ, boxMollifier η y * Ewt y) +
      α * (∫ y : ℝ, boxMollifier η (y - 2 * υ) * Ewt y)
  have htend_L : Tendsto L (𝓝[>] 0) (𝓝 (2 * υ + α * Ewt 0 + α * Ewt (2 * υ))) := by
    have h_eq : L = fun η : ℝ ↦
        2 * υ + α * (∫ y : ℝ, boxMollifier η (y - 0) * Ewt y) +
          α * (∫ y : ℝ, boxMollifier η (y - 2 * υ) * Ewt y) := by ext η; simp [L]
    rw [h_eq]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_integral_boxMollifier_sub_mul hEwt_cont 0))).add
      (tendsto_const_nhds.mul (tendsto_integral_boxMollifier_sub_mul hEwt_cont (2 * υ)))
  have hE0 : 1 ≤ Ewt 0 := hw.one_le_expected_realConv_w_t_Icc ⟨le_rfl, by linarith⟩
  have hE2 : 1 ≤ Ewt (2 * υ) := hw.one_le_expected_realConv_w_t_Icc ⟨by linarith, le_rfl⟩
  have hevent_sq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      L η ^ 2 ≤ (2 * υ + 2 * α + 2 * α ^ 2 * β) * (2 * υ + α) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < υ / 2),
      htend_L.eventually (le_mem_nhds (by nlinarith : 0 < 2 * υ + α * Ewt 0 + α * Ewt (2 * υ)))]
      with η hη hL0
    have hη0 : 0 < η := hη.1
    have hCSB := csb_expected_realConv_le hw.p_nonneg hw.w_meas hw.integrable_w hw.w_sq_int
      hw.t_meas hw.t_sq_int (integrable_intervalPlusEndpointMollifier υ α η)
      (integrable_sq_intervalPlusEndpointMollifier υ α hη0)
    have hRHS := one_half_lt_mul_rhs hw hη0 (by linarith [hη.2])
    have h0_rhs : 0 ≤ ∑ i : Fin K, p i * ∫ x : ℝ,
        Real.realConv (intervalPlusEndpointMollifier υ α η) (tilde (w i)) x ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h0_t : 0 ≤ ∑ i : Fin K, p i * ∫ x : ℝ, t i x ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)
    exact (pow_le_pow_left₀ hL0 (one_half_lt_mul_lhs hw hη0) 2).trans
      (hCSB.trans (mul_le_mul hRHS hw.sum_t_sq_le h0_t (h0_rhs.trans hRHS)))
  have h2va : (2 * υ + 2 * α) ^ 2 ≤ (2 * υ + 2 * α + 2 * α ^ 2 * β) * (2 * υ + α) :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith :
      2 * υ + 2 * α ≤ 2 * υ + α * Ewt 0 + α * Ewt (2 * υ)) 2).trans
      (le_of_tendsto (htend_L.pow 2) hevent_sq)
  have hgap : (α + υ) / (α + 2 * υ) ≤ α * β := by
    rw [div_le_iff₀ (by linarith)]
    exact le_of_mul_le_mul_left (by nlinarith : 2 * α * (α + υ) ≤ 2 * α * (α * β * (α + 2 * υ)))
      (by linarith)
  have h1 : 1 / 2 < α * β :=
    ((div_lt_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)).trans_le hgap
  refine ⟨h1, ?_⟩
  calc Real.sqrt 2 < Real.sqrt (2 ^ 2 * (α * β)) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    _ = 2 * Real.sqrt (α * β) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end BoxMollifierLowerBounds

section DeltaLowerBounds

private noncomputable def sumBoxMollifier {N : ℕ} (η : ℝ) (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, boxMollifier η (x - a j)

private lemma integrable_sumBoxMollifier {N : ℕ} (η : ℝ) (a : Fin N → ℝ) :
    Integrable (sumBoxMollifier η a) :=
  integrable_finsetSum Finset.univ fun j _ ↦ (integrable_boxMollifier η).comp_sub_right (a j)

private lemma integrable_sq_sumBoxMollifier {N : ℕ} {η : ℝ} (hη : 0 < η) (a : Fin N → ℝ) :
    Integrable (fun x : ℝ ↦ sumBoxMollifier η a x ^ 2) := by
  refine integrable_sq_of_integrable_of_bdd (integrable_sumBoxMollifier η a)
    ⟨(N : ℝ) * (2 * η)⁻¹, fun x ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  calc ∑ j : Fin N, |boxMollifier η (x - a j)|
      ≤ ∑ _j : Fin N, (2 * η)⁻¹ := Finset.sum_le_sum fun j _ ↦ abs_boxMollifier_le hη (x - a j)
    _ = (N : ℝ) * (2 * η)⁻¹ := by simp

private lemma realConv_sumBoxMollifier_tilde_self_eq {N : ℕ} {υ η : ℝ} (hη : 0 < η)
    (a : Fin N → ℝ) (hsep : ∀ j k : Fin N, j ≠ k → υ + 2 * η ≤ |a j - a k|)
    {x : ℝ} (hx : |x| ≤ υ) :
    Real.realConv (sumBoxMollifier η a) (tilde (sumBoxMollifier η a)) x =
      (N : ℝ) * Real.realConv (boxMollifier η) (tilde (boxMollifier η)) x := by
  let m : Fin N → ℝ → ℝ := fun j y ↦ boxMollifier η (y - a j)
  have hm_int (j : Fin N) : Integrable (m j) := (integrable_boxMollifier η).comp_sub_right (a j)
  have hm_sq (j : Fin N) : Integrable (fun y ↦ m j y ^ 2) :=
    (integrable_boxMollifier_sq hη).comp_sub_right (a j)
  have hpair_int (j k : Fin N) : Integrable (fun y : ℝ ↦ m j y * tilde (m k) (x - y)) :=
    integrable_mul_of_sq_integrable (hm_int j).aestronglyMeasurable
      ((aestronglyMeasurable_tilde_iff.mpr
        (hm_int k).aestronglyMeasurable).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      (hm_sq j) (by simp_rw [tilde_apply]; exact ((hm_sq k).comp_neg).comp_sub_left x)
  have hexp : Real.realConv (sumBoxMollifier η a) (tilde (sumBoxMollifier η a)) x =
      ∑ j : Fin N, ∑ k : Fin N, Real.realConv (m j) (tilde (m k)) x := by
    rw [Real.realConv_def]
    have hfun : (fun y : ℝ ↦ sumBoxMollifier η a y * tilde (sumBoxMollifier η a) (x - y)) =
        fun y : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N, m j y * tilde (m k) (x - y) := by
      ext y; simp only [sumBoxMollifier, tilde_apply, m, Finset.sum_mul_sum]
    rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ
      fun k _ ↦ hpair_int j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hpair_int j k]; rfl
  rw [hexp]
  have hrow (j : Fin N) : ∑ k : Fin N, Real.realConv (m j) (tilde (m k)) x =
      Real.realConv (boxMollifier η) (tilde (boxMollifier η)) x := by
    rw [Finset.sum_eq_single j]
    · exact realConv_boxMollifier_sub_tilde_self η (a j) x
    · intro k _ hkj; exact realConv_boxMollifier_sub_tilde_eq_zero hx (hsep j k hkj.symm)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma expected_realConv_sumBoxMollifier_sq_le {υ α β σ₀ : ℝ} {K N : ℕ}
    {p : Fin K → ℝ} {w t₀ : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ₀ p w t₀)
    {η : ℝ} (hη : 0 < η) (a : Fin N → ℝ)
    (hsep : ∀ j k : Fin N, j ≠ k → υ + 2 * η ≤ |a j - a k|) :
    ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (sumBoxMollifier η a) (tilde (w i)) x ^ 2 ≤
      (N : ℝ) * β := by
  let f : ℝ → ℝ := sumBoxMollifier η a
  let Eww : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x
  have hf_int : Integrable f := integrable_sumBoxMollifier η a
  rw [expected_realConv_tilde_sq_eq hw hf_int (integrable_sq_sumBoxMollifier hη a)]
  have hf_Eww_int := integrable_mul_expected_realConv_w_tilde_w hw
    (Real.integrable_realConv hf_int (integrable_tilde hf_int))
  have hrhs_int := (Real.integrable_realConv (integrable_boxMollifier η)
    (integrable_tilde (integrable_boxMollifier η))).const_mul ((N : ℝ) * β)
  calc ∫ x : ℝ, Real.realConv f (tilde f) x * Eww x
      ≤ ∫ x : ℝ, ((N : ℝ) * β) * Real.realConv (boxMollifier η) (tilde (boxMollifier η)) x := by
          refine integral_mono hf_Eww_int hrhs_int fun x ↦ ?_
          by_cases hx : x ∈ Set.Icc (-υ) υ
          · rw [show f = sumBoxMollifier η a from rfl,
              realConv_sumBoxMollifier_tilde_self_eq hη a hsep (abs_le.mpr hx)]
            exact (mul_le_mul_of_nonneg_left (hw.expected_realConv_w_tilde_w_le x)
              (mul_nonneg (Nat.cast_nonneg N)
                (realConv_boxMollifier_tilde_nonneg hη x))).trans_eq (by ring)
          · have hE0 : Eww x = 0 := Finset.sum_eq_zero fun i _ ↦ by
              rw [hw.realConv_w_tilde_w_eq_zero_of_notMem i hx, mul_zero]
            rw [hE0, mul_zero]
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hw.pos_beta.le)
              (realConv_boxMollifier_tilde_nonneg hη x)
    _ = (N : ℝ) * β := by
          rw [integral_const_mul, integral_realConv_boxMollifier_tilde_self hη, mul_one]

private lemma sum_expected_conv_at_centers_sq_le {υ α β σ₀ B δ : ℝ} {K N : ℕ}
    {p : Fin K → ℝ} {w t₀ t' : Fin K → ℝ → ℝ} (hw : IsWTTripleWitness υ α β σ₀ p w t₀)
    (ht'_meas : ∀ i, AEStronglyMeasurable (t' i) volume)
    (ht'_int : ∀ i, Integrable (t' i)) (ht'_sq : ∀ i, Integrable (fun x ↦ t' i x ^ 2))
    (hsum_t' : ∑ i : Fin K, p i * ∫ x : ℝ, t' i x ^ 2 ≤ B)
    (hδ : 0 < δ) (a : Fin N → ℝ) (hsep : ∀ j k : Fin N, j ≠ k → υ + δ ≤ |a j - a k|) :
    (∑ j : Fin N, ∑ i : Fin K, p i * Real.realConv (w i) (t' i) (a j)) ^ 2 ≤ (N : ℝ) * β * B := by
  let Ewt' : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t' i) x
  have hEwt'_cont : Continuous Ewt' :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_realConv_of_sq_integrable (hw.w_meas i) (ht'_meas i) (hw.w_sq_int i) (ht'_sq i))
  have htend : Tendsto (fun η : ℝ ↦ ∑ j : Fin N, ∫ y : ℝ, boxMollifier η (y - a j) * Ewt' y)
      (𝓝[>] 0) (𝓝 (∑ j : Fin N, Ewt' (a j))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_integral_boxMollifier_sub_mul hEwt'_cont (a j)
  have hevent : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (∑ j : Fin N, ∫ y : ℝ, boxMollifier η (y - a j) * Ewt' y) ^ 2 ≤ (N : ℝ) * β * B := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with η hη
    have hη0 : 0 < η := hη.1
    have hsepη : ∀ j k : Fin N, j ≠ k → υ + 2 * η ≤ |a j - a k| := fun j k hjk ↦
      (by linarith [hη.2] : υ + 2 * η ≤ υ + δ).trans (hsep j k hjk)
    let f : ℝ → ℝ := sumBoxMollifier η a
    have hf_int : Integrable f := integrable_sumBoxMollifier η a
    have hf_sq : Integrable (fun y ↦ f y ^ 2) := integrable_sq_sumBoxMollifier hη0 a
    have hsum_int : ∑ j : Fin N, ∫ y : ℝ, boxMollifier η (y - a j) * Ewt' y =
        ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t' i x := by
      rw [expected_realConv_tilde_mul_eq hw ht'_meas ht'_int ht'_sq hf_int hf_sq]
      have hterm (j : Fin N) := integrable_mul_expected_realConv_w_t hw ht'_meas ht'_sq
        ((integrable_boxMollifier η).comp_sub_right (a j))
      have hsum_fn : (fun y : ℝ ↦ f y * Ewt' y) =
          fun y : ℝ ↦ ∑ j : Fin N, boxMollifier η (y - a j) * Ewt' y := by
        ext y; dsimp only [f, sumBoxMollifier]; rw [Finset.sum_mul]
      rw [hsum_fn, integral_finsetSum Finset.univ fun j _ ↦ hterm j]
    rw [hsum_int]
    have hCSB := csb_expected_realConv_le hw.p_nonneg hw.w_meas hw.integrable_w hw.w_sq_int
      ht'_meas ht'_sq hf_int hf_sq
    have hRHS := expected_realConv_sumBoxMollifier_sq_le hw hη0 a hsepη
    have h0_rhs : 0 ≤ ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h0_t : 0 ≤ ∑ i : Fin K, p i * ∫ x : ℝ, t' i x ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hCSB.trans (mul_le_mul hRHS hsum_t' h0_t (h0_rhs.trans hRHS))
  exact le_of_tendsto (htend.pow 2) hevent

private lemma tendsto_continuous_neg_nhdsGT {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun ε : ℝ ↦ g (-ε)) (𝓝[>] 0) (𝓝 (g 0)) := by
  have hc : Continuous (fun ε : ℝ ↦ g (-ε)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_continuous_const_add_nhdsGT {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ g (c + ε)) (𝓝[>] 0) (𝓝 (g c)) := by
  have hc : Continuous (fun ε : ℝ ↦ g (c + ε)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Lower bound `3 ≤ (α + 2 * υ) * β` for every WT-triple `(υ, α, β)`. -/
theorem IsWTTriple.three_le_add_two_mul_mul {υ α β : ℝ} (h : IsWTTriple υ α β) :
    3 ≤ (α + 2 * υ) * β := by
  have hυ := h.pos_upsilon
  obtain ⟨K, p, w, t, hw⟩ := h.exists_witness_of_two_mul_le le_rfl
  let Ewt : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) x
  have hEwt_cont : Continuous Ewt := hw.continuous_expected_realConv_w_t
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Ewt (-ε) + Ewt υ + Ewt (2 * υ + ε)) ^ 2 ≤ 3 * β * (2 * υ + α) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hυ)] with ε hε
    let a : Fin 3 → ℝ := ![-ε, υ, 2 * υ + ε]
    have hsep (j k : Fin 3) (hjk : j ≠ k) : υ + ε ≤ |a j - a k| := by
      rw [le_abs]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · right; change υ + ε ≤ -(-ε - υ); linarith [hε.1]
      · right; change υ + ε ≤ -(-ε - (2 * υ + ε)); linarith [hε.1]
      · left; change υ + ε ≤ υ - -ε; linarith [hε.1]
      · exact absurd rfl hjk
      · right; change υ + ε ≤ -(υ - (2 * υ + ε)); linarith [hε.1]
      · left; change υ + ε ≤ 2 * υ + ε - -ε; linarith [hε.1]
      · left; change υ + ε ≤ 2 * υ + ε - υ; linarith [hε.1]
      · exact absurd rfl hjk
    simpa [Fin.sum_univ_three, a, Ewt, add_assoc] using
      sum_expected_conv_at_centers_sq_le hw hw.t_meas hw.integrable_t hw.t_sq_int
        hw.sum_t_sq_le hε.1 a hsep
  have htend : Tendsto (fun ε : ℝ ↦ (Ewt (-ε) + Ewt υ + Ewt (2 * υ + ε)) ^ 2)
      (𝓝[>] 0) (𝓝 ((Ewt 0 + Ewt υ + Ewt (2 * υ)) ^ 2)) :=
    (((tendsto_continuous_neg_nhdsGT hEwt_cont).add tendsto_const_nhds).add
      (tendsto_continuous_const_add_nhdsGT hEwt_cont (2 * υ))).pow 2
  have hlim := le_of_tendsto htend hevent
  have h0 : 1 ≤ Ewt 0 := hw.one_le_expected_realConv_w_t_Icc ⟨le_rfl, by linarith⟩
  have h1 : 1 ≤ Ewt υ := hw.one_le_expected_realConv_w_t_Icc ⟨hυ.le, by linarith⟩
  have h2 : 1 ≤ Ewt (2 * υ) := hw.one_le_expected_realConv_w_t_Icc ⟨by linarith, le_rfl⟩
  nlinarith

private noncomputable def cutTable (υ : ℝ) (t : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then t x else t (x + υ)

private lemma cutTable_eq_indicators (υ : ℝ) (t : ℝ → ℝ) :
    cutTable υ t = fun x : ℝ ↦
      (Set.Iio (0 : ℝ)).indicator t x + (Set.Ici (0 : ℝ)).indicator (fun y ↦ t (y + υ)) x := by
  ext x; dsimp only [cutTable]; by_cases hx : x < 0
  · simp [hx, show x ∉ Set.Ici (0 : ℝ) from fun hm ↦ by linarith [Set.mem_Ici.mp hm]]
  · simp [hx, show x ∈ Set.Ici (0 : ℝ) from le_of_not_gt hx]

private lemma cutTable_sq_eq_indicators (υ : ℝ) (t : ℝ → ℝ) :
    (fun x : ℝ ↦ cutTable υ t x ^ 2) = fun x : ℝ ↦
      (Set.Iio (0 : ℝ)).indicator (fun y ↦ t y ^ 2) x +
        (Set.Ici (0 : ℝ)).indicator (fun y ↦ t (y + υ) ^ 2) x := by
  ext x; dsimp only [cutTable]; by_cases hx : x < 0
  · simp [hx, show x ∉ Set.Ici (0 : ℝ) from fun hm ↦ by linarith [Set.mem_Ici.mp hm]]
  · simp [hx, show x ∈ Set.Ici (0 : ℝ) from le_of_not_gt hx]

private lemma cutTable_sq_integral {υ α β : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ α β (2 * υ) p w t) (i : Fin K) :
    ∫ x : ℝ, cutTable υ (t i) x ^ 2 = (∫ x : ℝ, t i x ^ 2) - υ := by
  have hυ := hw.pos_upsilon
  let f1 : ℝ → ℝ := (Set.Iio (0 : ℝ)).indicator (fun y ↦ t i y ^ 2)
  let f2 : ℝ → ℝ := (Set.Ico (0 : ℝ) υ).indicator (fun y ↦ t i y ^ 2)
  let f3 : ℝ → ℝ := (Set.Ici υ).indicator (fun y ↦ t i y ^ 2)
  let g2 : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun y ↦ t i (y + υ) ^ 2)
  have hf1 : Integrable f1 := (hw.t_sq_int i).indicator measurableSet_Iio
  have hf2 : Integrable f2 := (hw.t_sq_int i).indicator measurableSet_Ico
  have hf3 : Integrable f3 := (hw.t_sq_int i).indicator measurableSet_Ici
  have hg2 : Integrable g2 := ((hw.t_sq_int i).comp_add_right υ).indicator measurableSet_Ici
  have hg2_eq : ∫ x : ℝ, g2 x = ∫ x : ℝ, f3 x := by
    rw [← integral_add_right_eq_self g2 (-υ)]
    congr 1; ext x; dsimp only [g2, f3]
    by_cases hx : x ∈ Set.Ici υ
    · simp [hx, show x + -υ ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici] at hx ⊢; linarith,
        add_assoc]
    · simp [hx, show x + -υ ∉ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici] at hx ⊢; linarith]
  have ht'_eq_int : ∫ x : ℝ, cutTable υ (t i) x ^ 2 = (∫ x : ℝ, f1 x) + ∫ x : ℝ, f3 x := by
    rw [cutTable_sq_eq_indicators υ (t i), integral_add hf1 hg2, hg2_eq]
  have ht_split : (fun x : ℝ ↦ t i x ^ 2) = fun x : ℝ ↦ (f1 x + f2 x) + f3 x := by
    ext x; dsimp only [f1, f2, f3]
    rcases lt_or_ge x 0 with hlt | hge
    · simp [hlt, show x ∉ Set.Ico 0 υ from fun hm ↦ by linarith [hm.1],
        show x ∉ Set.Ici υ from fun hm ↦ by linarith [Set.mem_Ici.mp hm]]
    · rcases lt_or_ge x υ with hltυ | hgeυ
      · simp [show x ∉ Set.Iio (0 : ℝ) from fun hm ↦ by linarith [Set.mem_Iio.mp hm],
          show x ∉ Set.Ici υ from fun hm ↦ by linarith [Set.mem_Ici.mp hm],
          show x ∈ Set.Ico 0 υ from ⟨hge, hltυ⟩]
      · simp [show x ∉ Set.Iio (0 : ℝ) from fun hm ↦ by linarith [Set.mem_Iio.mp hm],
          show x ∉ Set.Ico 0 υ from fun hm ↦ by linarith [hm.2], hgeυ]
  have hf2_eq : ∫ x : ℝ, f2 x = υ := by
    have hae : f2 =ᵐ[volume] stepIndicator 0 υ := by
      filter_upwards [ae_notMem_singleton (0 : ℝ)] with x hx0
      dsimp only [f2]
      by_cases hx : x ∈ Set.Ico 0 υ
      · rw [Set.indicator_of_mem hx, stepIndicator_of_mem hx,
          hw.t_flat i ⟨lt_of_le_of_ne hx.1 hx0.symm, by linarith [hx.2]⟩, one_pow]
      · rw [Set.indicator_of_notMem hx, stepIndicator_of_notMem hx]
    rw [integral_congr_ae hae, integral_stepIndicator, sub_zero, max_eq_right hυ.le]
  have h12 : Integrable (fun x : ℝ ↦ f1 x + f2 x) := hf1.add hf2
  have ht_eq_int : ∫ x : ℝ, t i x ^ 2 = (∫ x : ℝ, f1 x) + υ + ∫ x : ℝ, f3 x := by
    rw [ht_split, integral_add h12 hf3, integral_add hf1 hf2, hf2_eq]
  linarith

private lemma realConv_cutTable_add_one {υ α β : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ α β (2 * υ) p w t)
    (ht'_meas : ∀ i, AEStronglyMeasurable (cutTable υ (t i)) volume)
    (ht'_sq : ∀ i, Integrable (fun x ↦ cutTable υ (t i) x ^ 2))
    (i : Fin K) {x : ℝ} (hx : x ∈ Set.Ioo 0 υ) :
    Real.realConv (w i) (cutTable υ (t i)) x + 1 =
      Real.realConv (w i) (t i) x + Real.realConv (w i) (t i) (x + υ) := by
  have hi1 : Integrable (fun y : ℝ ↦ w i y * cutTable υ (t i) (x - y)) :=
    integrable_mul_of_sq_integrable (hw.w_meas i)
      ((ht'_meas i).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      (hw.w_sq_int i) ((ht'_sq i).comp_sub_left x)
  have hi2 : Integrable (fun y : ℝ ↦ w i y * t i (x - y)) :=
    integrable_mul_of_sq_integrable (hw.w_meas i)
      ((hw.t_meas i).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      (hw.w_sq_int i) ((hw.t_sq_int i).comp_sub_left x)
  have hi3 : Integrable (fun y : ℝ ↦ w i y * t i (x + υ - y)) :=
    integrable_mul_of_sq_integrable (hw.w_meas i)
      ((hw.t_meas i).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume (x + υ)).quasiMeasurePreserving)
      (hw.w_sq_int i) ((hw.t_sq_int i).comp_sub_left (x + υ))
  have hae : (fun y : ℝ ↦ w i y * cutTable υ (t i) (x - y) + w i y) =ᵐ[volume]
      fun y : ℝ ↦ w i y * t i (x - y) + w i y * t i (x + υ - y) := by
    filter_upwards [ae_notMem_singleton x] with y hyx
    by_cases hy : y ∈ Set.Icc 0 υ
    · rcases lt_or_gt_of_ne hyx with hy_lt | hy_gt
      · have hnot : ¬ (x - y < 0) := by linarith
        have hflat : t i (x - y) = 1 := hw.t_flat i ⟨by linarith, by linarith [hy.1, hx.2]⟩
        have hval : cutTable υ (t i) (x - y) = t i (x + υ - y) := by
          dsimp only [cutTable]; simp only [hnot, ↓reduceIte]; congr 1; ring
        rw [hval, hflat]; ring
      · have hlt : x - y < 0 := by linarith
        have hflat : t i (x + υ - y) = 1 := hw.t_flat i ⟨by linarith [hy.2, hx.1], by linarith⟩
        have hval : cutTable υ (t i) (x - y) = t i (x - y) := by
          dsimp only [cutTable]; simp only [hlt, ↓reduceIte]
        rw [hval, hflat]; ring
    · simp [hw.w_supp i hy]
  rw [Real.realConv_def, Real.realConv_def, Real.realConv_def, ← hw.w_int1 i,
    ← integral_add hi1 (hw.integrable_w i), integral_congr_ae hae, integral_add hi2 hi3]

/-- Lower bound `2 ≤ (α + υ) * β` for every WT-triple `(υ, α, β)`. -/
theorem IsWTTriple.two_le_add_mul {υ α β : ℝ} (h : IsWTTriple υ α β) :
    2 ≤ (α + υ) * β := by
  have hυ := h.pos_upsilon
  obtain ⟨K, p, w, t, hw⟩ := h.exists_witness_of_two_mul_le le_rfl
  let t' : Fin K → ℝ → ℝ := fun i ↦ cutTable υ (t i)
  have ht'_meas (i : Fin K) : AEStronglyMeasurable (t' i) volume := by
    dsimp only [t']; rw [cutTable_eq_indicators]
    exact ((hw.t_meas i).indicator measurableSet_Iio).add
      (((hw.t_meas i).comp_quasiMeasurePreserving
        (measurePreserving_add_right volume υ).quasiMeasurePreserving).indicator
        measurableSet_Ici)
  have ht'_sq (i : Fin K) : Integrable (fun x ↦ t' i x ^ 2) := by
    dsimp only [t']; rw [cutTable_sq_eq_indicators]
    exact ((hw.t_sq_int i).indicator measurableSet_Iio).add
      (((hw.t_sq_int i).comp_add_right υ).indicator measurableSet_Ici)
  have ht'_supp (i : Fin K) {x : ℝ} (hx : x ∉ Set.Icc (-υ) υ) : t' i x = 0 := by
    dsimp only [t', cutTable]
    by_cases hx0 : x < 0
    · simp only [hx0, ↓reduceIte]; exact hw.t_supp i fun hm ↦ hx ⟨hm.1, by linarith⟩
    · simp only [hx0, ↓reduceIte]; exact hw.t_supp i fun hm ↦ hx ⟨by linarith, by linarith [hm.2]⟩
  have ht'_int (i : Fin K) : Integrable (t' i) :=
    integrable_of_sq_integrable_of_support_Icc (ht'_meas i) (ht'_sq i) fun _ ↦ ht'_supp i
  have hsum_t' : ∑ i : Fin K, p i * ∫ x : ℝ, t' i x ^ 2 ≤ υ + α := by
    simp_rw [show ∀ i, ∫ x : ℝ, t' i x ^ 2 = (∫ x : ℝ, t i x ^ 2) - υ from
        fun i ↦ cutTable_sq_integral hw i,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_p_eq_one, one_mul]
    linarith [hw.sum_t_sq_le]
  let Ewt' : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t' i) x
  have hEwt'_cont : Continuous Ewt' :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_realConv_of_sq_integrable (hw.w_meas i) (ht'_meas i) (hw.w_sq_int i) (ht'_sq i))
  have hEwt'_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 υ) : 1 ≤ Ewt' x := by
    have hsum_add : Ewt' x + 1 =
        (∑ i : Fin K, p i * Real.realConv (w i) (t i) x) +
          ∑ i : Fin K, p i * Real.realConv (w i) (t i) (x + υ) := by
      calc Ewt' x + 1
          = ∑ i : Fin K, (p i * Real.realConv (w i) (t' i) x + p i) := by
              dsimp only [Ewt']; rw [Finset.sum_add_distrib, hw.sum_p_eq_one]
        _ = ∑ i : Fin K, p i * (Real.realConv (w i) (t' i) x + 1) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin K,
              (p i * Real.realConv (w i) (t i) x + p i * Real.realConv (w i) (t i) (x + υ)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [realConv_cutTable_add_one hw ht'_meas ht'_sq i hx]; ring
        _ = (∑ i : Fin K, p i * Real.realConv (w i) (t i) x) +
              ∑ i : Fin K, p i * Real.realConv (w i) (t i) (x + υ) := Finset.sum_add_distrib
    have h1 := hw.one_le_expected_wt (x := x) ⟨hx.1, by linarith [hx.2]⟩
    have h2 := hw.one_le_expected_wt (x := x + υ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  have hEwt'_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 υ) : 1 ≤ Ewt' x := by
    have hcl : Set.Icc 0 υ ⊆ {y : ℝ | 1 ≤ Ewt' y} := by
      rw [← closure_Ioo hυ.ne]
      exact (isClosed_Ici.preimage hEwt'_cont).closure_subset_iff.mpr fun _ hy ↦ hEwt'_Ioo hy
    exact hcl hx
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Ewt' (-ε) + Ewt' (υ + ε)) ^ 2 ≤ 2 * β * (υ + α) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hυ)] with ε hε
    let a : Fin 2 → ℝ := ![-ε, υ + ε]
    have hsep (j k : Fin 2) (hjk : j ≠ k) : υ + ε ≤ |a j - a k| := by
      rw [le_abs]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · right; change υ + ε ≤ -(-ε - (υ + ε)); linarith [hε.1]
      · left; change υ + ε ≤ (υ + ε) - -ε; linarith [hε.1]
      · exact absurd rfl hjk
    simpa [Fin.sum_univ_two, a, Ewt'] using
      sum_expected_conv_at_centers_sq_le hw ht'_meas ht'_int ht'_sq hsum_t' hε.1 a hsep
  have hlim := le_of_tendsto (((tendsto_continuous_neg_nhdsGT hEwt'_cont).add
    (tendsto_continuous_const_add_nhdsGT hEwt'_cont υ)).pow 2) hevent
  have h0 : 1 ≤ Ewt' 0 := hEwt'_Icc ⟨le_rfl, hυ.le⟩
  have h1 : 1 ≤ Ewt' υ := hEwt'_Icc ⟨hυ.le, le_rfl⟩
  nlinarith

/-- Both lower bounds `(α + 2 * υ) * β ≥ 3` and `(α + υ) * β ≥ 2` hold with equality at the
Erdős--Turán WT-triple `(1, 1, 1)`. -/
theorem isWTTriple_delta_bounds_tight :
    ∃ υ α β : ℝ, IsWTTriple υ α β ∧ (α + 2 * υ) * β = 3 ∧ (α + υ) * β = 2 :=
  ⟨1, 1, 1, isStrongWTTriple_one_one_one.isWTTriple, by norm_num, by norm_num⟩

end DeltaLowerBounds

end Papers.arxiv_2610_36207
