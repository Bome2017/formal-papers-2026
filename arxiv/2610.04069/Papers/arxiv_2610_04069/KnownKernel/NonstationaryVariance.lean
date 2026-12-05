module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Papers.arxiv_2610_04069.KnownKernel.NonstationaryBias

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Known-Kernel Look-Ahead Estimators: Non-Stationary Variance and AMSE

Formalizes the non-stationary variance reduction (i.i.d.) and asymptotic variance/MSE results of
Subsection 2.3 (`subsec:known-kernel-non-stationary`) and Appendix 1.8 of `arXiv:2610.04069v1`:

* **Proposition 2.5 (`prop:variance-nonstationary-iid`)**:
  `variance_lookAheadEst_eq_of_isIidScheme_nonstationary`,
  `variance_lookAheadEst_eq_pairwise_of_isIidScheme`,
  `summable_variance_lookAheadEst_of_isIidScheme`,
  `totalVariance_lookAheadEst_eq_pairwise_of_isIidScheme`,
  `totalVariance_lookAheadEst_zero_eq_of_isIidScheme`, and `prop_2_5_variance_nonstationary_iid`.
* **Proposition 2.7 (`prop:variance-nonstationary-markov`), Remark 2.2 (variance uniformity),
  and non-stationary `asymptoticMSE`**: `hasLaw_pair_of_isMarkovScheme`,
  `variance_lookAheadContrib_of_isMarkovScheme`, `cov_lookAheadContrib_of_isMarkovScheme`,
  `summable_variance_lookAheadEst_of_isMarkovScheme`, `rem_2_2_uniform_variance_bound`,
  `prop_2_7_variance_nonstationary_markov`, `tendsto_mul_totalVariance_of_nonstationary_markov`,
  and `asymptoticMSE_lookAheadEst_eq_of_nonstationary_markov`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 0. Local Measure, Kernel, and Variance Helpers -/

section VarianceHelpers

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
private lemma abs_tsum_le_tsum_abs {f : 𝒳 → ℝ} (hf : Summable fun x ↦ |f x|) :
    |∑' x, f x| ≤ ∑' x, |f x| :=
  by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa using hf)

omit [MeasurableSpace 𝒳] in
private lemma summable_and_abs_tsum_tsum_le {F g : 𝒳 → 𝒳 → ℝ} (hbd : ∀ y x, |F y x| ≤ g y x)
    (hgy : ∀ y, Summable (g y)) (hgout : Summable fun y ↦ ∑' x, g y x) :
    Summable (fun x ↦ ∑' y, F y x) ∧ |∑' x, ∑' y, F y x| ≤ ∑' y, ∑' x, g y x := by
  have hgprod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg fun p ↦ (abs_nonneg _).trans (hbd p.1 p.2)).mpr ⟨hgy, hgout⟩
  have hgx (x : 𝒳) : Summable fun y ↦ g y x := hgprod.prod_symm.prod_factor x
  have hpt (x : 𝒳) : |∑' y, F y x| ≤ ∑' y, g y x := by
    have hFx : Summable fun y ↦ F y x :=
      (hgx x).of_norm_bounded fun y ↦ by simpa [Real.norm_eq_abs] using hbd y x
    exact ((norm_tsum_le_tsum_norm hFx.norm).trans_eq (by simp)).trans
      (hFx.norm.tsum_le_tsum (fun y ↦ by simpa [Real.norm_eq_abs] using hbd y x) (hgx x))
  have hsum_abs : Summable fun x ↦ |∑' y, F y x| :=
    hgprod.prod_symm.prod.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  exact ⟨hsum_abs.of_abs, (abs_tsum_le_tsum_abs hsum_abs).trans
    ((hsum_abs.tsum_le_tsum hpt hgprod.prod_symm.prod).trans_eq (hgprod.tsum_comm' hgy hgx))⟩

private lemma memLp_lookAheadContrib_X [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] (k : ℕ) (x : 𝒳) {X : Ω → 𝒳} {Q : Measure Ω}
    [IsFiniteMeasure Q] (hX : AEMeasurable X Q) :
    MemLp (fun ω ↦ lookAheadContrib P k x (X ω)) 2 Q :=
  MemLp.of_bound ((measurable_lookAheadContrib P k x).comp_aemeasurable hX).aestronglyMeasurable 1
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using abs_lookAheadContrib_le_one _ _ _ _)

private lemma memLp_lookAheadEst [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    [IsFiniteMeasure Q] (k n : ℕ) (x : 𝒳) (hX : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (X i) Q) :
    MemLp (lookAheadEst P X k n x) 2 Q :=
  (show lookAheadEst P X k n x = fun ω ↦ (n : ℝ)⁻¹ *
      (∑ i ∈ Finset.Icc 1 n, fun ω ↦ lookAheadContrib P k x (X i ω)) ω by
    ext ω; simp [lookAheadEst_def]) ▸
    (memLp_finsetSum' _ fun i hi ↦ memLp_lookAheadContrib_X k x (hX i hi)).const_mul _

private lemma variance_lookAheadEst_sum_cov [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳}
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} [IsProbabilityMeasure Q] (k n : ℕ) (x : 𝒳)
    (hmem : ∀ i ∈ Finset.Icc 1 n, MemLp (fun ω ↦ lookAheadContrib P k x (X i ω)) 2 Q) :
    Var[lookAheadEst P X k n x; Q] = (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 n, cov[fun ω ↦ lookAheadContrib P k x (X i ω),
        fun ω ↦ lookAheadContrib P k x (X l ω); Q] := by
  rw [show lookAheadEst P X k n x = fun ω ↦ (n : ℝ)⁻¹ *
      (∑ i ∈ Finset.Icc 1 n, fun ω ↦ lookAheadContrib P k x (X i ω)) ω by
    ext ω; simp [lookAheadEst_def], variance_const_mul, variance_sum' hmem]

section CountableVarHelpers
variable [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma summable_lookAheadContrib (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (y : 𝒳) :
    Summable fun x : 𝒳 ↦ lookAheadContrib P k x y :=
  by simpa only [← lookAheadContrib_def] using summable_singleton_real ((P ^ k) y)

private lemma tsum_lookAheadContrib (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (y : 𝒳) :
    ∑' x : 𝒳, lookAheadContrib P k x y = 1 :=
  by simpa only [← lookAheadContrib_def] using tsum_singleton_real_of_prob (μ := (P ^ k) y)

private lemma summable_lookAheadContrib_mul {η : Measure 𝒳} [IsFiniteMeasure η]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (x : 𝒳) {φ : 𝒳 → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    Summable fun y : 𝒳 ↦ η.real {y} * lookAheadContrib P k x y * φ y := by
  simp_rw [mul_assoc]; exact summable_measureReal_mul_bdd η fun y ↦ by
    rw [abs_mul]; exact mul_le_one_of_le_one (abs_nonneg _) (abs_lookAheadContrib_le_one P k x y)
      (hφ y)

private lemma pow_add_comp_apply_singleton_real (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (μ : Measure 𝒳) [IsFiniteMeasure μ] (a k : ℕ) (x : 𝒳) :
    ((P ^ (a + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} =
      ∑' y : 𝒳, ((P ^ a : Kernel 𝒳 𝒳) ∘ₘ μ).real {y} * lookAheadContrib P k x y := by
  rw [← pow_comp_pow_comp, bind_apply_singleton_real]
  exact tsum_congr fun _ ↦ by simp only [lookAheadContrib_def]

private lemma tsum_pow_mul_lookAheadContrib_eq (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (i k : ℕ) (x y : 𝒳) : ∑' z : 𝒳, ((P ^ i) y).real {z} * lookAheadContrib P k x z =
      lookAheadContrib P (i + k) x y := by
  have h : ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ ((P ^ i) y)) = (P ^ (i + k)) y := by
    rw [add_comm i k, Kernel.pow_add P k i, Kernel.comp_apply]
  have hb := bind_apply_singleton_real (κ := P ^ k) (μ := (P ^ i) y) x
  rw [h] at hb; simpa only [lookAheadContrib_def] using hb.symm

end CountableVarHelpers

end VarianceHelpers

/-! ### 1. Proposition 2.5: Variance Reduction for Non-Stationary i.i.d. Data -/

section Proposition2_5

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

/-- Exact pointwise variance formula for `lookAheadEst` under non-stationary `IsIidScheme X μ Q`
(`0 < n`). -/
theorem variance_lookAheadEst_eq_of_isIidScheme_nonstationary {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) :
    Var[lookAheadEst P X k n x; Q] =
      (n : ℝ)⁻¹ * ((∑' y : 𝒳, μ.real {y} * lookAheadContrib P k x y ^ 2) -
        (∑' y : 𝒳, μ.real {y} * lookAheadContrib P k x y) ^ 2) := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hmem (i : ℕ) (hi1 : 1 ≤ i) : MemLp (fun ω ↦ lookAheadContrib P k x (X i ω)) 2 Q :=
    memLp_lookAheadContrib_X k x ((isIidScheme_iff.mp hX).1 i hi1).aemeasurable
  have hvar (i : ℕ) (hi1 : 1 ≤ i) : Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q] =
      (∑' y, μ.real {y} * lookAheadContrib P k x y ^ 2) -
        (∑' y, μ.real {y} * lookAheadContrib P k x y) ^ 2 := by
    have hXi := (isIidScheme_iff.mp hX).1 i hi1
    have hg := memLp_lookAheadContrib_mu (P := P) k x μ
    change Var[(lookAheadContrib P k x) ∘ X i; Q] = _
    rw [← variance_map (hXi.map_eq ▸ (measurable_lookAheadContrib P k x).aemeasurable)
        hXi.aemeasurable, hXi.map_eq, variance_eq_sub hg]
    simp_rw [Pi.pow_apply, integral_countable hg.integrable_sq,
      integral_countable (hg.integrable one_le_two), smul_eq_mul]
  rw [variance_lookAheadEst_sum_cov k n x fun i hi ↦ hmem i (Finset.mem_Icc.mp hi).1,
    Finset.sum_congr rfl fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      rw [Finset.sum_eq_single i (fun l hl hli ↦ by
          have hl1 := (Finset.mem_Icc.mp hl).1
          have hc := ((isIidScheme_iff.mp hX).2.indepFun (show i - 1 ≠ l - 1 by omega)).comp
            (measurable_lookAheadContrib P k x) (measurable_lookAheadContrib P k x)
          rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hl1] at hc
          exact hc.covariance_eq_zero (hmem i hi1) (hmem l hl1)) (by simp [hi]),
        covariance_self (hmem i hi1).aestronglyMeasurable.aemeasurable, hvar i hi1],
    Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, inv_pow,
      ← mul_assoc]
  congr 1; field_simp [Nat.cast_ne_zero.mpr hn.ne']

private lemma tsum_prod_mul_fn {μ : Measure 𝒳} [IsProbabilityMeasure μ] {f g : 𝒳 → ℝ}
    (hf : ∀ y, |f y| ≤ 1) (hg : ∀ z, |g z| ≤ 1) :
    Summable (fun p : 𝒳 × 𝒳 ↦ μ.real {p.1} * μ.real {p.2} * (f p.1 * g p.2)) ∧
      ∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} * (f p.1 * g p.2) =
        (∑' y : 𝒳, μ.real {y} * f y) * (∑' z : 𝒳, μ.real {z} * g z) := by
  have hs : Summable fun p : 𝒳 × 𝒳 ↦ μ.real {p.1} * μ.real {p.2} * (f p.1 * g p.2) :=
    ((summable_singleton_real μ).mul_of_nonneg (summable_singleton_real μ)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)).of_norm_bounded fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg measureReal_nonneg
        measureReal_nonneg), abs_mul]
      exact mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
        (mul_le_one_of_le_one (abs_nonneg _) (hf p.1) (hg p.2))
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, show (fun y : 𝒳 ↦ ∑' z : 𝒳, μ.real {y} * μ.real {z} * (f y * g z)) =
    fun y : 𝒳 ↦ (μ.real {y} * f y) * ∑' z : 𝒳, μ.real {z} * g z from funext fun y ↦ by
      rw [← tsum_mul_left]; exact tsum_congr fun z ↦ by ring, tsum_mul_right]

/-- Pairwise representation of pointwise variance under non-stationary `IsIidScheme X μ Q`:
`Var[\hat{π}_n^k(x)] = (2 n)⁻¹ ∑_{y, z} μ(y) μ(z) (P^k(x|y) - P^k(x|z))^2`. -/
theorem variance_lookAheadEst_eq_pairwise_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (k n : ℕ) (x : 𝒳) :
    Var[lookAheadEst P X k n x; Q] = (n : ℝ)⁻¹ * (1 / 2) * ∑' p : 𝒳 × 𝒳,
      μ.real {p.1} * μ.real {p.2} *
        (lookAheadContrib P k x p.1 - lookAheadContrib P k x p.2) ^ 2 := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lookAheadEst_zero, variance_zero]; simp
  rw [variance_lookAheadEst_eq_of_isIidScheme_nonstationary hX k hn x, mul_assoc]; congr 1
  let a : 𝒳 → ℝ := fun y ↦ lookAheadContrib P k x y
  have ha2 (y : 𝒳) : |a y ^ 2| ≤ 1 := (abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_one₀ (lookAheadContrib_nonneg _ _ _ _) (lookAheadContrib_le_one _ _ _ _))
  obtain ⟨hs1, h1⟩ := tsum_prod_mul_fn (μ := μ) (f := fun y ↦ a y ^ 2) (g := fun _ ↦ 1) ha2
    fun _ ↦ by norm_num
  obtain ⟨hs2, h2⟩ := tsum_prod_mul_fn (μ := μ) (f := fun _ ↦ 1) (g := fun z ↦ a z ^ 2)
    (fun _ ↦ by norm_num) ha2
  obtain ⟨hs3, h3⟩ := tsum_prod_mul_fn (μ := μ) (f := a) (g := a)
    (abs_lookAheadContrib_le_one P k x) (abs_lookAheadContrib_le_one P k x)
  simp only [mul_one, one_mul, tsum_singleton_real_of_prob] at hs1 h1 hs2 h2; rw [← sq] at h3
  rw [show (∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} * (a p.1 - a p.2) ^ 2) =
      (∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} * a p.1 ^ 2) +
        (∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} * a p.2 ^ 2) -
        2 * ∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} * (a p.1 * a p.2) by
      rw [← tsum_mul_left (a := 2), ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub (hs3.mul_left 2)]
      exact tsum_congr fun _ ↦ by ring, h1, h2, h3]; ring

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma sq_sub_lookAheadContrib_le (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ)
    (x y z : 𝒳) : (lookAheadContrib P k x y - lookAheadContrib P k x z) ^ 2 ≤
      lookAheadContrib P k x y + lookAheadContrib P k x z := by
  have h1 := abs_sub_le_one_of_unit (lookAheadContrib_nonneg P k x y)
    (lookAheadContrib_le_one P k x y) (lookAheadContrib_nonneg P k x z)
    (lookAheadContrib_le_one P k x z)
  have h2 : |lookAheadContrib P k x y - lookAheadContrib P k x z| ≤
      lookAheadContrib P k x y + lookAheadContrib P k x z := by
    simpa only [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)] using
      abs_sub (lookAheadContrib P k x y) (lookAheadContrib P k x z)
  rw [← sq_abs, sq]; exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma summable_pairwise_variance_iid (P : Kernel 𝒳 𝒳) (μ : Measure 𝒳)
    [IsMarkovKernel P] [IsProbabilityMeasure μ] (k : ℕ) :
    Summable (Function.uncurry fun (p : 𝒳 × 𝒳) (x : 𝒳) ↦ μ.real {p.1} * μ.real {p.2} *
      (lookAheadContrib P k x p.1 - lookAheadContrib P k x p.2) ^ 2) := by
  have hf_nn : 0 ≤ Function.uncurry fun (p : 𝒳 × 𝒳) (x : 𝒳) ↦ μ.real {p.1} * μ.real {p.2} *
      (lookAheadContrib P k x p.1 - lookAheadContrib P k x p.2) ^ 2 :=
    fun _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
  have hf_maj (p : 𝒳 × 𝒳) : Summable fun x : 𝒳 ↦ μ.real {p.1} * μ.real {p.2} *
      (lookAheadContrib P k x p.1 + lookAheadContrib P k x p.2) :=
    ((summable_lookAheadContrib P k p.1).add (summable_lookAheadContrib P k p.2)).mul_left _
  have hf_row (p : 𝒳 × 𝒳) : Summable fun x : 𝒳 ↦ μ.real {p.1} * μ.real {p.2} *
      (lookAheadContrib P k x p.1 - lookAheadContrib P k x p.2) ^ 2 :=
    (hf_maj p).of_nonneg_of_le (fun x ↦ hf_nn (p, x)) fun x ↦ mul_le_mul_of_nonneg_left
      (sq_sub_lookAheadContrib_le P k x p.1 p.2) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  refine (summable_prod_of_nonneg hf_nn).mpr ⟨hf_row,
    (((summable_singleton_real μ).mul_of_nonneg (summable_singleton_real μ)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)).mul_left 2).of_nonneg_of_le
      (fun p ↦ tsum_nonneg fun x ↦ hf_nn (p, x)) fun p ↦ ((hf_row p).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_left (sq_sub_lookAheadContrib_le P k x p.1 p.2)
          (mul_nonneg measureReal_nonneg measureReal_nonneg)) (hf_maj p)).trans_eq (by
      rw [tsum_mul_left, (summable_lookAheadContrib P k p.1).tsum_add
        (summable_lookAheadContrib P k p.2), tsum_lookAheadContrib, tsum_lookAheadContrib]; ring)⟩

/-- Summability of `x ↦ Var[lookAheadEst P X k n x; Q]` under non-stationary
`IsIidScheme X μ Q` for all `k, n : ℕ`. -/
theorem summable_variance_lookAheadEst_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (k n : ℕ) :
    Summable fun x : 𝒳 ↦ Var[lookAheadEst P X k n x; Q] := by
  simp_rw [variance_lookAheadEst_eq_pairwise_of_isIidScheme hX k n]
  exact ((summable_pairwise_variance_iid P μ k).prod_symm.prod).mul_left _

/-- Pairwise representation of `totalVariance (lookAheadEst P X k n) Q` under non-stationary
`IsIidScheme X μ Q`. -/
theorem totalVariance_lookAheadEst_eq_pairwise_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (k n : ℕ) :
    totalVariance (lookAheadEst P X k n) Q =
      (n : ℝ)⁻¹ * (1 / 2) * ∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} *
        ∑' x : 𝒳, (lookAheadContrib P k x p.1 - lookAheadContrib P k x p.2) ^ 2 := by
  have hprod := summable_pairwise_variance_iid P μ k
  rw [totalVariance_def]; simp_rw [variance_lookAheadEst_eq_pairwise_of_isIidScheme hX k n]
  rw [tsum_mul_left, hprod.tsum_comm' hprod.prod_factor hprod.prod_symm.prod_factor]
  exact congrArg _ (tsum_congr fun _ ↦ tsum_mul_left)

private lemma tsum_prod_mul_ite_eq (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    (∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} *
      @ite ℝ (p.1 = p.2) (Classical.propDecidable _) 0 2) =
        2 * (1 - ∑' y : 𝒳, μ.real {y} ^ 2) := by
  classical
  have hm2 : Summable fun p : 𝒳 × 𝒳 ↦ μ.real {p.1} * μ.real {p.2} :=
    (summable_singleton_real μ).mul_of_nonneg (summable_singleton_real μ)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
  have hdiag : Summable fun p : 𝒳 × 𝒳 ↦ if p.1 = p.2 then μ.real {p.1} * μ.real {p.2} else 0 :=
    hm2.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) fun p ↦ by
      split_ifs <;> simp [mul_nonneg measureReal_nonneg measureReal_nonneg]
  rw [show (1 : ℝ) = ∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} from by
      rw [hm2.tsum_prod]; simp_rw [tsum_mul_left, tsum_singleton_real_of_prob, mul_one,
        tsum_singleton_real_of_prob],
    show (∑' y : 𝒳, μ.real {y} ^ 2) = ∑' p : 𝒳 × 𝒳,
        if p.1 = p.2 then μ.real {p.1} * μ.real {p.2} else 0 from by
      rw [hdiag.tsum_prod]; exact tsum_congr fun y ↦ by
        rw [tsum_eq_single y (fun z hz ↦ by simp [hz.symm])]; simp [sq],
    ← hm2.tsum_sub hdiag, ← tsum_mul_left]
  exact tsum_congr fun p ↦ by split_ifs <;> ring

/-- Exact formula for `totalVariance (lookAheadEst P X 0 n) Q` under non-stationary
`IsIidScheme X μ Q`: `totalVariance = n⁻¹ * (1 - ∑_y μ(y)^2)`. -/
theorem totalVariance_lookAheadEst_zero_eq_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (n : ℕ) :
    totalVariance (lookAheadEst P X 0 n) Q = (n : ℝ)⁻¹ * (1 - ∑' y : 𝒳, μ.real {y} ^ 2) := by
  classical
  have h0 (x y : 𝒳) : lookAheadContrib P 0 x y = if y = x then 1 else 0 := by
    rw [lookAheadContrib_def, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp [Set.indicator, eq_comm]; split_ifs <;> simp
  rw [totalVariance_lookAheadEst_eq_pairwise_of_isIidScheme hX 0 n]
  simp_rw [show ∀ p : 𝒳 × 𝒳,
      ∑' x : 𝒳, (lookAheadContrib P 0 x p.1 - lookAheadContrib P 0 x p.2) ^ 2 =
        if p.1 = p.2 then (0 : ℝ) else 2 from fun p ↦ by
    simp_rw [h0]; by_cases hp : p.1 = p.2
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      rw [tsum_eq_sum (s := ({p.1, p.2} : Finset 𝒳)) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [Ne.symm hx.1, Ne.symm hx.2], Finset.sum_pair hp]
      simp [hp, Ne.symm hp]; norm_num, tsum_prod_mul_ite_eq μ]; ring

/-- **Proposition 2.5 (`prop:variance-nonstationary-iid`)**: under non-stationary i.i.d. data
`IsIidScheme X μ Q`, the total variance of `lookAheadEst P X k n` never exceeds that of the
empirical estimator `lookAheadEst P X 0 n`. -/
theorem prop_2_5_variance_nonstationary_iid {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsIidScheme X μ Q)
    (k n : ℕ) :
    totalVariance (lookAheadEst P X k n) Q ≤ totalVariance (lookAheadEst P X 0 n) Q := by
  classical
  rw [totalVariance_lookAheadEst_eq_pairwise_of_isIidScheme hX k n,
    totalVariance_lookAheadEst_zero_eq_of_isIidScheme hX n,
    show (n : ℝ)⁻¹ * (1 - ∑' y : 𝒳, μ.real {y} ^ 2) = (n : ℝ)⁻¹ * (1 / 2) *
      ∑' p : 𝒳 × 𝒳, μ.real {p.1} * μ.real {p.2} * (if p.1 = p.2 then (0 : ℝ) else 2) by
      rw [tsum_prod_mul_ite_eq μ]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs_lhs : Summable fun p : 𝒳 × 𝒳 ↦ μ.real {p.1} * μ.real {p.2} *
      ∑' x : 𝒳, (lookAheadContrib P k x p.1 - lookAheadContrib P k x p.2) ^ 2 := by
    simpa only [Function.uncurry_apply_pair, tsum_mul_left] using
      (summable_pairwise_variance_iid P μ k).prod
  refine hs_lhs.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_left (by
      by_cases hp : p.1 = p.2
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        have hs_x := (summable_lookAheadContrib P k p.1).add (summable_lookAheadContrib P k p.2)
        refine ((hs_x.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun x ↦ sq_sub_lookAheadContrib_le P k x p.1 p.2)).tsum_le_tsum
          (fun x ↦ sq_sub_lookAheadContrib_le P k x p.1 p.2) hs_x).trans_eq ?_
        rw [(summable_lookAheadContrib P k p.1).tsum_add (summable_lookAheadContrib P k p.2),
          tsum_lookAheadContrib, tsum_lookAheadContrib]; norm_num)
      (mul_nonneg measureReal_nonneg measureReal_nonneg))
    ((((summable_singleton_real μ).mul_of_nonneg (summable_singleton_real μ)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)).mul_left 2).of_nonneg_of_le
      (fun p ↦ by split_ifs <;> positivity) fun p ↦ by
        split_ifs <;> first | (rw [mul_zero]; positivity) | linarith)

end Proposition2_5

/-! ### 2. Proposition 2.7, Remark 2.2 (Variance Uniformity), and Non-Stationary MSE -/

section Proposition2_7

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

omit [MeasurableSingletonClass 𝒳] in
private lemma markovChainLaw_map_pair_add {ν : Measure 𝒳} [IsFiniteMeasure ν]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] (m d : ℕ) :
    (markovChainLaw ν P).map (fun x : ℕ → 𝒳 ↦ (x m, x (m + d))) =
      ((P ^ m : Kernel 𝒳 𝒳) ∘ₘ ν) ⊗ₘ (P ^ d) := by
  have hpre : Measurable fun x : ℕ → 𝒳 ↦ fun i : Fin (m + 1) ↦ x i.1 := by fun_prop
  have hshift : Measurable ((shift 𝒳)^[m]) := measurable_shift_iterate m
  have hlast : Measurable fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m) := measurable_pi_apply _
  have heval : Measurable (fun y : ℕ → 𝒳 ↦ y d) := measurable_pi_apply d
  have hp := congrArg (Measure.map (Prod.map (fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m))
    (id : (ℕ → 𝒳) → (ℕ → 𝒳)))) (Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν P m)
  rw [Measure.map_map (hlast.prodMap measurable_id) (hpre.prodMk hshift),
    Measure.map_prodMap_compProd_comap _ _ hlast, Measure.map_map hlast hpre,
    show (Prod.map (fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m)) id ∘
        fun x : ℕ → 𝒳 ↦ (fun i : Fin (m + 1) ↦ x i.1, (shift 𝒳)^[m] x)) =
        fun x ↦ (x m, (shift 𝒳)^[m] x) from by ext x <;> simp,
    show ((fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m)) ∘
        fun (x : ℕ → 𝒳) (i : Fin (m + 1)) ↦ x i.1) = fun x ↦ x m from by ext x; simp,
    Measure.markovChainLaw_map_eval] at hp
  have hp2 := congrArg (Measure.map (Prod.map (id : 𝒳 → 𝒳) (fun y : ℕ → 𝒳 ↦ y d))) hp
  rw [Measure.map_map (measurable_id.prodMap heval) ((measurable_pi_apply m).prodMk hshift),
    ← Measure.compProd_map heval, Kernel.markovChainKernel_map_eval] at hp2
  rwa [show (Prod.map (id : 𝒳 → 𝒳) (fun y : ℕ → 𝒳 ↦ y d) ∘
      fun x : ℕ → 𝒳 ↦ (x m, (shift 𝒳)^[m] x)) = fun x ↦ (x m, x (m + d)) from by
    ext x <;> [rfl; simp [shift_iterate_apply, Nat.add_comm]]] at hp2

omit [MeasurableSingletonClass 𝒳] in
/-- Non-stationary Markov pair law: under `IsMarkovScheme X μ P Q`, for `1 ≤ i ≤ j`,
`(X i, X j)` has law `((P ^ (i - 1)) ∘ₘ μ) ⊗ₘ (P ^ (j - i))`. -/
theorem hasLaw_pair_of_isMarkovScheme {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    HasLaw (fun ω ↦ (X i ω, X j ω))
      (((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ) ⊗ₘ (P ^ (j - i))) Q := by
  have hl := (hasLaw_map (((measurable_pi_apply (i - 1)).prodMk
    (measurable_pi_apply ((i - 1) + (j - i)))) :
      Measurable fun x : ℕ → 𝒳 ↦ (x (i - 1), x ((i - 1) + (j - i)))).aemeasurable).comp
    (isMarkovScheme_iff.mp hX)
  rwa [show (fun x : ℕ → 𝒳 ↦ (x (i - 1), x ((i - 1) + (j - i)))) ∘ (fun ω m ↦ X (m + 1) ω) =
      fun ω ↦ (X i ω, X j ω) from by
    ext ω <;> [simp [Nat.sub_add_cancel hi]; simp [show (i - 1) + (j - i) + 1 = j by omega]],
    markovChainLaw_map_pair_add (i - 1) (j - i)] at hl

/-- Pointwise variance of `lookAheadContrib P k x (X i ·)` under `IsMarkovScheme X μ P Q`
(`1 ≤ i`). -/
theorem variance_lookAheadContrib_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) (x : 𝒳) :
    Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q] =
      (∑' y : 𝒳, ((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ).real {y} * lookAheadContrib P k x y ^ 2) -
        ((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} ^ 2 := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure; have hlaw := hX.hasLaw_of_one_le hi
  have hg := memLp_lookAheadContrib_mu (P := P) k x ((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ)
  change Var[(lookAheadContrib P k x) ∘ X i; Q] = _
  rw [← variance_map (hlaw.map_eq ▸ (measurable_lookAheadContrib P k x).aemeasurable)
      hlaw.aemeasurable, hlaw.map_eq, variance_eq_sub hg]
  simp_rw [Pi.pow_apply]; rw [integral_countable hg.integrable_sq,
    integral_lookAheadContrib_eq_bind (P := P), pow_comp_pow_comp]; simp only [smul_eq_mul]

/-- Pointwise lag covariance `Cov(Y_i^k(x), Y_j^k(x))` under `IsMarkovScheme X μ P Q`
(`1 ≤ i ≤ j`). -/
theorem cov_lookAheadContrib_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (x : 𝒳) :
    cov[fun ω ↦ lookAheadContrib P k x (X i ω),
        fun ω ↦ lookAheadContrib P k x (X j ω); Q] =
      (∑' y : 𝒳, ((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ).real {y} *
        lookAheadContrib P k x y * lookAheadContrib P (j - i + k) x y) -
        ((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} *
          ((P ^ (j - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure; have hj : 1 ≤ j := hi.trans hij
  let F : 𝒳 × 𝒳 → ℝ := fun p ↦ lookAheadContrib P k x p.1 * lookAheadContrib P k x p.2
  have hF_meas : Measurable F := ((measurable_lookAheadContrib P k x).comp measurable_fst).mul
    ((measurable_lookAheadContrib P k x).comp measurable_snd)
  let ν : Measure 𝒳 := (P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ
  have hF_int : Integrable F (ν ⊗ₘ (P ^ (j - i))) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one_of_le_one (abs_nonneg _)
        (abs_lookAheadContrib_le_one _ _ _ _) (abs_lookAheadContrib_le_one _ _ _ _))
  rw [covariance_eq_sub (memLp_lookAheadContrib_X k x (hX.hasLaw_of_one_le hi).aemeasurable)
      (memLp_lookAheadContrib_X k x (hX.hasLaw_of_one_le hj).aemeasurable),
    integral_lookAheadContrib_X_of_isMarkovScheme hX k hi x,
    integral_lookAheadContrib_X_of_isMarkovScheme hX k hj x]
  congr 1; change ∫ ω, (F ∘ fun ω ↦ (X i ω, X j ω)) ω ∂Q = _
  rw [(hasLaw_pair_of_isMarkovScheme hX hi hij).integral_comp hF_meas.aestronglyMeasurable,
    Measure.integral_compProd hF_int]
  simp_rw [F, show ∀ y : 𝒳,
      ∫ z, lookAheadContrib P k x y * lookAheadContrib P k x z ∂((P ^ (j - i)) y) =
        lookAheadContrib P k x y * lookAheadContrib P (j - i + k) x y from fun y ↦ by
    rw [integral_const_mul, integral_countable ((memLp_lookAheadContrib_mu k x _).integrable
      one_le_two)]; simp_rw [smul_eq_mul, tsum_pow_mul_lookAheadContrib_eq]]
  have hint2 : Integrable (fun a ↦ lookAheadContrib P k x a *
      lookAheadContrib P (j - i + k) x a) ν :=
    Integrable.of_bound ((measurable_lookAheadContrib P k x).mul
      (measurable_lookAheadContrib P (j - i + k) x)).aestronglyMeasurable 1 (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one_of_le_one (abs_nonneg _)
          (abs_lookAheadContrib_le_one _ _ _ _) (abs_lookAheadContrib_le_one _ _ _ _))
  rw [integral_countable hint2]
  exact tsum_congr fun _ ↦ by dsimp only [ν]; simp only [smul_eq_mul, mul_assoc]

private lemma Icc_succ_eq_insert (a n : ℕ) (ha : a ≤ n + 1) :
    Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
  ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_sq_split {n : ℕ} (c : ℕ → ℕ → ℝ) (hsymm : ∀ i j, c j i = c i j) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, c i j = (∑ i ∈ Finset.Icc 1 n, c i i) +
      2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, c i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have htop : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.Icc (i + 1) (n + 1), c i j =
        (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, c i j) +
          ∑ i ∈ Finset.Icc 1 n, c i (n + 1) := by
      rw [Icc_succ_eq_insert 1 n (by omega), Finset.sum_insert hnot,
        Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, zero_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Icc_succ_eq_insert (i + 1) n (by have := (Finset.mem_Icc.mp hi).2; omega),
          Finset.sum_insert (by simp), add_comm]
    have hL : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.Icc 1 (n + 1), c i j =
        (c (n + 1) (n + 1) + ∑ j ∈ Finset.Icc 1 n, c (n + 1) j) +
          ∑ i ∈ Finset.Icc 1 n, (c i (n + 1) + ∑ j ∈ Finset.Icc 1 n, c i j) := by
      rw [Icc_succ_eq_insert 1 n (by omega), Finset.sum_insert hnot, Finset.sum_insert hnot]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_insert hnot
    rw [hL, Finset.sum_congr rfl fun j _ ↦ hsymm j (n + 1), Finset.sum_add_distrib, ih, htop,
      Icc_succ_eq_insert 1 n (by omega), Finset.sum_insert hnot]; ring

private lemma sum_Icc_Icc_succ_const (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, f j =
      ∑ j ∈ Finset.Icc 1 n, ((j - 1 : ℕ) : ℝ) * f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have hstep : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) (n + 1), f j =
        (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, f j) +
          ∑ _i ∈ Finset.Icc 1 n, f (n + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Icc_succ_eq_insert (i + 1) n (by have := (Finset.mem_Icc.mp hi).2; omega),
          Finset.sum_insert (by simp), add_comm]
    rw [Icc_succ_eq_insert 1 n (by omega), Finset.sum_insert hnot, Finset.sum_insert hnot,
      Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, zero_add, hstep, ih,
      Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]; ring

private lemma summable_variance_lookAheadContrib_of_isMarkovScheme {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    Summable fun x : 𝒳 ↦ Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q] := by
  simp_rw [variance_lookAheadContrib_of_isMarkovScheme hX k hi]
  let ν : Measure 𝒳 := (P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ
  let νk : Measure 𝒳 := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ
  refine ((summable_singleton_real νk).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) fun x ↦ ?_).sub
    (summable_measureReal_sq νk)
  rw [show νk.real {x} = ∑' y : 𝒳, ν.real {y} * lookAheadContrib P k x y from
    pow_add_comp_apply_singleton_real P μ (i - 1) k x]
  refine (summable_measureReal_mul_bdd ν fun y ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_one₀ (lookAheadContrib_nonneg _ _ _ _) (lookAheadContrib_le_one _ _ _ _))).tsum_le_tsum
    (fun y ↦ mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_of_le_one_right (lookAheadContrib_nonneg _ _ _ _)
        (lookAheadContrib_le_one _ _ _ _)) measureReal_nonneg)
    (summable_measureReal_mul_bdd ν (abs_lookAheadContrib_le_one P k x))

private lemma summable_cov_lookAheadContrib_of_isMarkovScheme {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Summable fun x : 𝒳 ↦ cov[fun ω ↦ lookAheadContrib P k x (X i ω),
      fun ω ↦ lookAheadContrib P k x (X j ω); Q] := by
  simp_rw [cov_lookAheadContrib_of_isMarkovScheme hX k hi hij]
  let ν : Measure 𝒳 := (P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ
  let νik : Measure 𝒳 := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ
  refine ((summable_singleton_real νik).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
        (lookAheadContrib_nonneg _ _ _ _)) fun x ↦ ?_).sub
    ((summable_singleton_real νik).of_nonneg_of_le
      (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      fun _ ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)
  rw [show νik.real {x} = ∑' y : 𝒳, ν.real {y} * lookAheadContrib P k x y from
    pow_add_comp_apply_singleton_real P μ (i - 1) k x]
  exact (summable_lookAheadContrib_mul P k x
      (abs_lookAheadContrib_le_one P (j - i + k) x)).tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (mul_nonneg measureReal_nonneg
      (lookAheadContrib_nonneg _ _ _ _)) (lookAheadContrib_le_one _ _ _ _))
    (summable_measureReal_mul_bdd ν (abs_lookAheadContrib_le_one P k x))

omit [Countable 𝒳] in
private lemma variance_lookAheadEst_split_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k n : ℕ) (x : 𝒳) :
    Var[lookAheadEst P X k n x; Q] =
      (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n, Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q] +
        2 * (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n,
          cov[fun ω ↦ lookAheadContrib P k x (X i ω),
            fun ω ↦ lookAheadContrib P k x (X j ω); Q] := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hmem (i : ℕ) (hi : 1 ≤ i) :=
    memLp_lookAheadContrib_X (P := P) k x (hX.hasLaw_of_one_le hi).aemeasurable
  rw [variance_lookAheadEst_sum_cov k n x fun i hi ↦ hmem i (Finset.mem_Icc.mp hi).1,
    sum_Icc_sq_split _ (fun _ _ ↦ covariance_comm _ _), Finset.sum_congr rfl fun i hi ↦
      covariance_self (hmem i (Finset.mem_Icc.mp hi).1).aestronglyMeasurable.aemeasurable]; ring

private lemma summable_split_terms_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k n : ℕ) :
    Summable (fun x : 𝒳 ↦ (n : ℝ)⁻¹ ^ 2 *
        ∑ i ∈ Finset.Icc 1 n, Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q]) ∧
      Summable (fun x : 𝒳 ↦ 2 * (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n,
        ∑ j ∈ Finset.Icc (i + 1) n, cov[fun ω ↦ lookAheadContrib P k x (X i ω),
          fun ω ↦ lookAheadContrib P k x (X j ω); Q]) :=
  ⟨(summable_sum fun i hi ↦ summable_variance_lookAheadContrib_of_isMarkovScheme hX k
      (Finset.mem_Icc.mp hi).1).mul_left _,
    (summable_sum fun i hi ↦ summable_sum fun j hj ↦
      summable_cov_lookAheadContrib_of_isMarkovScheme hX k (Finset.mem_Icc.mp hi).1
        (by have := (Finset.mem_Icc.mp hj).1; omega)).mul_left _⟩

/-- Summability of `x ↦ Var[lookAheadEst P X k n x; Q]` under non-stationary
`IsMarkovScheme X μ P Q` for all `k, n : ℕ`. -/
theorem summable_variance_lookAheadEst_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k n : ℕ) :
    Summable fun x : 𝒳 ↦ Var[lookAheadEst P X k n x; Q] := by
  simp_rw [variance_lookAheadEst_split_of_isMarkovScheme hX k n]
  exact (summable_split_terms_of_isMarkovScheme hX k n).1.add
    (summable_split_terms_of_isMarkovScheme hX k n).2

private lemma totalVariance_split_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k n : ℕ) :
    totalVariance (lookAheadEst P X k n) Q =
      (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n, ∑' x : 𝒳,
        Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q] +
        2 * (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, ∑' x : 𝒳,
          cov[fun ω ↦ lookAheadContrib P k x (X i ω),
            fun ω ↦ lookAheadContrib P k x (X j ω); Q] := by
  have ⟨hs1, hs2⟩ := summable_split_terms_of_isMarkovScheme hX k n
  rw [totalVariance_def]; simp_rw [variance_lookAheadEst_split_of_isMarkovScheme hX k n]
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum fun i hi ↦
      summable_variance_lookAheadContrib_of_isMarkovScheme hX k (Finset.mem_Icc.mp hi).1,
    Summable.tsum_finsetSum fun i hi ↦ summable_sum fun j hj ↦
      summable_cov_lookAheadContrib_of_isMarkovScheme hX k (Finset.mem_Icc.mp hi).1
        (by have := (Finset.mem_Icc.mp hj).1; omega)]
  congr 2; exact Finset.sum_congr rfl fun i hi ↦ Summable.tsum_finsetSum fun j hj ↦
    summable_cov_lookAheadContrib_of_isMarkovScheme hX k (Finset.mem_Icc.mp hi).1
      (by have := (Finset.mem_Icc.mp hj).1; omega)

private lemma abs_tsum_sub_kernel_mul_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ π : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (k : ℕ) :
    Summable (fun x : 𝒳 ↦ ∑' y : 𝒳, (μ.real {y} - π.real {y}) * lookAheadContrib P k x y ^ 2) ∧
      |∑' x : 𝒳, (∑' y : 𝒳, (μ.real {y} - π.real {y}) * lookAheadContrib P k x y ^ 2)| ≤
        tvDist μ π := by
  let g : 𝒳 → 𝒳 → ℝ := fun y x ↦ |μ.real {y} - π.real {y}| * lookAheadContrib P k x y
  have hg_tsum (y : 𝒳) : ∑' x : 𝒳, g y x = |μ.real {y} - π.real {y}| := by
    dsimp only [g]; rw [tsum_mul_left, tsum_lookAheadContrib, mul_one]
  have h := summable_and_abs_tsum_tsum_le (g := g)
    (F := fun y x ↦ (μ.real {y} - π.real {y}) * lookAheadContrib P k x y ^ 2) (fun y x ↦ by
      dsimp only [g]; rw [abs_mul, abs_of_nonneg (sq_nonneg (lookAheadContrib P k x y)), sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (lookAheadContrib_nonneg _ _ _ _)
        (lookAheadContrib_le_one _ _ _ _)) (abs_nonneg _))
    (fun y ↦ (summable_lookAheadContrib P k y).mul_left _)
    (by simp_rw [hg_tsum]; exact summable_abs_measureReal_singleton_sub)
  refine ⟨h.1, h.2.trans_eq ?_⟩; simp_rw [hg_tsum]; exact (tvDist_eq_tsum_abs_singleton).symm

private lemma abs_tsum_delta1_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] {C ρ : ℝ}
    (htv : ∀ (j : ℕ) (y : 𝒳), tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    (ν : Measure 𝒳) [IsProbabilityMeasure ν] (k d : ℕ) :
    Summable (fun x : 𝒳 ↦ ∑' y : 𝒳, (ν.real {y} - π.real {y}) * lookAheadContrib P k x y *
        (lookAheadContrib P (d + k) x y - π.real {x})) ∧
      |∑' x : 𝒳, ∑' y : 𝒳, (ν.real {y} - π.real {y}) * lookAheadContrib P k x y *
        (lookAheadContrib P (d + k) x y - π.real {x})| ≤ (C * ρ ^ (d + k)) * tvDist ν π := by
  let g : 𝒳 → 𝒳 → ℝ := fun y x ↦
    |ν.real {y} - π.real {y}| * |lookAheadContrib P (d + k) x y - π.real {x}|
  have hg_tsum (y : 𝒳) : ∑' x : 𝒳, g y x ≤ |ν.real {y} - π.real {y}| * (C * ρ ^ (d + k)) := by
    dsimp only [g]; simp_rw [tsum_mul_left, lookAheadContrib_def, ← tvDist_eq_tsum_abs_singleton]
    exact mul_le_mul_of_nonneg_left (htv (d + k) y) (abs_nonneg _)
  have hg_out : Summable fun y ↦ ∑' x, g y x :=
    (summable_abs_measureReal_singleton_sub.mul_right _).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hg_tsum
  have h := summable_and_abs_tsum_tsum_le (g := g) (F := fun y x ↦
      (ν.real {y} - π.real {y}) * lookAheadContrib P k x y *
        (lookAheadContrib P (d + k) x y - π.real {x})) (fun y x ↦ by
      dsimp only [g]; rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (abs_lookAheadContrib_le_one _ _ _ _))
        (abs_nonneg _))
    (fun y ↦ by
      simpa only [g, lookAheadContrib_def] using
        (summable_abs_measureReal_singleton_sub (μ := (P ^ (d + k)) y) (ν := π)).mul_left
          |ν.real {y} - π.real {y}|) hg_out
  refine ⟨h.1, h.2.trans ((hg_out.tsum_le_tsum hg_tsum
    (summable_abs_measureReal_singleton_sub.mul_right (C * ρ ^ (d + k)))).trans_eq ?_)⟩
  rw [tsum_mul_right, ← tvDist_eq_tsum_abs_singleton, mul_comm]

private lemma diag_var_diff_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (htv : ∀ (j : ℕ) (y : 𝒳), tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    |(∑' x : 𝒳, Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q]) -
        (∑' x : 𝒳, ptLagCov P π k 0 x)| ≤ C * ρ ^ (i - 1) + 2 * C * ρ ^ (i - 1 + k) := by
  let ν : Measure 𝒳 := (P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ
  let νk : Measure 𝒳 := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ
  obtain ⟨hs1, hbd1⟩ := abs_tsum_sub_kernel_mul_le (P := P) (μ := ν) (π := π) k
  have hpt2 (x : 𝒳) : |νk.real {x} ^ 2 - π.real {x} ^ 2| ≤ 2 * |νk.real {x} - π.real {x}| := by
    rw [show νk.real {x} ^ 2 - π.real {x} ^ 2 =
      (νk.real {x} + π.real {x}) * (νk.real {x} - π.real {x}) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_of_nonneg (add_nonneg measureReal_nonneg
      measureReal_nonneg)).trans_le ((add_le_add measureReal_le_one measureReal_le_one).trans_eq
        one_add_one_eq_two)) (abs_nonneg _)
  have hsum2 : Summable fun x : 𝒳 ↦ |νk.real {x} ^ 2 - π.real {x} ^ 2| :=
    (summable_abs_measureReal_singleton_sub.mul_left 2).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt2
  have hbd2 : |∑' x : 𝒳, (νk.real {x} ^ 2 - π.real {x} ^ 2)| ≤ 2 * C * ρ ^ (i - 1 + k) := by
    refine (abs_tsum_le_tsum_abs hsum2).trans ((hsum2.tsum_le_tsum hpt2
      (summable_abs_measureReal_singleton_sub.mul_left 2)).trans ?_)
    rw [tsum_mul_left, ← tvDist_eq_tsum_abs_singleton, mul_assoc]
    exact mul_le_mul_of_nonneg_left (tvDist_pow_comp_le_of_tvDist hC hρ0 htv μ _) zero_le_two
  rw [← (summable_variance_lookAheadContrib_of_isMarkovScheme hX k hi).tsum_sub
    (summable_ptLagCov hπ k 0)]
  simp_rw [show ∀ x : 𝒳, Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q] - ptLagCov P π k 0 x =
      (∑' y : 𝒳, (ν.real {y} - π.real {y}) * lookAheadContrib P k x y ^ 2) -
        (νk.real {x} ^ 2 - π.real {x} ^ 2) from fun x ↦ by
    rw [variance_lookAheadContrib_of_isMarkovScheme hX k hi x, ptLagCov_zero hπ k x,
      tsum_sub_measureReal_mul ν π fun _ ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_one₀ (lookAheadContrib_nonneg _ _ _ _) (lookAheadContrib_le_one _ _ _ _))]
    change (∑' y, ν.real {y} * _ - νk.real {x} ^ 2) - (∑' y, π.real {y} * _ - π.real {x} ^ 2) = _
    ring, hs1.tsum_sub ((summable_measureReal_sq νk).sub (summable_measureReal_sq π))]
  exact (abs_sub _ _).trans (add_le_add
    (hbd1.trans (tvDist_pow_comp_le_of_tvDist hC hρ0 htv μ (i - 1))) hbd2)

private lemma off_cov_diff_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (htv : ∀ (j : ℕ) (y : 𝒳), tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    |(∑' x : 𝒳, cov[fun ω ↦ lookAheadContrib P k x (X i ω),
          fun ω ↦ lookAheadContrib P k x (X j ω); Q]) - (∑' x : 𝒳, ptLagCov P π k (j - i) x)| ≤
      C ^ 2 * ρ ^ (j - 1 + k) + C * ρ ^ (j - 1 + k) := by
  let ν : Measure 𝒳 := (P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ
  let νik : Measure 𝒳 := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ
  let νjk : Measure 𝒳 := (P ^ (j - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ
  let Δ₁ : 𝒳 → ℝ := fun x ↦ ∑' y : 𝒳, (ν.real {y} - π.real {y}) * lookAheadContrib P k x y *
    (lookAheadContrib P (j - i + k) x y - π.real {x})
  let Δ₂ : 𝒳 → ℝ := fun x ↦ νik.real {x} * (νjk.real {x} - π.real {x})
  have hsplit_pt (x : 𝒳) : cov[fun ω ↦ lookAheadContrib P k x (X i ω),
        fun ω ↦ lookAheadContrib P k x (X j ω); Q] - ptLagCov P π k (j - i) x = Δ₁ x - Δ₂ x := by
    rw [cov_lookAheadContrib_of_isMarkovScheme hX k hi hij.le x,
      ptLagCov_eq_tsum_sub hπ k (j - i) x]
    have hs (η : Measure 𝒳) [IsFiniteMeasure η] {φ : 𝒳 → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :=
      summable_lookAheadContrib_mul (η := η) P k x hφ
    have hpi : ∀ _ : 𝒳, |π.real {x}| ≤ 1 := fun _ ↦
      (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
    have hν1 := hs ν (abs_lookAheadContrib_le_one P (j - i + k) x); have hν2 := hs ν hpi
    have hπ1 := hs π (abs_lookAheadContrib_le_one P (j - i + k) x); have hπ2 := hs π hpi
    have hrew : Δ₁ x = ∑' y : 𝒳,
        ((ν.real {y} * lookAheadContrib P k x y * lookAheadContrib P (j - i + k) x y -
          ν.real {y} * lookAheadContrib P k x y * π.real {x}) -
        (π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (j - i + k) x y -
          π.real {y} * lookAheadContrib P k x y * π.real {x})) := tsum_congr fun _ ↦ by ring
    rw [hrew, (hν1.sub hν2).tsum_sub (hπ1.sub hπ2), hν1.tsum_sub hν2, hπ1.tsum_sub hπ2,
      tsum_mul_right, tsum_mul_right, ← pow_add_comp_apply_singleton_real P μ (i - 1) k x,
      tsum_lookAheadContrib_pi hπ k x, sq]
    dsimp only [Δ₂, ν, νik, νjk]; ring
  obtain ⟨hΔ1_sum, hΔ1_bd⟩ := abs_tsum_delta1_le htv ν k (j - i)
  have hpt2 (x : 𝒳) : |Δ₂ x| ≤ |νjk.real {x} - π.real {x}| := by
    dsimp only [Δ₂]; rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one
  have hsum2 : Summable fun x : 𝒳 ↦ |Δ₂ x| :=
    summable_abs_measureReal_singleton_sub.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt2
  have hΔ2_bd : |∑' x : 𝒳, Δ₂ x| ≤ C * ρ ^ (j - 1 + k) := by
    refine (abs_tsum_le_tsum_abs hsum2).trans ((hsum2.tsum_le_tsum hpt2
      summable_abs_measureReal_singleton_sub).trans ?_)
    rw [← tvDist_eq_tsum_abs_singleton]; exact tvDist_pow_comp_le_of_tvDist hC hρ0 htv μ _
  have hΔ1_bd' : |∑' x : 𝒳, Δ₁ x| ≤ C ^ 2 * ρ ^ (j - 1 + k) := by
    refine hΔ1_bd.trans ((mul_le_mul_of_nonneg_left
      (tvDist_pow_comp_le_of_tvDist hC hρ0 htv μ (i - 1)) (by positivity)).trans_eq ?_)
    rw [show j - 1 + k = (j - i + k) + (i - 1) by omega, pow_add]; ring
  rw [← (summable_cov_lookAheadContrib_of_isMarkovScheme hX k hi hij.le).tsum_sub
    (summable_ptLagCov hπ k (j - i))]
  simp_rw [hsplit_pt]; rw [hΔ1_sum.tsum_sub hsum2.of_abs]
  exact (abs_sub _ _).trans (add_le_add hΔ1_bd' hΔ2_bd)

/-- **Remark 2.2 (`rem:uniformity-initial-distribution`), variance part**: under uniform ergodicity
and invariance of `π`, there exists an explicit error sequence `E : ℕ → ℝ` depending only on
`P, π, k` (and independent of `μ, Ω, X, Q`) with `Tendsto E atTop (𝓝 0)` such that
`|totalVariance (lookAheadEst P X k n) Q - n⁻¹ * ∑' x, asymptoticVarPt P π k x| ≤ n⁻¹ * E n`
for all `0 < n` and all `IsMarkovScheme X μ P Q`. -/
theorem rem_2_2_uniform_variance_bound {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (k : ℕ) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
        {X : ℕ → Ω → 𝒳} {Q : Measure Ω}, IsMarkovScheme X μ P Q → ∀ n : ℕ, 0 < n →
          |totalVariance (lookAheadEst P X k n) Q -
            (n : ℝ)⁻¹ * ∑' x : 𝒳, asymptoticVarPt P π k x| ≤ (n : ℝ)⁻¹ * E n := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  let X₀ : ℕ → (ℕ → 𝒳) → 𝒳 := fun m ω ↦ ω (m - 1); let Q₀ := markovChainLaw π P
  have hX₀ : IsMarkovScheme X₀ π P Q₀ := isMarkovScheme_iff.mpr ProbabilityTheory.HasLaw.id
  let M : ℝ := C / (1 - ρ) + 2 * C * ρ ^ k / (1 - ρ) + 2 * (C ^ 2 + C) * ρ ^ (k + 1) / (1 - ρ) ^ 2
  let e_stat : ℕ → ℝ := fun n ↦
    |(n : ℝ) * totalVariance (lookAheadEst P X₀ k n) Q₀ - ∑' x : 𝒳, asymptoticVarPt P π k x|
  let E : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * M + e_stat n
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, e_stat, sub_self, abs_zero, add_zero] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const M).add
        ((tendsto_mul_totalVariance_of_isMarkovScheme hP hπ hX₀ k).sub_const
          (∑' x : 𝒳, asymptoticVarPt P π k x)).abs
  refine ⟨E, hE_lim, fun {_} _ {μ} _ {X} {Q} hX n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstat_err : |totalVariance (lookAheadEst P X₀ k n) Q₀ -
      (n : ℝ)⁻¹ * ∑' x : 𝒳, asymptoticVarPt P π k x| = (n : ℝ)⁻¹ * e_stat n := by
    dsimp only [e_stat]; rw [← abs_of_pos (inv_pos.mpr hn_pos), ← abs_mul,
      abs_of_pos (inv_pos.mpr hn_pos)]; congr 1; field_simp [hn_pos.ne']
  let DX := ∑ i ∈ Finset.Icc 1 n, ∑' x : 𝒳, Var[fun ω ↦ lookAheadContrib P k x (X i ω); Q]
  let OX := ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, ∑' x : 𝒳,
    cov[fun ω ↦ lookAheadContrib P k x (X i ω), fun ω ↦ lookAheadContrib P k x (X j ω); Q]
  let D₀ := ∑ i ∈ Finset.Icc 1 n, ∑' x : 𝒳, ptLagCov P π k 0 x
  let O₀ := ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, ∑' x : 𝒳, ptLagCov P π k (j - i) x
  have hdiag_sum : |DX - D₀| ≤ C / (1 - ρ) + 2 * C * ρ ^ k / (1 - ρ) := by
    have hgeom : ∑ i ∈ Finset.Icc 1 n, ρ ^ (i - 1) ≤ (1 - ρ)⁻¹ := by
      rw [sum_Icc_sub_one_eq_range]; exact ((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum
        (Finset.range n) fun _ _ ↦ pow_nonneg hρ0 _).trans_eq (tsum_geometric_of_lt_one hρ0 hρ1)
    dsimp only [DX, D₀]; rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
      diag_var_diff_le_of_tvDist hπ hC.le hρ0 htv hX k (Finset.mem_Icc.mp hi).1)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ i ∈ Finset.Icc 1 n, 2 * C * ρ ^ (i - 1 + k) =
        2 * C * ρ ^ k * ∑ i ∈ Finset.Icc 1 n, ρ ^ (i - 1) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring]
    simp only [div_eq_mul_inv]; exact add_le_add (mul_le_mul_of_nonneg_left hgeom hC.le)
      (mul_le_mul_of_nonneg_left hgeom (by positivity))
  have hoff_sum : |OX - O₀| ≤ (C ^ 2 + C) * ρ ^ (k + 1) / (1 - ρ) ^ 2 := by
    have hgeom2 : ∑ j ∈ Finset.Icc 1 n, ((j - 1 : ℕ) : ℝ) * ρ ^ (j - 1) ≤ ρ / (1 - ρ) ^ 2 := by
      rw [sum_Icc_sub_one_eq_range n (fun m ↦ (m : ℝ) * ρ ^ m)]
      have hh := hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hρ0] using hρ1)
      exact (hh.summable.sum_le_tsum (Finset.range n) fun m _ ↦ by positivity).trans_eq hh.tsum_eq
    dsimp only [OX, O₀]; simp_rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦
        off_cov_diff_le_of_tvDist hπ hC.le hρ0 htv hX k (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hj).1))).trans ?_
    rw [sum_Icc_Icc_succ_const n (fun j ↦ C ^ 2 * ρ ^ (j - 1 + k) + C * ρ ^ (j - 1 + k)),
      show ∑ j ∈ Finset.Icc 1 n, ((j - 1 : ℕ) : ℝ) *
          (C ^ 2 * ρ ^ (j - 1 + k) + C * ρ ^ (j - 1 + k)) =
        (C ^ 2 + C) * ρ ^ k * ∑ j ∈ Finset.Icc 1 n, ((j - 1 : ℕ) : ℝ) * ρ ^ (j - 1) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring]
    exact (mul_le_mul_of_nonneg_left hgeom2 (by positivity)).trans_eq (by rw [pow_succ]; ring)
  have hvar_diff : |totalVariance (lookAheadEst P X k n) Q -
      totalVariance (lookAheadEst P X₀ k n) Q₀| ≤ (n : ℝ)⁻¹ ^ 2 * M := by
    have hsplit : totalVariance (lookAheadEst P X k n) Q -
        totalVariance (lookAheadEst P X₀ k n) Q₀ =
        (n : ℝ)⁻¹ ^ 2 * (DX - D₀) + (2 * (n : ℝ)⁻¹ ^ 2) * (OX - O₀) := by
      rw [totalVariance_split_of_isMarkovScheme hX k n,
        totalVariance_split_of_isMarkovScheme hX₀ k n]
      change ((n : ℝ)⁻¹ ^ 2 * DX + 2 * (n : ℝ)⁻¹ ^ 2 * OX) - _ = _
      rw [show (∑ i ∈ Finset.Icc 1 n, ∑' x : 𝒳,
          Var[fun ω ↦ lookAheadContrib P k x (X₀ i ω); Q₀]) = D₀ from
          Finset.sum_congr rfl fun i hi ↦ tsum_congr fun x ↦ by
            rw [variance_lookAheadContrib_of_isMarkovScheme hX₀ k (Finset.mem_Icc.mp hi).1 x,
              ptLagCov_zero hπ k x, hπ.pow_comp _, hπ.pow_comp _],
        show (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc (i + 1) n, ∑' x : 𝒳,
          cov[fun ω ↦ lookAheadContrib P k x (X₀ i ω),
            fun ω ↦ lookAheadContrib P k x (X₀ j ω); Q₀]) = O₀ from
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ tsum_congr fun x ↦ by
            rw [cov_lookAheadContrib_of_isMarkovScheme hX₀ k (Finset.mem_Icc.mp hi).1
                (by have := (Finset.mem_Icc.mp hj).1; omega) x,
              ptLagCov_eq_tsum_sub hπ k (j - i) x, hπ.pow_comp _, hπ.pow_comp _,
              hπ.pow_comp _, sq]]
      ring
    rw [hsplit]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)⁻¹ ^ 2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hdiag_sum (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hoff_sum (by positivity))).trans_eq (by dsimp only [M]; ring)
  refine (abs_sub_le _ _ _).trans ((add_le_add hvar_diff hstat_err.le).trans_eq ?_)
  dsimp only [E]; rw [sq]; ring

/-- **Proposition 2.7 (`prop:variance-nonstationary-markov`)**: under uniform ergodicity and
`P.Invariant π`, for non-stationary Markovian data `IsMarkovScheme X μ P Q`,
`totalVariance (lookAheadEst P X k n) Q = n⁻¹ ∑_x σ_k^2(x) + o(n⁻¹)`. -/
theorem prop_2_7_variance_nonstationary_markov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k : ℕ) :
    (fun n : ℕ ↦
        totalVariance (lookAheadEst P X k n) Q - (n : ℝ)⁻¹ * ∑' x : 𝒳, asymptoticVarPt P π k x)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  obtain ⟨E, hE_lim, hE_bd⟩ := rem_2_2_uniform_variance_bound hP hπ k
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [(tendsto_order.mp hE_lim).2 c hc, eventually_ge_atTop 1] with n hEn h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (hE_bd hX n h1).trans ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_comm c]
  exact mul_le_mul_of_nonneg_left hEn.le (by positivity)

/-- Scaled total variance convergence `n * totalVariance → ∑' x, asymptoticVarPt P π k x` under
non-stationary `IsMarkovScheme X μ P Q`. -/
theorem tendsto_mul_totalVariance_of_nonstationary_markov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * totalVariance (lookAheadEst P X k n) Q) atTop
      (𝓝 (∑' x : 𝒳, asymptoticVarPt P π k x)) := by
  obtain ⟨E, hE_lim, hE_bd⟩ := rem_2_2_uniform_variance_bound hP hπ k
  have hdiff : Tendsto (fun n : ℕ ↦
      (n : ℝ) * totalVariance (lookAheadEst P X k n) Q - ∑' x : 𝒳, asymptoticVarPt P π k x)
      atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        hE_lim
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [sub_zero, Real.norm_eq_abs, show (n : ℝ) * totalVariance (lookAheadEst P X k n) Q -
        ∑' x : 𝒳, asymptoticVarPt P π k x = (n : ℝ) * (totalVariance (lookAheadEst P X k n) Q -
        (n : ℝ)⁻¹ * ∑' x : 𝒳, asymptoticVarPt P π k x) by field_simp [hn_pos.ne'],
      abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left (hE_bd hX n hn) hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne'])
  simpa only [zero_add, sub_add_cancel] using hdiff.add_const (∑' x : 𝒳, asymptoticVarPt P π k x)

/-- Non-stationary asymptotic MSE under `IsMarkovScheme X μ P Q`:
`asymptoticMSE (lookAheadEst P X k) π Q = ENNReal.ofReal (∑' x, σ_k^2(x))`. -/
theorem asymptoticMSE_lookAheadEst_eq_of_nonstationary_markov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k : ℕ) :
    asymptoticMSE (fun n x ↦ lookAheadEst P X k n x) π Q =
      ENNReal.ofReal (∑' x : 𝒳, asymptoticVarPt P π k x) := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hmse_eq (n : ℕ) : totalMSE (lookAheadEst P X k n) π Q =
      totalSqBias (lookAheadEst P X k n) π Q + totalVariance (lookAheadEst P X k n) Q :=
    totalMSE_eq_totalSqBias_add_totalVariance (fun x ↦ memLp_lookAheadEst k n x fun i hi ↦
        (hX.hasLaw_of_one_le (Finset.mem_Icc.mp hi).1).aemeasurable)
      (summable_sq_pointwiseBias_lookAheadEst_of_isMarkovScheme hX k n)
      (summable_variance_lookAheadEst_of_isMarkovScheme hX k n)
  have hbias_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * totalSqBias (lookAheadEst P X k n) π Q)
      atTop (𝓝 0) := by
    obtain ⟨B, _, hbd⟩ := rem_2_2_uniform_bias_bound hP k
    refine squeeze_zero' (g := fun n : ℕ ↦ B / (n : ℝ)) (.of_forall fun n ↦ mul_nonneg
      (Nat.cast_nonneg n) (by rw [totalSqBias_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _))
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat B)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left (hbd hX n hn) hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne'])
  have hmul_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * totalMSE (lookAheadEst P X k n) π Q)
      atTop (𝓝 (∑' x : 𝒳, asymptoticVarPt P π k x)) := by
    simp_rw [hmse_eq, mul_add]
    simpa only [zero_add] using
      hbias_lim.add (tendsto_mul_totalVariance_of_nonstationary_markov hP hπ hX k)
  rw [asymptoticMSE_def]; exact ((ENNReal.continuous_ofReal.tendsto _).comp hmul_lim).limsup_eq

end Proposition2_7

end Papers.arxiv_2610_04069
