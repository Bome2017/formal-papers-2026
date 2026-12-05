module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_06055.RateAnalysis

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Case-2 Disproof of Corollary 3 on the $n$-Fold $\mathrm{BEC}(1/2, 1/2)$ Product Channel

Formalization of the Case-2 disproof of Corollary 3 (`main.tex:417-425`) of Flamich and Hill,
*Singular Relative Entropy Coding with Bits-Back Rejection Sampling* (`arXiv:2604.06055v1`), under
standard Lean axioms.

On the $n$-fold i.i.d. binary erasure channel $\mathrm{BEC}(1/2, 1/2)$ ($\Delta = 1$):
- the channel is singular with witness $g_n(y) = 2^{\Gamma_n(y)}$ ($\Gamma_n(y)$ = number of
  unerased coordinates of $y$), $\Gamma_n \perp X^n$ with canonical law
  `ProbabilityTheory.binomial n ⟨1 / 2, _⟩`, mean $n / 2$, and entropy
  $H_2(\Gamma_n) \ge \frac{1}{2}\log_2 n$;
- Stage-2 GRS on every $\Gamma_n$-fiber accepts deterministically (`A m = 1`, `A i = 0` for
  $1 \le i < m$) and decodes $0$ bits (`bbrsDecodedBitCost A m = 0`);
- for arbitrary probability spaces `(Z n, μZ n)` and arbitrary index types `KType n` (including
  BBRS's infinite proposal streams `Z n = ℕ → Fin n → Option Bool` under `Measure.infinitePi` and
  unbounded hitting times `KType n = ℕ`), combining $R_{K,n} \ge H_2(\Gamma_n) \ge \frac{1}{2}
  \log_2 n$ and $R_{N,n} \ge n/2 + 1$ yields
  $\frac{L_n - n(1/2)}{\log_2 n} \ge \frac{1}{2} + \frac{1}{\log_2 n}$ ($n \ge 2$), refuting the
  claimed zero logarithmic redundancy limit of Corollary 3.

## Main declarations

- `becProductInputPMF`, `becProductChannelPMF`, `becProductKernel`, `becUnerasedCount`,
  `becBinomialGammaPMF`: $n$-fold $\mathrm{BEC}(1/2, 1/2)$ product channel and pushed-forward
  $\Gamma_n$ law.
- `becProductChannelPMF_map_becUnerasedCount_eq`, `becProduct_unerasedCount_law`,
  `becBinomialGammaPMF_mean`: $\Gamma_n \perp X^n$, exact `ProbabilityTheory.binomial` law, mean.
- `isSingularPMFChannel_becProduct`, `bbrsGammaFn_becProduct`, `becProduct_mutualInfoBits`:
  singularity, $\Gamma_n$ identity, and mutual information $I(X^n; Y^n) = n / 2$.
- `choose_div_two_pow_le_inv_sqrt`, `pmfEntropyBase_binomialHalf_ge`,
  `shannonEntropyBits_binomialHalf_ge`: Stirling-free central binomial and entropy lower bounds.
- `becProduct_stage2_zero_decoded_bits`, `corollary_bbrs_zero_log_redundancy_counterexample`,
  `corollary_bbrs_zero_log_redundancy_nonvacuity`: zero-bits-back on $\Gamma_n$-fibers, Case-2
  refutation of Corollary 3 on arbitrary probability spaces and index types, and explicit
  `Measure.infinitePi` + `ℕ` hitting-time + `dyadicGolombCode 0` non-vacuity witness.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Papers.arxiv_2604_06055
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2604_06055

/-! ### Part 1: $n$-Fold $\mathrm{BEC}(1/2, 1/2)$ Product Channel and $\Gamma_n$ Law -/

private lemma coe_half_eq_two_inv : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
  have h : (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by ext; push_cast; norm_num
  rw [h, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]

private lemma bernoulliHalf_toPMF_apply (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF b =
      (2 : ℝ≥0∞)⁻¹ := by
  cases b
  · rw [Measure.toPMF_apply, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem
      (⟨(1 / 2 : ℝ), by norm_num⟩ : unitInterval) (measurableSet_singleton false) (by decide) rfl]
    exact (congrArg ENNReal.ofNNReal (by ext; push_cast; norm_num : _ = (1 / 2 : ℝ≥0))).trans
      coe_half_eq_two_inv
  · rw [Measure.toPMF_apply, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
      (⟨(1 / 2 : ℝ), by norm_num⟩ : unitInterval) (measurableSet_singleton true) rfl (by decide)]
    exact (congrArg ENNReal.ofNNReal rfl).trans coe_half_eq_two_inv

private lemma becChannelHalf_apply_some_self (b : Bool) :
    becChannelPMF (1 / 2) b (some b) = (2 : ℝ≥0∞)⁻¹ := by
  rw [becChannelPMF_apply_some_self,
    show (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = 1 / 2 by ext; push_cast; norm_num]; exact coe_half_eq_two_inv

private lemma becChannelHalf_apply_none (b : Bool) :
    becChannelPMF (1 / 2) b none = (2 : ℝ≥0∞)⁻¹ := by
  rw [becChannelPMF_apply_none (1 / 2) (by norm_num)]; exact coe_half_eq_two_inv

/-- Input PMF of the $n$-fold i.i.d. $\mathrm{BEC}(1/2, 1/2)$ product channel, built directly on
`ProbabilityTheory.bernoulliMeasure`. -/
def becProductInputPMF (n : ℕ) : PMF (Fin n → Bool) :=
  PMF.pi fun _ : Fin n ↦
    (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF

/-- Pointwise evaluation of `becProductInputPMF`: every $x \in \mathrm{Bool}^n$ has mass
$2^{-n}$. -/
@[simp] lemma becProductInputPMF_apply (n : ℕ) (x : Fin n → Bool) :
    becProductInputPMF n x = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [becProductInputPMF, PMF.pi_apply]
  simp only [bernoulliHalf_toPMF_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Channel transition PMF of the $n$-fold $\mathrm{BEC}(1/2, 1/2)$ product channel. -/
def becProductChannelPMF (n : ℕ) (x : Fin n → Bool) : PMF (Fin n → Option Bool) :=
  PMF.pi fun i : Fin n ↦ becChannelPMF (1 / 2) (x i)

/-- Pointwise evaluation of `becProductChannelPMF`. -/
@[simp] lemma becProductChannelPMF_apply (n : ℕ) (x : Fin n → Bool) (y : Fin n → Option Bool) :
    becProductChannelPMF n x y = ∏ i : Fin n, becChannelPMF (1 / 2) (x i) (y i) := by
  rw [becProductChannelPMF, PMF.pi_apply]

/-- Measure-theoretic Markov kernel of the $n$-fold $\mathrm{BEC}(1/2, 1/2)$ product channel. -/
def becProductKernel (n : ℕ) : Kernel (Fin n → Bool) (Fin n → Option Bool) :=
  Kernel.ofFunOfCountable fun x ↦ (becProductChannelPMF n x).toMeasure

/-- Pointwise evaluation of `becProductKernel`. -/
@[simp] lemma becProductKernel_apply (n : ℕ) (x : Fin n → Bool) :
    becProductKernel n x = (becProductChannelPMF n x).toMeasure := by rw [becProductKernel]; rfl

/-- Number of unerased coordinates $i \in \mathrm{Fin}\ n$ with `(y i).isSome`, valued in
`Fin (n + 1)`. -/
def becUnerasedCount {n : ℕ} (y : Fin n → Option Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ (y i).isSome).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ (y i).isSome))⟩

/-- Underlying natural number value of `becUnerasedCount`. -/
@[simp] lemma becUnerasedCount_val {n : ℕ} (y : Fin n → Option Bool) :
    (becUnerasedCount y).val = (Finset.univ.filter fun i : Fin n ↦ (y i).isSome).card := by
  rw [becUnerasedCount]

/-- Marginal PMF of the unerased-symbol count $\Gamma_n$ pushed forward from the $n$-fold
$\mathrm{BEC}(1/2, 1/2)$ output distribution. -/
def becBinomialGammaPMF (n : ℕ) : PMF (Fin (n + 1)) :=
  ((becProductInputPMF n).bind (becProductChannelPMF n)).map becUnerasedCount

/-- Definitional unfolding of `becBinomialGammaPMF`. -/
lemma becBinomialGammaPMF_def (n : ℕ) :
    becBinomialGammaPMF n =
      ((becProductInputPMF n).bind (becProductChannelPMF n)).map becUnerasedCount := by
  rw [becBinomialGammaPMF]

/-! ### Part 2: Independence $\Gamma_n \perp X^n$, Canonical Binomial Law, and Mean -/

private def becOutputOfMask {n : ℕ} (x : Fin n → Bool) (s : Finset (Fin n)) :
    Fin n → Option Bool := fun i ↦ if i ∈ s then some (x i) else none

private lemma becOutputOfMask_injective {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (becOutputOfMask x) := fun s t hst ↦ by
  ext i; have hi := congrFun hst i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [becOutputOfMask, hs, ht] at hi ⊢

private lemma becUnerasedCount_becOutputOfMask {n : ℕ} (x : Fin n → Bool) (s : Finset (Fin n)) :
    (becUnerasedCount (becOutputOfMask x s)).val = s.card := by
  rw [becUnerasedCount_val, show (Finset.univ.filter fun i : Fin n ↦
    (becOutputOfMask x s i).isSome) =
      s by ext i; by_cases hi : i ∈ s <;> simp [becOutputOfMask, hi]]

private lemma becProductChannelPMF_becOutputOfMask {n : ℕ} (x : Fin n → Bool)
    (s : Finset (Fin n)) : becProductChannelPMF n x (becOutputOfMask x s) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [becProductChannelPMF_apply]
  have hc : ∀ i : Fin n, becChannelPMF (1 / 2) (x i) (becOutputOfMask x s i) = (2 : ℝ≥0∞)⁻¹ :=
    fun i ↦ by by_cases hi : i ∈ s <;> simp only [becOutputOfMask, hi, ↓reduceIte,
      becChannelHalf_apply_some_self, becChannelHalf_apply_none]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma becProductChannelPMF_eq_of_ne_zero {n : ℕ} {x : Fin n → Bool}
    {y : Fin n → Option Bool} (h : becProductChannelPMF n x y ≠ 0) :
    y = becOutputOfMask x (Finset.univ.filter fun i : Fin n ↦ (y i).isSome) ∧
      becProductChannelPMF n x y = (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hc : ∀ i : Fin n, becChannelPMF (1 / 2) (x i) (y i) ≠ 0 := by
    rw [becProductChannelPMF_apply] at h
    exact fun i ↦ Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hy : y = becOutputOfMask x (Finset.univ.filter fun i : Fin n ↦ (y i).isSome) := by
    ext i; cases hyi : y i with
    | none => simp [becOutputOfMask, hyi]
    | some b =>
      have hb : b = x i := by
        by_contra hne
        have hnot : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
        exact hc i (by rw [hyi, hnot, becChannelPMF_apply_some_not])
      simp [becOutputOfMask, hyi, hb]
  exact ⟨hy, hy ▸ becProductChannelPMF_becOutputOfMask x _⟩

private lemma binomialHalf_real_singleton (n k : ℕ) :
    (ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩).real {k} =
      (Nat.choose n k : ℝ) / (2 : ℝ) ^ n := by
  rw [ProbabilityTheory.binomial_real_singleton]
  by_cases hkn : k ≤ n
  · change (Nat.choose n k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) = _
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn,
      one_div, inv_pow, div_eq_mul_inv]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]; simp

private lemma binomialHalf_singleton (n k : ℕ) :
    ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩ {k} =
      (Nat.choose n k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ProbabilityTheory.binomial_singleton]
  have hr : (Nat.choose n k : ℝ) * (⟨(1 / 2 : ℝ), by norm_num⟩ : unitInterval) ^ k *
      (1 - (⟨(1 / 2 : ℝ), by norm_num⟩ : unitInterval)) ^ (n - k) =
      (Nat.choose n k : ℝ) / (2 : ℝ) ^ n := by
    simpa [ProbabilityTheory.binomial_real_singleton] using binomialHalf_real_singleton n k
  rw [hr, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.inv_pow]

private lemma becProductChannelPMF_map_val_apply (n : ℕ) (x : Fin n → Bool) (k : ℕ) :
    ((becProductChannelPMF n x).map (fun y ↦ (becUnerasedCount y).val)) k =
      (Nat.choose n k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [PMF.map_apply, tsum_fintype]
  have hsub : (((Finset.univ : Finset (Fin n)).powersetCard k).image (becOutputOfMask x)) ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub fun y _ hy ↦ by
    by_cases hky : k = (becUnerasedCount y).val
    · by_cases hp : becProductChannelPMF n x y = 0
      · simp [hp]
      · exfalso; obtain ⟨hmask, _⟩ := becProductChannelPMF_eq_of_ne_zero hp
        refine hy (Finset.mem_image.mpr ⟨Finset.univ.filter fun i ↦ (y i).isSome,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmask.symm⟩)
        rw [← becUnerasedCount_val, ← hky]
    · simp only [hky, ↓reduceIte]]
  rw [Finset.sum_image (fun a _ b _ h ↦ becOutputOfMask_injective x h)]
  refine (Finset.sum_congr rfl fun s hs ↦ by
    rw [becUnerasedCount_becOutputOfMask, (Finset.mem_powersetCard.mp hs).2,
      becProductChannelPMF_becOutputOfMask]).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [↓reduceIte]

/-- **Independence $\Gamma_n \perp X^n$ and Exact Canonical Binomial Law**: for every input
$x \in \mathrm{Bool}^n$, pushing `becProductChannelPMF n x` forward along `becUnerasedCount`
equals `ProbabilityTheory.binomial n ⟨1 / 2, _⟩` (independent of $x$). -/
theorem becProductChannelPMF_map_becUnerasedCount_eq (n : ℕ) (x : Fin n → Bool) :
    ((becProductChannelPMF n x).map (fun y ↦ (becUnerasedCount y).val)).toMeasure =
      ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩ :=
  Measure.ext_of_singleton fun k ↦ by
    rw [PMF.toMeasure_apply_singleton _ k (.singleton k), becProductChannelPMF_map_val_apply,
      binomialHalf_singleton]

private lemma becBinomialGammaPMF_map_val_apply (n k : ℕ) :
    ((becBinomialGammaPMF n).map Fin.val) k = (Nat.choose n k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [becBinomialGammaPMF_def, PMF.map_comp, PMF.map_bind, PMF.bind_apply]
  simp_rw [show ∀ x, ((becProductChannelPMF n x).map (Fin.val ∘ becUnerasedCount)) k =
    (Nat.choose n k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n from
    fun x ↦ becProductChannelPMF_map_val_apply n x k,
    ENNReal.tsum_mul_right, (becProductInputPMF n).tsum_coe, one_mul]

/-- **Exact Canonical Binomial Law of $\Gamma_n$**: the pushforward of `becBinomialGammaPMF n`
into $\mathbb{N}$ equals `ProbabilityTheory.binomial n ⟨1 / 2, _⟩`, and each point mass equals
$\binom{n}{k} / 2^n$. -/
theorem becProduct_unerasedCount_law (n : ℕ) :
    ((becBinomialGammaPMF n).map Fin.val).toMeasure =
        ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩ ∧
      ∀ k : Fin (n + 1),
        (becBinomialGammaPMF n k).toReal =
            (ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩).real {k.val} ∧
          (ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩).real {k.val} =
            (Nat.choose n k.val : ℝ) / (2 : ℝ) ^ n := by
  refine ⟨Measure.ext_of_singleton fun k ↦ by
    rw [PMF.toMeasure_apply_singleton _ k (.singleton k), becBinomialGammaPMF_map_val_apply,
      binomialHalf_singleton], fun k ↦ ?_⟩
  have hval : ((becBinomialGammaPMF n).map Fin.val) k.val = becBinomialGammaPMF n k := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Fin.ext_iff.not.mp hj, Ne.symm]
    · simp
  rw [binomialHalf_real_singleton, ← hval, becBinomialGammaPMF_map_val_apply, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    div_eq_mul_inv, inv_pow]
  exact ⟨rfl, rfl⟩

/-- Mean of `becBinomialGammaPMF n`: $\mathbb{E}[\Gamma_n] = n / 2$, proved directly via
`ProbabilityTheory.integral_of_hasLaw_binomial`. -/
theorem becBinomialGammaPMF_mean (n : ℕ) :
    (∑ k : Fin (n + 1), (becBinomialGammaPMF n k).toReal * (k.val : ℝ)) =
      (n : ℝ) * (1 / 2 : ℝ) := by
  have hlaw : ProbabilityTheory.HasLaw (fun k : Fin (n + 1) ↦ (k.val : ℝ))
      ((ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩).map (Nat.cast : ℕ → ℝ))
      (becBinomialGammaPMF n).toMeasure := ⟨Measurable.aemeasurable .of_discrete, by
    rw [show (fun k : Fin (n + 1) ↦ (k.val : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Fin.val from rfl,
      ← Measure.map_map .of_discrete .of_discrete,
      PMF.toMeasure_map (becBinomialGammaPMF n) (f := Fin.val) .of_discrete,
      (becProduct_unerasedCount_law n).1]⟩
  have hint := ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  rw [integral_fintype Integrable.of_finite] at hint
  have hsum : (∑ k : Fin (n + 1), (becBinomialGammaPMF n).toMeasure.real {k} • (k.val : ℝ)) =
      ∑ k : Fin (n + 1), (becBinomialGammaPMF n k).toReal * (k.val : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ k (.singleton k), smul_eq_mul]
  rw [hsum] at hint; linarith

/-! ### Part 3: Singularity, $\Gamma_n$ Identity, and Mutual Information -/

private lemma becSingleMarginal_apply (o : Option Bool) :
    (∑ b : Bool,
      (ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF b *
        becChannelPMF (1 / 2) b o) =
      if o.isSome then (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ else (2 : ℝ≥0∞)⁻¹ := by
  cases o with
  | none =>
    simp only [Fintype.sum_bool, bernoulliHalf_toPMF_apply, becChannelHalf_apply_none,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hnn : ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by
      ext; push_cast; norm_num
    simpa [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] using
      congrArg ENNReal.ofNNReal hnn
  | some c =>
    cases c <;> simp only [Fintype.sum_bool, bernoulliHalf_toPMF_apply, Option.isSome_some,
      ↓reduceIte, becChannelHalf_apply_some_self,
      show becChannelPMF (1 / 2) false (some true) = 0 from becChannelPMF_apply_some_not _ false,
      show becChannelPMF (1 / 2) true (some false) = 0 from becChannelPMF_apply_some_not _ true,
      mul_zero, add_zero, zero_add]

private lemma becProductMarginalPMF_apply (n : ℕ) (y : Fin n → Option Bool) :
    ((becProductInputPMF n).bind (becProductChannelPMF n)) y =
      (2 : ℝ≥0∞)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ (becUnerasedCount y).val := by
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [show ∀ x : Fin n → Bool, becProductInputPMF n x * becProductChannelPMF n x y =
    ∏ i : Fin n, ((ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF
      (x i) * becChannelPMF (1 / 2) (x i) (y i)) from fun x ↦ by
    rw [becProductInputPMF, becProductChannelPMF, PMF.pi_apply, PMF.pi_apply,
      Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun i b ↦ (ProbabilityTheory.bernoulliMeasure true false
    ⟨(1 / 2 : ℝ), by norm_num⟩).toPMF b * becChannelPMF (1 / 2) b (y i))]
  simp_rw [becSingleMarginal_apply]
  have hsplit : (∏ i : Fin n,
      if (y i).isSome then (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ else (2 : ℝ≥0∞)⁻¹) =
      (∏ _i : Fin n, (2 : ℝ≥0∞)⁻¹) * ∏ i : Fin n, if (y i).isSome then (2 : ℝ≥0∞)⁻¹ else 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const, becUnerasedCount_val]

private lemma becProductMarginalPMF_ne_zero (n : ℕ) (y : Fin n → Option Bool) :
    ((becProductInputPMF n).bind (becProductChannelPMF n)) y ≠ 0 := by
  rw [becProductMarginalPMF_apply]
  exact mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))

/-- The $n$-fold $\mathrm{BEC}(1/2, 1/2)$ product channel is singular in both `PMF` and
measure-theoretic senses, with witness $g_n(y) = 2^{\mathrm{becUnerasedCount}(y)}$. -/
theorem isSingularPMFChannel_becProduct (n : ℕ) :
    IsSingularPMFChannelWith (becProductInputPMF n) (becProductChannelPMF n)
        (fun y ↦ (2 : ℝ) ^ (becUnerasedCount y).val) ∧
      IsSingularPMFChannel (becProductInputPMF n) (becProductChannelPMF n) ∧
      IsSingularChannelWith (becProductInputPMF n).toMeasure (becProductKernel n)
        (fun y ↦ ENNReal.ofReal ((2 : ℝ) ^ (becUnerasedCount y).val)) ∧
      IsSingularChannel (becProductInputPMF n).toMeasure (becProductKernel n) := by
  have hw : IsSingularPMFChannelWith (becProductInputPMF n) (becProductChannelPMF n)
      (fun y ↦ (2 : ℝ) ^ (becUnerasedCount y).val) := fun x y _ hxy ↦ by
    obtain ⟨_, hval⟩ := becProductChannelPMF_eq_of_ne_zero hxy
    rw [hval, becProductMarginalPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, inv_pow,
      div_mul_eq_div_div, div_self (inv_ne_zero (by positivity)), one_div, inv_inv]
  have hmeas : IsSingularChannelWith (becProductInputPMF n).toMeasure (becProductKernel n)
      (fun y ↦ ENNReal.ofReal ((2 : ℝ) ^ (becUnerasedCount y).val)) := by
    rw [becProductKernel]; exact isSingularChannelWith_of_isSingularPMFChannelWith hw
  exact ⟨hw, ⟨_, hw⟩, hmeas, ⟨_, hmeas⟩⟩

/-- For $\Delta = 1$ and witness $g_n(y) = 2^{\mathrm{becUnerasedCount}(y)}$, the BBRS quantized
log-density equals $\mathrm{becUnerasedCount}(y)$ pointwise. -/
theorem bbrsGammaFn_becProduct (n : ℕ) (y : Fin n → Option Bool) :
    bbrsGammaFn 1 (fun z ↦ (2 : ℝ) ^ (becUnerasedCount z).val) y =
      ((becUnerasedCount y).val : ℝ) := by
  change deltaQuantizer 1 (binaryLog ((2 : ℝ) ^ (becUnerasedCount y).val)) = _
  rw [binaryLog_pow_two, deltaQuantizer_def, div_one, one_mul, Int.floor_natCast, Int.cast_natCast]

/-- Exact base-2 mutual information $I(X^n; Y^n) = n / 2$ of the $n$-fold
$\mathrm{BEC}(1/2, 1/2)$ product channel. -/
theorem becProduct_mutualInfoBits (n : ℕ) :
    channelMutualInfoBits (becProductInputPMF n).toMeasure (becProductKernel n) =
      (n : ℝ) * (1 / 2 : ℝ) := by
  let pX := becProductInputPMF n; let W := becProductChannelPMF n
  let pY := pX.bind W; let κ := becProductKernel n
  have _ : IsMarkovKernel κ :=
    ⟨fun x ↦ by change IsProbabilityMeasure (W x).toMeasure; infer_instance⟩
  set ρ := pX.toMeasure ⊗ₘ κ; have hfst := Measure.fst_compProd pX.toMeasure κ
  have hsnd : ρ.snd = pY.toMeasure := Measure.ext_of_singleton fun y ↦ by
    rw [Measure.snd_apply (.singleton y), Measure.compProd_apply (measurable_snd (.singleton y)),
      lintegral_fintype, pY.toMeasure_apply_singleton y (.singleton y), PMF.bind_apply,
        tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [pX.toMeasure_apply_singleton x (.singleton x),
        show Prod.mk x ⁻¹' (Prod.snd ⁻¹' {y}) = ({y} : Set (Fin n → Option Bool)) by ext z; simp,
        show κ x {y} = (W x).toMeasure {y} from rfl,
        (W x).toMeasure_apply_singleton y (.singleton y), mul_comm]
  have hρ_sing : ∀ p : (Fin n → Bool) × (Fin n → Option Bool), ρ {p} = pX p.1 * W p.1 p.2 := by
    rintro ⟨x, y⟩
    rw [Measure.compProd_apply (.singleton _), lintegral_fintype, Finset.sum_eq_single x]
    · rw [pX.toMeasure_apply_singleton x (.singleton x),
        show Prod.mk x ⁻¹' {(x, y)} = ({y} : Set (Fin n → Option Bool)) by
          ext z; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, true_and],
        show κ x {y} = (W x).toMeasure {y} from rfl,
        (W x).toMeasure_apply_singleton y (.singleton y), mul_comm]
    · intro x' _ hx'
      rw [show Prod.mk x' ⁻¹' {(x, y)} = (∅ : Set (Fin n → Option Bool)) by
        ext z; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_empty_iff_false,
          iff_false, not_and]; exact fun h ↦ absurd h hx', measure_empty, zero_mul]
    · simp
  have hprod_sing : ∀ p : (Fin n → Bool) × (Fin n → Option Bool),
      (ρ.fst.prod ρ.snd) {p} = pX p.1 * pY p.2 := fun ⟨x, y⟩ ↦ by
    rw [hfst, hsnd, ← Set.singleton_prod_singleton, Measure.prod_prod,
      pX.toMeasure_apply_singleton x (.singleton x), pY.toMeasure_apply_singleton y (.singleton y)]
  have hpX_ne : ∀ x : Fin n → Bool, pX x ≠ 0 := fun x ↦ by
    rw [show pX x = (2 : ℝ≥0∞)⁻¹ ^ n from becProductInputPMF_apply n x]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hprod_ne : ∀ p, (ρ.fst.prod ρ.snd) {p} ≠ 0 := fun p ↦ by
    rw [hprod_sing]; exact mul_ne_zero (hpX_ne p.1) (becProductMarginalPMF_ne_zero n p.2)
  have hsing := (isSingularPMFChannel_becProduct n).1
  have hsum : (∑ p : (Fin n → Bool) × (Fin n → Option Bool),
      ρ.real {p} * Real.log (ρ.real {p} / (ρ.fst.prod ρ.snd).real {p})) =
      ((n : ℝ) * (1 / 2 : ℝ)) * Real.log 2 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y, ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / (ρ.fst.prod ρ.snd).real
        {(x, y)}) = (pX x).toReal * (W x y).toReal * (((becUnerasedCount y).val : ℝ) * Real.log 2)
          :=
      fun x y ↦ by
        rw [Measure.real, Measure.real, hρ_sing, hprod_sing, ENNReal.toReal_mul, ENNReal.toReal_mul]
        by_cases hxy : W x y = 0
        · simp [hxy]
        · rw [mul_div_mul_left _ _ (ENNReal.toReal_pos (hpX_ne x) (pX.apply_ne_top x)).ne',
            hsing x y (hpX_ne x) hxy, Real.log_pow]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hy : ∀ y, (∑ x : Fin n → Bool, (pX x).toReal * (W x y).toReal *
        (((becUnerasedCount y).val : ℝ) * Real.log 2)) =
        ((pY y).toReal * ((becUnerasedCount y).val : ℝ)) * Real.log 2 := fun y ↦ by
      rw [← Finset.sum_mul, ← mul_assoc]; congr 2
      rw [show pY y = ∑ x : Fin n → Bool, pX x * W x y by rw [PMF.bind_apply, tsum_fintype],
        ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (pX.apply_ne_top x) ((W x).apply_ne_top y)]
      exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul.symm
    simp_rw [hy, ← Finset.sum_mul]; congr 1; rw [← becBinomialGammaPMF_mean n]
    refine (Finset.sum_fiberwise_of_maps_to (g := becUnerasedCount)
      (fun _ _ ↦ Finset.mem_univ _) _).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hmap : (becBinomialGammaPMF n k).toReal =
        ∑ y ∈ Finset.univ.filter (fun y ↦ becUnerasedCount y = k), (pY y).toReal := by
      rw [becBinomialGammaPMF_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
        split_ifs <;> [exact pY.apply_ne_top y; exact ENNReal.zero_ne_top], Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases h : becUnerasedCount y = k
        · simp only [h, ↓reduceIte]; rfl
        · simp only [h, Ne.symm h, ↓reduceIte, ENNReal.toReal_zero]
    rw [hmap, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [channelMutualInfoBits_def, mutualInfoBits_def, InformationTheory.mutualInfo_def,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right, hsum, ENNReal.toReal_ofReal (by positivity),
    mul_div_cancel_right₀ _ hlog2.ne']

/-! ### Part 4: Central Binomial Bound and $\mathrm{Bin}(n, 1/2)$ Entropy Lower Bound -/

private lemma central_binom_succ_eq (m : ℕ) :
    Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    simpa [show 2 * m + 1 - (m + 1) = m by omega] using
      (Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)).symm
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsymm]; ring

private lemma central_binom_sq_mul_le (m : ℕ) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (2 * m + 1) * Nat.choose (2 * m) m =
        Nat.choose (2 * m + 2) (m + 1) * (m + 1) := by
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        simpa [show 2 * m + 1 - (m + 1) = m by omega] using
          (Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)).symm
      have h1 := Nat.add_one_mul_choose_eq (2 * m) m; rw [hsymm] at h1
      rw [central_binom_succ_eq]; linarith
    have hsq := congrArg (· ^ 2) hstep
    have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have h1 : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) =
          4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]; nlinarith [hsq]
      have h3 : (2 * m + 3) * (2 * m + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      calc
        _ = 4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := h1
        _ ≤ 4 * ((2 * m + 3) * (2 * m + 1)) * 4 ^ (2 * m) := Nat.mul_le_mul_left _ ih
        _ ≤ 4 * (4 * (m + 1) ^ 2) * 4 ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h3)
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma mul_choose_sq_le_four_pow (n k : ℕ) : n * (Nat.choose n k) ^ 2 ≤ 4 ^ n := by
  refine (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.choose_le_middle k n) 2)).trans ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right m (by norm_num : 0 < 2)]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ (2 * m))).trans (central_binom_sq_mul_le m)
  · rw [show (2 * m + 1) / 2 = m by omega]
    have h4 : 4 * ((2 * m + 1) * (Nat.choose (2 * m + 1) m) ^ 2) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc
        _ = (2 * m + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, central_binom_succ_eq]; ring
        _ ≤ (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := central_binom_sq_mul_le (m + 1)
        _ = 4 * 4 ^ (2 * m + 1) := by rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-- Stirling-free uniform upper bound $\binom{n}{k} / 2^n \le 1 / \sqrt{n}$ for all $n \ge 1$ and
$k \in \mathbb{N}$. -/
theorem choose_div_two_pow_le_inv_sqrt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (Nat.choose n k : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : ((n * (Nat.choose n k) ^ 2 : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (mul_choose_sq_le_four_pow n k)
  push_cast at hle
  have hnat : (n : ℝ) * (Nat.choose n k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
    hle.trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul])
  have hsq : ((Nat.choose n k : ℝ) / (2 : ℝ) ^ n) ^ 2 ≤ (1 / Real.sqrt n) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le,
      div_le_div_iff₀ (by positivity) hn_pos, one_mul, mul_comm]; exact hnat
  exact le_of_sq_le_sq hsq (by positivity)

/-- Binary Shannon entropy lower bound $H_2(\Gamma_n) \ge \frac{1}{2} \log_2 n$ for
`becBinomialGammaPMF n` ($n \ge 1$). -/
theorem pmfEntropyBase_binomialHalf_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * binaryLog n ≤ InformationTheory.pmfEntropyBase 2 (becBinomialGammaPMF n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [pmfEntropyBase_def, Nat.cast_ofNat, binaryLog_eq_log_div_log_two, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  rw [show (1 / 2 : ℝ) * Real.log n =
    ∑ k : Fin (n + 1), (becBinomialGammaPMF n k).toReal * ((1 / 2 : ℝ) * Real.log n) by
      rw [← Finset.sum_mul, (becBinomialGammaPMF n).sum_toReal_eq_one, one_mul]]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set p := (becBinomialGammaPMF n k).toReal
  have hp_le : p ≤ 1 / Real.sqrt n := by
    have hlaw := (becProduct_unerasedCount_law n).2 k
    rw [show p = (Nat.choose n k.val : ℝ) / (2 : ℝ) ^ n from hlaw.1.trans hlaw.2]
    exact choose_div_two_pow_le_inv_sqrt n hn k.val
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hp_pos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hlog_le : Real.log p ≤ -((1 / 2 : ℝ) * Real.log n) :=
      (Real.log_le_log hp_pos hp_le).trans_eq (by
        rw [one_div, Real.log_inv, Real.log_sqrt hn_pos.le]; ring)
    rw [Real.negMulLog]; nlinarith

/-- Measure-theoretic binary Shannon entropy lower bound
$\mathrm{shannonEntropyBits}(\mathrm{Bin}(n, 1/2)) \ge \frac{1}{2} \log_2 n$ ($n \ge 1$). -/
theorem shannonEntropyBits_binomialHalf_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * binaryLog n ≤
      shannonEntropyBits (ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩) := by
  have heq : shannonEntropyBits (ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩) =
      InformationTheory.pmfEntropyBase 2 (becBinomialGammaPMF n) := by
    rw [← shannonEntropyBits_toMeasure_eq_pmfEntropyBase, shannonEntropyBits_def,
      shannonEntropyBits_def, InformationTheory.shannonEntropy_def,
      InformationTheory.shannonEntropy_def]
    congr 2
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ ?_,
      tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← ((becProduct_unerasedCount_law n).2 k).1, Measure.real,
          PMF.toMeasure_apply_singleton _ k (.singleton k)]
    · rw [Finset.mem_range, not_lt] at hk
      rw [binomialHalf_real_singleton, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        zero_div, Real.negMulLog_zero, ENNReal.ofReal_zero]
  rw [heq]; exact pmfEntropyBase_binomialHalf_ge n hn

/-! ### Part 5: Universal Zero-Bits-Back and Case-2 Disproof of Corollary 3 -/

/-- **Stage-2 Zero-Bits-Back on Every $\Gamma_n$-Fiber of $\mathrm{BEC}(1/2, 1/2)^{\otimes n}$**:
using `(pYn.toMeasure[|E]).rnDeriv pYn.toMeasure` on $E = \{y \mid \Gamma_n(y) = k_0\}$, Stage-2 GRS
accepts deterministically at the first hitting step $m$ (`A m = 1`, `A i = 0` for $1 \le i < m$)
and decodes $0$ bits. -/
theorem becProduct_stage2_zero_decoded_bits (n : ℕ) (k₀ : Fin (n + 1))
    (prop : ℕ → Fin n → Option Bool) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_hit : becUnerasedCount (prop m) = k₀)
    (hm_miss : ∀ i ∈ Finset.Ico 1 m, becUnerasedCount (prop i) ≠ k₀) :
    let pYn := (becProductInputPMF n).bind (becProductChannelPMF n)
    let g_n : (Fin n → Option Bool) → ℝ := fun y ↦ (2 : ℝ) ^ (becUnerasedCount y).val
    let E : Set (Fin n → Option Bool) := {y | bbrsGammaFn 1 g_n y = (k₀.val : ℝ)}
    let r_rn : (Fin n → Option Bool) → ℝ :=
      fun y ↦ ((pYn.toMeasure[|E]).rnDeriv pYn.toMeasure y).toReal
    let A : ℕ → ℝ := fun i ↦ grsAcceptProb pYn.toMeasure r_rn (i - 1) (prop i)
    A m = 1 ∧ (∀ i ∈ Finset.Ico 1 m, A i = 0) ∧
      bbrsStoppingProb A m = 1 ∧ bbrsDecodedBitCost A m = 0 := by
  intro pYn g_n E r_rn A
  have hmem : ∀ y : Fin n → Option Bool, y ∈ E ↔ becUnerasedCount y = k₀ := fun y ↦ by
    change bbrsGammaFn 1 g_n y = (k₀.val : ℝ) ↔ becUnerasedCount y = k₀
    rw [bbrsGammaFn_becProduct, Nat.cast_inj, Fin.ext_iff]
  exact bbrs_stage2_singular_zero_decoded_bits_rnDeriv_pmf pYn (Set.toFinite E).measurableSet
    prop hm1 ((hmem _).mpr hm_hit) (fun i hi h ↦ hm_miss i hi ((hmem _).mp h))
    (fun i _ ↦ becProductMarginalPMF_ne_zero n (prop i))

/-- **Case-2 Disproof of Corollary 3 (`main.tex:417-425`) on $\mathrm{BEC}(1/2, 1/2)^{\otimes n}$
($\Delta = 1$)**: on arbitrary probability spaces `(Z n, μZ n)` and arbitrary index types `KType n`
(covering in particular infinite i.i.d. proposal streams `Z n = ℕ → Fin n → Option Bool` under
`Measure.infinitePi` and unbounded hitting times `KType n = ℕ`), for any sequence of Stage-2
prefix-free index codes recovering $\Gamma_n$ almost surely with integrable expected codelength, the
channel is singular with $I(X^n; Y^n) = n / 2$, Stage-2 GRS yields $0$ decoded bits on every
$\Gamma_n$-fiber, and $L_n = R_{K,n} + R_{N,n}$ satisfies
$\frac{1}{2} + \frac{1}{\log_2 n} \le \frac{L_n - n(1/2)}{\log_2 n}$ ($n \ge 2$), refuting the
claimed zero asymptotic logarithmic redundancy limit. -/
theorem corollary_bbrs_zero_log_redundancy_counterexample
    {Z KType : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (μZ : ∀ n, Measure (Z n)) [∀ n, IsProbabilityMeasure (μZ n)]
    (K : ∀ n, Fin (n + 1) → Z n → KType n)
    (recover : ∀ n, Z n → KType n → Fin (n + 1))
    (hrec : ∀ n, ∀ᵐ z ∂(μZ n), ∀ k : Fin (n + 1), recover n z (K n k z) = k)
    (encK : ∀ n, KType n → Z n → List Bool)
    (hpf : ∀ n, ∀ᵐ z ∂(μZ n), InformationTheory.IsPrefixFreeCode (fun m ↦ encK n m z))
    (hint_K : ∀ n, Integrable
      (fun z : Z n ↦ ∑ k : Fin (n + 1),
        (becBinomialGammaPMF n k).toReal * ((encK n (K n k z) z).length : ℝ)) (μZ n)) :
    let R_K : ℕ → ℝ := fun n ↦
      ∫ z : Z n, (∑ k : Fin (n + 1),
        (becBinomialGammaPMF n k).toReal * ((encK n (K n k z) z).length : ℝ)) ∂(μZ n)
    let R_N : ℕ → ℝ := fun n ↦
      ∑ k : Fin (n + 1),
        (ProbabilityTheory.binomial n ⟨(1 / 2 : ℝ), by norm_num⟩).real {k.val} *
          geomCrossEntropyBits (bbrsUpperBound 1 (k.val : ℝ) 1)
            (bbrsUpperBoundGamma 1 (k.val : ℝ))
    let L : ℕ → ℝ := fun n ↦ R_K n + R_N n
    (∀ n : ℕ, IsSingularPMFChannel (becProductInputPMF n) (becProductChannelPMF n) ∧
        IsSingularChannel (becProductInputPMF n).toMeasure (becProductKernel n)) ∧
      (∀ n : ℕ, channelMutualInfoBits (becProductInputPMF n).toMeasure (becProductKernel n) =
        (n : ℝ) * (1 / 2 : ℝ)) ∧
      (∀ (n : ℕ) (k₀ : Fin (n + 1)) (prop : ℕ → Fin n → Option Bool) (m : ℕ),
        1 ≤ m → becUnerasedCount (prop m) = k₀ →
          (∀ i ∈ Finset.Ico 1 m, becUnerasedCount (prop i) ≠ k₀) →
          let pYn := (becProductInputPMF n).bind (becProductChannelPMF n)
          let g_n : (Fin n → Option Bool) → ℝ := fun y ↦ (2 : ℝ) ^ (becUnerasedCount y).val
          let E : Set (Fin n → Option Bool) := {y | bbrsGammaFn 1 g_n y = (k₀.val : ℝ)}
          let r_rn : (Fin n → Option Bool) → ℝ :=
            fun y ↦ ((pYn.toMeasure[|E]).rnDeriv pYn.toMeasure y).toReal
          let A : ℕ → ℝ := fun i ↦ grsAcceptProb pYn.toMeasure r_rn (i - 1) (prop i)
          A m = 1 ∧ (∀ i ∈ Finset.Ico 1 m, A i = 0) ∧ bbrsDecodedBitCost A m = 0) ∧
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * binaryLog n ≤ R_K n) ∧
      (∀ n : ℕ, (n : ℝ) * (1 / 2 : ℝ) + 1 ≤ R_N n) ∧
      (∀ n : ℕ, 2 ≤ n →
        (1 / 2 : ℝ) + 1 / binaryLog n ≤ (L n - (n : ℝ) * (1 / 2 : ℝ)) / binaryLog n) ∧
      ¬ Tendsto (fun n : ℕ ↦ (L n - (n : ℝ) * (1 / 2 : ℝ)) / binaryLog n) atTop (nhds 0) ∧
      ¬ asymptoticLogRedundancy (1 / 2 : ℝ) (fun n ↦ L n / (n : ℝ)) 0 := by
  intro R_K R_N L
  have hRK : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * binaryLog n ≤ R_K n := fun n hn ↦ by
    have hae : ∀ᵐ z ∂(μZ n), (1 / 2 : ℝ) * binaryLog n ≤
        ∑ k : Fin (n + 1),
          (becBinomialGammaPMF n k).toReal * ((encK n (K n k z) z).length : ℝ) := by
      filter_upwards [hrec n, hpf n] with z hrec_z hpf_z
      have hc_z : InformationTheory.IsPrefixFreeCode
          (fun k : Fin (n + 1) ↦ encK n (K n k z) z) :=
        isPrefixFreeCode_iff_forall_prefix.mpr fun k₁ k₂ hpre ↦ by
          have hK := isPrefixFreeCode_iff_forall_prefix.mp hpf_z _ _ hpre
          rw [← hrec_z k₁, ← hrec_z k₂, hK]
      have hcode : InformationTheory.pmfEntropyBase 2 (becBinomialGammaPMF n) ≤
          ∑ k : Fin (n + 1),
            (becBinomialGammaPMF n k).toReal * ((encK n (K n k z) z).length : ℝ) := by
        simpa [Fintype.card_bool, expectedCodeLength_def] using
          hc_z.pmfEntropyBase_le_expectedCodeLength (by simp) (becBinomialGammaPMF n)
      exact (pmfEntropyBase_binomialHalf_ge n hn).trans hcode
    have hint_le := integral_mono_ae (integrable_const ((1 / 2 : ℝ) * binaryLog n)) (hint_K n) hae
    simpa [integral_const] using hint_le
  have hRN : ∀ n : ℕ, (n : ℝ) * (1 / 2 : ℝ) + 1 ≤ R_N n := fun n ↦ by
    have hsum : (n : ℝ) * (1 / 2 : ℝ) + 1 =
        ∑ k : Fin (n + 1), (becBinomialGammaPMF n k).toReal * ((k.val : ℝ) + 1) := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, becBinomialGammaPMF_mean,
        (becBinomialGammaPMF n).sum_toReal_eq_one]
    rw [hsum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [((becProduct_unerasedCount_law n).2 k).1]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hM₂ : 1 < bbrsUpperBoundGamma 1 (k.val : ℝ) := by
      rw [bbrsUpperBoundGamma_def]; exact Real.one_lt_rpow (by norm_num) (by positivity)
    have hM₁ : 1 ≤ bbrsUpperBound 1 (k.val : ℝ) 1 := by
      rw [bbrsUpperBound_def, div_one]; exact hM₂.le
    simpa [binaryLog_bbrsUpperBoundGamma] using binaryLog_le_geomCrossEntropyBits hM₁ hM₂
  have hred : ∀ n : ℕ, 2 ≤ n →
      (1 / 2 : ℝ) + 1 / binaryLog n ≤ (L n - (n : ℝ) * (1 / 2 : ℝ)) / binaryLog n := fun n hn ↦ by
    have hlog : 0 < binaryLog n := binaryLog_pos (by exact_mod_cast (by omega : 1 < n))
    have hnum : (1 / 2 : ℝ) * binaryLog n + 1 ≤ L n - (n : ℝ) * (1 / 2 : ℝ) := by
      dsimp only [L]; linarith [hRK n (by omega), hRN n]
    calc
      (1 / 2 : ℝ) + 1 / binaryLog n = ((1 / 2 : ℝ) * binaryLog n + 1) / binaryLog n := by
        field_simp [hlog.ne']
      _ ≤ (L n - (n : ℝ) * (1 / 2 : ℝ)) / binaryLog n := div_le_div_of_nonneg_right hnum hlog.le
  have hnot_lim : ¬ Tendsto (fun n : ℕ ↦ (L n - (n : ℝ) * (1 / 2 : ℝ)) / binaryLog n)
      atTop (nhds 0) := fun ht ↦ by
    have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto ht <| by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog : 0 < binaryLog n := binaryLog_pos (by exact_mod_cast (by omega : 1 < n))
      linarith [hred n hn, one_div_pos.mpr hlog]
    norm_num at hle
  have hnot_asymp : ¬ asymptoticLogRedundancy (1 / 2 : ℝ) (fun n ↦ L n / (n : ℝ)) 0 := by
    rw [asymptoticLogRedundancy_iff]; intro ht
    refine hnot_lim (ht.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [logRedundancySeq_def]; congr 1; field_simp [hn0]
  refine ⟨fun n ↦ ⟨(isSingularPMFChannel_becProduct n).2.1,
      (isSingularPMFChannel_becProduct n).2.2.2⟩,
    becProduct_mutualInfoBits, fun n k₀ prop m hm1 hhit hmiss ↦ ?_, hRK, hRN, hred, hnot_lim,
    hnot_asymp⟩
  obtain ⟨h1, h0, _, hcost⟩ := becProduct_stage2_zero_decoded_bits n k₀ prop hm1 hhit hmiss
  exact ⟨h1, h0, hcost⟩

private def becFirstHit (n : ℕ) (k₀ : Fin (n + 1)) (z : ℕ → Fin n → Option Bool) : ℕ :=
  @dite ℕ (∃ m : ℕ, 1 ≤ m ∧ becUnerasedCount (z m) = k₀)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun m ↦ 1 ≤ m ∧ becUnerasedCount (z m) = k₀) (Classical.decPred _) h)
    (fun _ ↦ 0)

private lemma becFirstHit_eq_succ_iff (n : ℕ) (k₀ : Fin (n + 1))
    (z : ℕ → Fin n → Option Bool) (j : ℕ) :
    becFirstHit n k₀ z = j + 1 ↔
      becUnerasedCount (z (j + 1)) = k₀ ∧
        ∀ i ∈ Finset.Ico 1 (j + 1), becUnerasedCount (z i) ≠ k₀ := by
  constructor
  · intro h
    dsimp only [becFirstHit] at h
    split_ifs at h with hex
    have hspec := @Nat.find_spec _ (Classical.decPred _) hex
    rw [h] at hspec
    refine ⟨hspec.2, fun i hi hEq ↦ ?_⟩
    have hi' := Finset.mem_Ico.mp hi
    exact @Nat.find_min _ (Classical.decPred _) hex i (h ▸ hi'.2) ⟨hi'.1, hEq⟩
  · rintro ⟨hhit, hmiss⟩
    have hex : ∃ m : ℕ, 1 ≤ m ∧ becUnerasedCount (z m) = k₀ := ⟨j + 1, Nat.succ_pos j, hhit⟩
    dsimp only [becFirstHit]
    split_ifs
    apply le_antisymm
    · exact @Nat.find_min' _ (Classical.decPred _) hex (j + 1) ⟨Nat.succ_pos j, hhit⟩
    · by_contra hlt
      push Not at hlt
      have hspec := @Nat.find_spec _ (Classical.decPred _) hex
      exact hmiss _ (Finset.mem_Ico.mpr ⟨hspec.1, hlt⟩) hspec.2

private lemma becFirstHit_eq_zero_iff (n : ℕ) (k₀ : Fin (n + 1)) (z : ℕ → Fin n → Option Bool) :
    becFirstHit n k₀ z = 0 ↔ ∀ m : ℕ, 1 ≤ m → becUnerasedCount (z m) ≠ k₀ := by
  dsimp only [becFirstHit]
  split_ifs with hex
  · constructor
    · intro h0
      have hspec := @Nat.find_spec _ (Classical.decPred _) hex
      omega
    · intro hall; obtain ⟨m, hm1, hm⟩ := hex; exact absurd hm (hall m hm1)
  · exact ⟨fun _ m hm1 hEq ↦ hex ⟨m, hm1, hEq⟩, fun _ ↦ rfl⟩

private lemma measurable_becFirstHit (n : ℕ) (k₀ : Fin (n + 1)) :
    Measurable (becFirstHit n k₀) := by
  have hm_eq : ∀ m : ℕ,
      MeasurableSet {z : ℕ → Fin n → Option Bool | becUnerasedCount (z m) = k₀} := fun m ↦
    ((Measurable.of_discrete (f := becUnerasedCount)).comp (measurable_pi_apply m))
      (MeasurableSet.singleton k₀)
  have hm_ne : ∀ m : ℕ,
      MeasurableSet {z : ℕ → Fin n → Option Bool | becUnerasedCount (z m) ≠ k₀} := fun m ↦
    (hm_eq m).compl
  refine measurable_to_countable' fun m ↦ ?_
  cases m with
  | zero =>
    have hset : becFirstHit n k₀ ⁻¹' {0} =
        ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), {z : ℕ → Fin n → Option Bool | becUnerasedCount (z m) ≠ k₀} := by
      ext z; simp [becFirstHit_eq_zero_iff]
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hm_ne m
  | succ j =>
    have hset : becFirstHit n k₀ ⁻¹' {j + 1} =
        {z : ℕ → Fin n → Option Bool | becUnerasedCount (z (j + 1)) = k₀} ∩
          ⋂ i ∈ Finset.Ico 1 (j + 1),
            {z : ℕ → Fin n → Option Bool | becUnerasedCount (z i) ≠ k₀} := by
      ext z; simp [becFirstHit_eq_succ_iff]
    rw [hset]
    exact (hm_eq (j + 1)).inter (Finset.measurableSet_biInter _ fun i _ ↦ hm_ne i)

private lemma becBinomialGammaPMF_toReal_pos (n : ℕ) (k₀ : Fin (n + 1)) :
    0 < (becBinomialGammaPMF n k₀).toReal := by
  have hlaw := (becProduct_unerasedCount_law n).2 k₀
  rw [hlaw.1, hlaw.2]
  have hch : 0 < Nat.choose n k₀.val := Nat.choose_pos (Nat.lt_succ_iff.mp k₀.isLt)
  positivity

private lemma becMarginal_measure_ne_eq (n : ℕ) (k₀ : Fin (n + 1)) :
    ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
        {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀} =
      ENNReal.ofReal (1 - (becBinomialGammaPMF n k₀).toReal) := by
  let pYn := (becProductInputPMF n).bind (becProductChannelPMF n)
  have hcompl : {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀} =
      (becUnerasedCount ⁻¹' ({k₀} : Set (Fin (n + 1))))ᶜ := by
    ext y; simp
  have hhit : pYn.toMeasure (becUnerasedCount ⁻¹' ({k₀} : Set (Fin (n + 1)))) =
      becBinomialGammaPMF n k₀ := by
    rw [← Measure.map_apply (Measurable.of_discrete (f := becUnerasedCount))
      (MeasurableSet.singleton k₀), PMF.toMeasure_map becUnerasedCount pYn .of_discrete,
      ← becBinomialGammaPMF_def, PMF.toMeasure_apply_singleton _ k₀ (.singleton k₀)]
  rw [hcompl, prob_compl_eq_one_sub MeasurableSet.of_discrete, hhit,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal ((becBinomialGammaPMF n).apply_ne_top k₀)]

private lemma becFirstHit_measure_zero (n : ℕ) (k₀ : Fin (n + 1)) :
    (Measure.infinitePi fun _ : ℕ ↦
      ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure)
        (becFirstHit n k₀ ⁻¹' {0}) = 0 := by
  let μZ := Measure.infinitePi fun _ : ℕ ↦
    ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
  set q : ℝ := 1 - (becBinomialGammaPMF n k₀).toReal
  have hp_pos : 0 < (becBinomialGammaPMF n k₀).toReal := becBinomialGammaPMF_toReal_pos n k₀
  have hp_le : (becBinomialGammaPMF n k₀).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((becBinomialGammaPMF n).coe_le_one k₀)
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp_le
  have hq1 : q < 1 := sub_lt_self 1 hp_pos
  have hle : ∀ N : ℕ, μZ (becFirstHit n k₀ ⁻¹' {0}) ≤ ENNReal.ofReal (q ^ (N + 1)) := fun N ↦ by
    have hsub : becFirstHit n k₀ ⁻¹' {0} ⊆
        Set.pi (Finset.Icc 1 (N + 1) : Set ℕ)
          (fun _ ↦ {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀}) := by
      intro z hz i hi
      have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      exact (becFirstHit_eq_zero_iff n k₀ z).mp (Set.mem_singleton_iff.mp hz) i hi'.1
    calc
      μZ (becFirstHit n k₀ ⁻¹' {0})
          ≤ μZ (Set.pi (Finset.Icc 1 (N + 1) : Set ℕ)
              (fun _ ↦ {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀})) := measure_mono hsub
      _ = ∏ _i ∈ Finset.Icc 1 (N + 1),
            ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
              {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀} :=
          Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete
      _ = ENNReal.ofReal (q ^ (N + 1)) := by
          simp_rw [becMarginal_measure_ne_eq]
          rw [Finset.prod_const, Nat.card_Icc, show N + 1 + 1 - 1 = N + 1 by omega,
            ENNReal.ofReal_pow hq0]
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (q ^ (N + 1))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1))
  exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle)) zero_le

private lemma becFirstHit_measure_succ_le (n : ℕ) (k₀ : Fin (n + 1)) (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦
      ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure)
        (becFirstHit n k₀ ⁻¹' {j + 1}) ≤
      ENNReal.ofReal ((1 - (becBinomialGammaPMF n k₀).toReal) ^ j) := by
  let μZ := Measure.infinitePi fun _ : ℕ ↦
    ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
  have hq0 : 0 ≤ 1 - (becBinomialGammaPMF n k₀).toReal := sub_nonneg.mpr <| by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((becBinomialGammaPMF n).coe_le_one k₀)
  have hsub : becFirstHit n k₀ ⁻¹' {j + 1} ⊆
      Set.pi (Finset.Ico 1 (j + 1) : Set ℕ)
        (fun _ ↦ {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀}) := by
    intro z hz i hi
    exact ((becFirstHit_eq_succ_iff n k₀ z j).mp (Set.mem_singleton_iff.mp hz)).2 i
      (Finset.mem_coe.mp hi)
  calc
    μZ (becFirstHit n k₀ ⁻¹' {j + 1})
        ≤ μZ (Set.pi (Finset.Ico 1 (j + 1) : Set ℕ)
            (fun _ ↦ {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀})) := measure_mono hsub
    _ = ∏ _i ∈ Finset.Ico 1 (j + 1),
          ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
            {y : Fin n → Option Bool | becUnerasedCount y ≠ k₀} :=
        Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete
    _ = ENNReal.ofReal ((1 - (becBinomialGammaPMF n k₀).toReal) ^ j) := by
        simp_rw [becMarginal_measure_ne_eq]
        rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel, ENNReal.ofReal_pow hq0]

private lemma dyadicGolombCode_zero_length_le (m : ℕ) :
    (dyadicGolombCode 0 m).length ≤ 2 * m + 1 := by
  rw [dyadicGolombCode_length]
  have hlog : Nat.log 2 (m + 1) ≤ m :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero m) Nat.lt_two_pow_self)
  simp only [pow_zero, Nat.div_one, add_zero]
  omega

private lemma lintegral_dyadicGolombCode_becFirstHit_eq (n : ℕ) (k₀ : Fin (n + 1)) :
    let μZ := Measure.infinitePi fun _ : ℕ ↦
      ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
    ∫⁻ z, ‖((dyadicGolombCode 0 (becFirstHit n k₀ z)).length : ℝ)‖ₑ ∂μZ =
      ∑' m : ℕ, ((dyadicGolombCode 0 m).length : ℝ≥0∞) * μZ (becFirstHit n k₀ ⁻¹' {m}) := by
  intro μZ
  let s : ℕ → Set (ℕ → Fin n → Option Bool) := fun m ↦ becFirstHit n k₀ ⁻¹' {m}
  have huniv : (⋃ m : ℕ, s m) = Set.univ := by ext z; simp [s]
  have hdisj : Pairwise (Function.onFun Disjoint s) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    exact hij (Set.mem_singleton_iff.mp hzi ▸ Set.mem_singleton_iff.mp hzj)
  have hs_meas : ∀ m : ℕ, MeasurableSet (s m) := fun m ↦
    (measurable_becFirstHit n k₀) (MeasurableSet.singleton m)
  rw [← setLIntegral_univ, ← huniv, lintegral_iUnion hs_meas hdisj]
  refine tsum_congr fun m ↦ ?_
  calc
    ∫⁻ z in s m, ‖((dyadicGolombCode 0 (becFirstHit n k₀ z)).length : ℝ)‖ₑ ∂μZ
        = ∫⁻ _z in s m, ((dyadicGolombCode 0 m).length : ℝ≥0∞) ∂μZ := by
          refine setLIntegral_congr_fun (hs_meas m) fun z hz ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
          rw [hz, Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = ((dyadicGolombCode 0 m).length : ℝ≥0∞) * μZ (s m) := by rw [setLIntegral_const]

private lemma integrable_dyadicGolombCode_becFirstHit (n : ℕ) (k₀ : Fin (n + 1)) :
    Integrable
      (fun z : ℕ → Fin n → Option Bool ↦ ((dyadicGolombCode 0 (becFirstHit n k₀ z)).length : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦
        ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure) := by
  let μZ := Measure.infinitePi fun _ : ℕ ↦
    ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
  have hmeas : Measurable (fun z : ℕ → Fin n → Option Bool ↦
      ((dyadicGolombCode 0 (becFirstHit n k₀ z)).length : ℝ)) :=
    (Measurable.of_discrete (f := fun m : ℕ ↦ ((dyadicGolombCode 0 m).length : ℝ))).comp
      (measurable_becFirstHit n k₀)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_dyadicGolombCode_becFirstHit_eq n k₀]
  set q : ℝ := 1 - (becBinomialGammaPMF n k₀).toReal
  have hp_pos : 0 < (becBinomialGammaPMF n k₀).toReal := becBinomialGammaPMF_toReal_pos n k₀
  have hp_le : (becBinomialGammaPMF n k₀).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((becBinomialGammaPMF n).coe_le_one k₀)
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp_le
  have hq1 : q < 1 := sub_lt_self 1 hp_pos
  have hq_norm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hterm : ∀ m : ℕ,
      ((dyadicGolombCode 0 m).length : ℝ≥0∞) * μZ (becFirstHit n k₀ ⁻¹' {m}) ≤
        ENNReal.ofReal ((2 * (m : ℝ) + 1) * q ^ (m - 1)) := fun m ↦ by
    cases m with
    | zero => rw [becFirstHit_measure_zero n k₀, mul_zero]; exact zero_le
    | succ j =>
      have hlen : ((dyadicGolombCode 0 (j + 1)).length : ℝ≥0∞) ≤
          ENNReal.ofReal (2 * ((j + 1 : ℕ) : ℝ) + 1) := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal <| by
          exact_mod_cast dyadicGolombCode_zero_length_le (j + 1)
      rw [Nat.add_sub_cancel, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' hlen (becFirstHit_measure_succ_le n k₀ j)
  have hsumm : Summable (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * q ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable (fun j : ℕ ↦ 2 * ((j : ℝ) * q ^ j)) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable.mul_left 2
    have h2 : Summable (fun j : ℕ ↦ 3 * q ^ j) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left 3
    exact (h1.add h2).congr fun j ↦ by push_cast; ring
  calc
    (∑' m : ℕ, ((dyadicGolombCode 0 m).length : ℝ≥0∞) * μZ (becFirstHit n k₀ ⁻¹' {m}))
        ≤ ∑' m : ℕ, ENNReal.ofReal ((2 * (m : ℝ) + 1) * q ^ (m - 1)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, (2 * (m : ℝ) + 1) * q ^ (m - 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Explicit non-vacuity witness inhabiting every hypothesis of
`corollary_bbrs_zero_log_redundancy_counterexample` on BBRS's actual infinite-dimensional carriers:
i.i.d. proposal streams `Z n = ℕ → Fin n → Option Bool` under `Measure.infinitePi`, unbounded
first-hitting-time index `KType n = ℕ`, prefix-free `dyadicGolombCode 0`, almost-sure exact
first-hitting recovery, integrable expected codelength, and explicit fiber elements. -/
theorem corollary_bbrs_zero_log_redundancy_nonvacuity :
    let Z : ℕ → Type := fun n ↦ ℕ → Fin n → Option Bool
    let μZ : ∀ n, Measure (Z n) := fun n ↦
      Measure.infinitePi fun _ : ℕ ↦
        ((becProductInputPMF n).bind (becProductChannelPMF n)).toMeasure
    ∃ (K : ∀ n, Fin (n + 1) → Z n → ℕ)
      (recover : ∀ n, Z n → ℕ → Fin (n + 1))
      (encK : ∀ n, ℕ → Z n → List Bool),
      (∀ n, IsProbabilityMeasure (μZ n)) ∧
      (∀ n, ∀ᵐ z ∂(μZ n), ∀ k₀ : Fin (n + 1),
        1 ≤ K n k₀ z ∧ recover n z (K n k₀ z) = k₀ ∧
          becUnerasedCount (z (K n k₀ z)) = k₀ ∧
          ∀ i ∈ Finset.Ico 1 (K n k₀ z), becUnerasedCount (z i) ≠ k₀) ∧
      (∀ n, ∀ᵐ z ∂(μZ n), InformationTheory.IsPrefixFreeCode (fun m ↦ encK n m z)) ∧
      (∀ n, Integrable
        (fun z : Z n ↦ ∑ k : Fin (n + 1),
          (becBinomialGammaPMF n k).toReal * ((encK n (K n k z) z).length : ℝ)) (μZ n)) ∧
      (∀ n (k₀ : Fin (n + 1)), ∃ y : Fin n → Option Bool, becUnerasedCount y = k₀) := by
  intro Z μZ
  refine ⟨becFirstHit, fun _ z m ↦ becUnerasedCount (z m), fun _ m _ ↦ dyadicGolombCode 0 m,
    fun _ ↦ inferInstance, fun n ↦ ?_,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ isPrefixFreeCode_dyadicGolombCode 0,
    fun n ↦ ?_,
    fun n k₀ ↦ ⟨fun i : Fin n ↦ if i.val < k₀.val then some true else none, Fin.ext ?_⟩⟩
  · rw [ae_all_iff]
    intro k₀
    have hae : ∀ᵐ z ∂(μZ n), becFirstHit n k₀ z ≠ 0 := by
      rw [ae_iff]
      simpa [Set.preimage, Set.mem_singleton_iff] using becFirstHit_measure_zero n k₀
    filter_upwards [hae] with z hz
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
    obtain ⟨hhit, hmiss⟩ := (becFirstHit_eq_succ_iff n k₀ z j).mp hj
    exact ⟨by omega, hj ▸ hhit, hj ▸ hhit, hj ▸ hmiss⟩
  · refine Finset.induction_on (Finset.univ : Finset (Fin (n + 1))) ?_ ?_
    · simp only [Finset.sum_empty]
      exact integrable_zero (Z n) ℝ (μZ n)
    · intro k s hks ih
      have hk : Integrable (fun z : Z n ↦
          (becBinomialGammaPMF n k).toReal * ((dyadicGolombCode 0 (becFirstHit n k z)).length : ℝ))
          (μZ n) :=
        (integrable_dyadicGolombCode_becFirstHit n k).const_mul (becBinomialGammaPMF n k).toReal
      simp_rw [Finset.sum_insert hks]
      exact hk.add ih
  · rw [becUnerasedCount_val, show (Finset.univ.filter fun i : Fin n ↦
        (if i.val < k₀.val then some true else (none : Option Bool)).isSome) =
        Finset.univ.filter fun i : Fin n ↦ i.val < k₀.val by
      ext i; by_cases h : i.val < k₀.val <;> simp [h]]
    refine (Finset.card_bij (fun i _ ↦ i.val)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_).trans (Finset.card_range k₀.val)
    have hjlt := Finset.mem_range.mp hj
    exact ⟨⟨j, hjlt.trans_le (Nat.lt_succ_iff.mp k₀.isLt)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, rfl⟩

end Papers.arxiv_2604_06055
