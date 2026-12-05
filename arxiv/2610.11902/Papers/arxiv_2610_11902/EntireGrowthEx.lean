module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Papers.arxiv_2610_11902.ConvexNorm
public import Papers.arxiv_2610_11902.EntireOperatorsA
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2610_11902.AssocFunTheory
import Papers.arxiv_2610_11902.EntireOperatorsB
import Papers.arxiv_2610_11902.WeightBridgeMu

/-!
# Growth-Relation Counterexamples, Exponential Weights, and Orlicz Remark (`arXiv:2610.11902`, §3.1)

Formalizes the examples, counterexamples, and closing remark from Section 3.1 (TeX lines
962–1056) of Gerhard Schindl, *The differentiation and integration operator on weighted spaces of
analytic functions in the weight sequence setting* (`arXiv:2610.11902`):
* Direct failure of weighted space inclusions without uniform sequence domination
  (`exists_weightedEntireZero_not_bddAbove_of_not_forall_le`,
  `exists_weightedEntireInfty_not_bddAbove_of_not_forall_le`).
* Rescaled Gevrey-1 examples `scaleSeq (gevreySeq 1) h` (`0 < h ≠ 1`): equivalence and operator
  continuity/surjectivity alongside inclusion failure (`scaleSeq_gevreyOne_equiv_and_ops`,
  `scaleSeq_gevreyOne_not_inclusion`).
* The iterative `(a, b, c)` block construction yielding log-convex
  weight sequences `M ≈ N` incomparable under constant-factor domination (including the arbitrary
  diverging-rate generalization `exists_seqEquiv_dominating_seq`), and its Gevrey-1 application
  (`exists_seqEquiv_not_le_const_mul`, `exists_gevreyOne_equiv_incomparable_inclusions`).
* Exponential weights `expNegAlphaWeight α`, associated weight sequences `alphaWeightSeq α`
  (`\eqref{Malphadef}`, `\eqref{Malpha}`, `\eqref{Malphadef1}`), and log-convex normalization
  `normExpNegAlphaWeight` (`\eqref{ualphanvsualphaequ}`, `\eqref{Malphauequ}`).
* Plateau arguments removing the strict-monotonicity hypothesis in Orlicz-type sequence bounds
  (`\label{orliczpaperrem}`, `orlicz_plateau_upper`, `orlicz_plateau_lower`).

## Source correspondence

* `\eqref{equ14}`, Gevrey-1 rescaling: `exists_weightedEntireZero_not_bddAbove_of_not_forall_le`,
  `scaleSeq_gevreyOne_equiv_and_ops`, `scaleSeq_gevreyOne_not_inclusion`.
* `\label{weakerrelationex}`, `\eqref{counterrelation1}`, `\eqref{counterrelation2}`,
  `\eqref{weakerrelationexequ}`–`\eqref{weakerrelationexequ3}`:
  `exists_seqEquiv_dominating_seq`, `exists_seqEquiv_not_le_const_mul`,
  `exists_gevreyOne_equiv_incomparable_inclusions`.
* `\eqref{Malphadef}`, `\eqref{Malpha}`, `\eqref{Malphadef1}`, `\eqref{ualphanvsualphaequ}`,
  `\eqref{Malphauequ}`: `expNegAlphaWeight`, `alphaWeightSeq`, `assocWeightSeq_expNegAlpha`,
  `alphaWeightSeq_gevreyOne_bounds`, `normExpNegAlphaWeight`, `normExpNegAlphaWeight_spec`.
* `\label{orliczpaperrem}`: `orlicz_plateau_upper`, `orlicz_plateau_lower`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Finset MeasureTheory Metric Set Topology

/-! ### Section 1: Inclusion Failure and Rescaled Gevrey-1 Examples -/

private lemma hasSum_half_pow_succ : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) 1 := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹
  have heq : (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 := by norm_num
  rw [heq] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  rw [pow_succ']

/-- If `N` is not bounded by `A * M` for any `A ≥ 1`, there exists an entire function in
$H^0_{v_M}(\mathbb{C})$ whose weighted modulus with respect to $v_N$ is unbounded on
$\mathbb{C}$. -/
theorem exists_weightedEntireZero_not_bddAbove_of_not_forall_le {M N : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) (hN : IsLogConvexWeightSeq N)
    (hnot : ¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p) :
    ∃ f : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight N ‖z‖) := by
  have hp_ex : ∀ k : ℕ, ∃ q : ℕ, k < q ∧ (2 : ℝ) ^ (2 * k + 1) * M q < N q := fun k ↦ by
    let A₀ : ℝ := 1 + ∑ q ∈ Finset.range (k + 1), N q / M q
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.range (k + 1), N q / M q :=
      Finset.sum_nonneg fun q _ ↦ div_nonneg (hN.pos q).le (hM.pos q).le
    let A : ℝ := max A₀ ((2 : ℝ) ^ (2 * k + 1))
    have hA1 : 1 ≤ A := le_max_of_le_left (by linarith)
    have hna : ¬ ∀ q : ℕ, N q ≤ A * M q := fun h ↦ hnot ⟨A, hA1, h⟩
    push Not at hna
    obtain ⟨q, hq⟩ := hna
    refine ⟨q, ?_, ?_⟩
    · by_contra hle
      have hmem : q ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle_sum : N q / M q ≤ A₀ := by
        have hs := Finset.single_le_sum (f := fun r ↦ N r / M r)
          (fun r _ ↦ div_nonneg (hN.pos r).le (hM.pos r).le) hmem
        dsimp only [A₀]; linarith
      have hle_A : N q ≤ A * M q :=
        (div_le_iff₀ (hM.pos q)).mp (hle_sum.trans (le_max_left _ _))
      linarith
    · exact (mul_le_mul_of_nonneg_right (le_max_right A₀ _) (hM.pos q).le).trans_lt hq
  let p : ℕ → ℕ := fun k ↦ Classical.choose (hp_ex k)
  have hp_gt : ∀ k : ℕ, k < p k := fun k ↦ (Classical.choose_spec (hp_ex k)).1
  have hp_ineq : ∀ k : ℕ, (2 : ℝ) ^ (2 * k + 1) * M (p k) < N (p k) :=
    fun k ↦ (Classical.choose_spec (hp_ex k)).2
  let c : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) / M (p k)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ div_pos (by positivity) (hM.pos (p k))
  let term : ℕ → ℂ → ℂ := fun k z ↦ (c k : ℂ) * z ^ (p k)
  let f : ℂ → ℂ := fun z ↦ ∑' k : ℕ, term k z
  have hterm_mul : ∀ (z : ℂ) (k : ℕ), ‖term k z‖ * seqWeight M ‖z‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
    fun z k ↦ by
      dsimp only [term]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le, norm_pow, mul_assoc]
      calc c k * (‖z‖ ^ (p k) * seqWeight M ‖z‖)
          ≤ c k * M (p k) := mul_le_mul_of_nonneg_left
              (hM.isWeightSeq.pow_mul_seqWeight_le (norm_nonneg z) (p k)) (hc_pos k).le
        _ = (2 : ℝ)⁻¹ ^ (k + 1) := div_mul_cancel₀ _ (hM.ne_zero (p k))
  have hsumm_norm : ∀ z : ℂ, Summable (fun k : ℕ ↦ ‖term k z‖) := fun z ↦ by
    have hvpos : 0 < seqWeight M ‖z‖ := seqWeight_pos M ‖z‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hasSum_half_pow_succ.summable.mul_right (seqWeight M ‖z‖)⁻¹)
    exact (le_mul_inv_iff₀ hvpos).mpr (hterm_mul z k)
  have hsumm : ∀ z : ℂ, Summable (fun k : ℕ ↦ term k z) := fun z ↦ (hsumm_norm z).of_norm
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ ∑ k ∈ Finset.range n, term k z)
      f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let R : ℝ := max R₀ 0
    have hR0 : 0 ≤ R := le_max_right R₀ 0
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hM.isWeightSeq.tendsto_root R
    let Q₁ : ℕ := max Q 1
    have hterm_unif : ∀ k ≥ Q₁, ∀ z ∈ K, ‖term k z‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun k hk z hz ↦ by
      have hzR : ‖z‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left R₀ 0)
      have hpk_ge : Q ≤ p k := (le_max_left Q 1).trans (hk.trans (hp_gt k).le)
      have hpk1 : 1 ≤ p k := (le_max_right Q 1).trans (hk.trans (hp_gt k).le)
      have hR_le : R ^ (p k) ≤ M (p k) :=
        (pow_le_pow_left₀ hR0 (hQ (p k) hpk_ge) (p k)).trans_eq
          (rpow_nat_inv_pow (hM.pos (p k)).le hpk1)
      dsimp only [term]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le, norm_pow]
      calc c k * ‖z‖ ^ (p k) ≤ c k * R ^ (p k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR (p k)) (hc_pos k).le
        _ ≤ c k * M (p k) := mul_le_mul_of_nonneg_left hR_le (hc_pos k).le
        _ = (2 : ℝ)⁻¹ ^ (k + 1) := div_mul_cancel₀ _ (hM.ne_zero (p k))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (Iio_mem_nhds hε))
    refine eventually_atTop.mpr ⟨max N₀ Q₁, fun n hn z hz ↦ ?_⟩
    have hnQ : Q₁ ≤ n := (le_max_right N₀ Q₁).trans hn
    have htail : f z - ∑ k ∈ Finset.range n, term k z = ∑' m : ℕ, term (m + n) z := by
      dsimp only [f]
      rw [sub_eq_iff_eq_add', ← (hsumm z).sum_add_tsum_nat_add n]
    have htail_bd : ‖∑' m : ℕ, term (m + n) z‖ ≤ (2 : ℝ)⁻¹ ^ n := by
      have hsumm_shift : Summable (fun m : ℕ ↦ ‖term (m + n) z‖) :=
        (hsumm_norm z).comp_injective (add_left_injective n)
      have hhas_shift : HasSum (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + n + 1)) ((2 : ℝ)⁻¹ ^ n) := by
        simpa only [mul_one] using
          (hasSum_half_pow_succ.mul_left ((2 : ℝ)⁻¹ ^ n)).congr_fun fun m ↦ by
            rw [add_right_comm, pow_add, mul_comm]
      calc ‖∑' m : ℕ, term (m + n) z‖
          ≤ ∑' m : ℕ, ‖term (m + n) z‖ := norm_tsum_le_tsum_norm hsumm_shift
        _ ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + n + 1) :=
            hsumm_shift.tsum_le_tsum (fun m ↦ hterm_unif (m + n) (by omega) z hz)
              hhas_shift.summable
        _ = (2 : ℝ)⁻¹ ^ n := hhas_shift.tsum_eq
    rw [dist_eq_norm, htail]
    exact htail_bd.trans_lt (hN₀ n ((le_max_left N₀ Q₁).trans hn))
  have hdiff : Differentiable ℂ f := differentiableOn_univ.mp <|
    hloc.differentiableOn (Eventually.of_forall fun n ↦
      (Differentiable.fun_sum fun k _ ↦
        (differentiable_pow (p k)).const_mul _).differentiableOn) isOpen_univ
  have hbound : ∀ z : ℂ, ‖f z‖ * seqWeight M ‖z‖ ≤ 1 := fun z ↦
    calc ‖f z‖ * seqWeight M ‖z‖
        ≤ (∑' k : ℕ, ‖term k z‖) * seqWeight M ‖z‖ :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsumm_norm z))
            (seqWeight_pos M ‖z‖).le
      _ = ∑' k : ℕ, ‖term k z‖ * seqWeight M ‖z‖ := tsum_mul_right.symm
      _ ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) :=
          ((hsumm_norm z).mul_right (seqWeight M ‖z‖)).tsum_le_tsum (hterm_mul z)
            hasSum_half_pow_succ.summable
      _ = 1 := hasSum_half_pow_succ.tsum_eq
  have htend : Tendsto (fun z : ℂ ↦ ‖f z‖ * seqWeight M ‖z‖) (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK_lt⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (Iio_mem_nhds (half_pos hε)))
    let head : ℂ → ℝ := fun z ↦ ∑ k ∈ Finset.range K, ‖term k z‖ * seqWeight M ‖z‖
    have hterm_zero : ∀ k : ℕ,
        Tendsto (fun z : ℂ ↦ ‖term k z‖ * seqWeight M ‖z‖) (cocompact ℂ) (𝓝 0) := fun k ↦ by
      have hcomp : Tendsto (fun z : ℂ ↦ c k * (‖z‖ ^ (p k) * seqWeight M ‖z‖))
          (cocompact ℂ) (𝓝 (c k * 0)) :=
        ((hM.isWeightSeq.tendsto_pow_mul_seqWeight_zero (p k)).comp
          tendsto_norm_cocompact_atTop).const_mul (c k)
      rw [mul_zero] at hcomp
      refine hcomp.congr fun z ↦ ?_
      dsimp only [term]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le, norm_pow, mul_assoc]
    have hhead_lim : Tendsto head (cocompact ℂ) (𝓝 0) := by
      dsimp only [head]
      have hfin : ∀ s : Finset ℕ,
          Tendsto (fun z : ℂ ↦ ∑ k ∈ s, ‖term k z‖ * seqWeight M ‖z‖) (cocompact ℂ) (𝓝 0) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa using (hterm_zero a).add ih
      exact hfin (Finset.range K)
    filter_upwards [hhead_lim.eventually (Iio_mem_nhds (half_pos hε))] with z hz
    have hsplit : ∑' k : ℕ, ‖term k z‖ * seqWeight M ‖z‖ =
        head z + ∑' m : ℕ, ‖term (m + K) z‖ * seqWeight M ‖z‖ :=
      (((hsumm_norm z).mul_right (seqWeight M ‖z‖)).sum_add_tsum_nat_add K).symm
    have htail_has : HasSum (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + K + 1)) ((2 : ℝ)⁻¹ ^ K) := by
      simpa only [mul_one] using
        (hasSum_half_pow_succ.mul_left ((2 : ℝ)⁻¹ ^ K)).congr_fun fun m ↦ by
          rw [add_right_comm, pow_add, mul_comm]
    have htail_le : ∑' m : ℕ, ‖term (m + K) z‖ * seqWeight M ‖z‖ ≤ (2 : ℝ)⁻¹ ^ K :=
      (((hsumm_norm z).mul_right (seqWeight M ‖z‖)).comp_injective
        (add_left_injective K)).tsum_le_tsum (fun m ↦ hterm_mul z (m + K)) htail_has.summable
        |>.trans_eq htail_has.tsum_eq
    have htot : ‖f z‖ * seqWeight M ‖z‖ ≤ head z + (2 : ℝ)⁻¹ ^ K :=
      calc ‖f z‖ * seqWeight M ‖z‖
          ≤ (∑' k : ℕ, ‖term k z‖) * seqWeight M ‖z‖ :=
            mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsumm_norm z))
              (seqWeight_pos M ‖z‖).le
        _ = ∑' k : ℕ, ‖term k z‖ * seqWeight M ‖z‖ := tsum_mul_right.symm
        _ = head z + ∑' m : ℕ, ‖term (m + K) z‖ * seqWeight M ‖z‖ := hsplit
        _ ≤ head z + (2 : ℝ)⁻¹ ^ K := add_le_add_right htail_le (head z)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (seqWeight_pos M ‖z‖).le)]
    exact htot.trans_lt ((add_lt_add hz (hK_lt K le_rfl)).trans_eq (add_halves ε))
  let F : WeightedEntireZero (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) :=
    ⟨⟨f, hdiff, ⟨1, by rintro _ ⟨z, rfl⟩; exact hbound z⟩⟩, htend⟩
  refine ⟨F, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hBk : B < (2 : ℝ) ^ k :=
    hk.trans (by exact_mod_cast Nat.lt_two_pow_self (n := k))
  obtain ⟨r, hr0, hr_eq⟩ := (hN.isGreatest_pow_mul_seqWeight (p k)).1
  change 0 ≤ r at hr0
  dsimp only at hr_eq
  let g : ℕ → ℝ := fun m ↦ c m * r ^ (p m)
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦ mul_nonneg (hc_pos m).le (pow_nonneg hr0 (p m))
  have hg_summ : Summable g := (hsumm_norm (r : ℂ)).congr fun m ↦ by
    dsimp only [term, g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos m).le, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr0]
  have hf_real : F (r : ℂ) = ((∑' m : ℕ, g m : ℝ) : ℂ) := by
    have hterm_eq : (fun m : ℕ ↦ term m (r : ℂ)) = fun m : ℕ ↦ (g m : ℂ) := by
      ext m; dsimp only [term, g]; push_cast; rfl
    change f (r : ℂ) = ((∑' m : ℕ, g m : ℝ) : ℂ)
    dsimp only [f]
    rw [hterm_eq]
    exact (Complex.ofRealCLM.hasSum hg_summ.hasSum).tsum_eq
  have hF_norm : ‖F (r : ℂ)‖ = ∑' m : ℕ, g m := by
    rw [hf_real, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hg_nn)]
  have hle_sum : g k ≤ ‖F (r : ℂ)‖ := hF_norm ▸ hg_summ.le_tsum k fun m _ ↦ hg_nn m
  have hlow : (2 : ℝ) ^ k < ‖F (r : ℂ)‖ * seqWeight N ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    have hmul : g k * seqWeight N r ≤ ‖F (r : ℂ)‖ * seqWeight N r :=
      mul_le_mul_of_nonneg_right hle_sum (seqWeight_pos N r).le
    have hgk_val : g k * seqWeight N r = (2 : ℝ)⁻¹ ^ (k + 1) * (N (p k) / M (p k)) := by
      dsimp only [g, c]
      calc (2 : ℝ)⁻¹ ^ (k + 1) / M (p k) * r ^ (p k) * seqWeight N r
          = (2 : ℝ)⁻¹ ^ (k + 1) * ((r ^ (p k) * seqWeight N r) / M (p k)) := by ring
        _ = (2 : ℝ)⁻¹ ^ (k + 1) * (N (p k) / M (p k)) := by rw [hr_eq]
    have hgt_pow : (2 : ℝ) ^ k < (2 : ℝ)⁻¹ ^ (k + 1) * (N (p k) / M (p k)) := by
      have hdiv : (2 : ℝ) ^ (2 * k + 1) < N (p k) / M (p k) :=
        (lt_div_iff₀ (hM.pos (p k))).mpr (hp_ineq k)
      have hpow_id : (2 : ℝ) ^ k = (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ (2 * k + 1) := by
        rw [inv_pow, inv_mul_eq_div, eq_div_iff (pow_ne_zero (k + 1) two_ne_zero), ← pow_add]
        congr 1; omega
      calc (2 : ℝ) ^ k = (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ (2 * k + 1) := hpow_id
        _ < (2 : ℝ)⁻¹ ^ (k + 1) * (N (p k) / M (p k)) :=
            mul_lt_mul_of_pos_left hdiv (by positivity)
    exact hgt_pow.trans_le (hgk_val ▸ hmul)
  exact absurd (hB ⟨(r : ℂ), rfl⟩) (not_le.mpr (hBk.trans hlow))

/-- Corollary of `exists_weightedEntireZero_not_bddAbove_of_not_forall_le` in
$H^\infty_{v_M}(\mathbb{C})$ via `toInftyCLM`. -/
theorem exists_weightedEntireInfty_not_bddAbove_of_not_forall_le {M N : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) (hN : IsLogConvexWeightSeq N)
    (hnot : ¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p) :
    ∃ f : WeightedEntireInfty (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight N ‖z‖) := by
  obtain ⟨f, hf⟩ := exists_weightedEntireZero_not_bddAbove_of_not_forall_le hM hN hnot
  exact ⟨toInftyCLM (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) f, hf⟩

/-- Any positive exponential rescaling `scaleSeq (gevreySeq 1) h` (`h > 0`) is equivalent to
`gevreySeq 1` and induces continuous surjective `D` and continuous `J` on
$H^\infty_{v_M}(\mathbb{C})$. -/
theorem scaleSeq_gevreyOne_equiv_and_ops {h : ℝ} (hh : 0 < h) :
    let M := scaleSeq (gevreySeq 1) h
    have hM : IsLogConvexWeightSeq M :=
      isLogConvexWeightSeq_scaleSeq isLCWeightSeq_gevreyOne.isLogConvexWeightSeq hh
    SeqEquiv M (gevreySeq 1) ∧
      IsContinuousSurjectiveEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
      IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) := by
  intro M hM
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have hEq : SeqEquiv M (gevreySeq 1) := (seqEquiv_scaleSeq hG1.pos hh).symm
  have h13 : IsContinuousSurjectiveEntireDiff (seqWeight M)
        (isEntireWeight_seqWeight hM.isWeightSeq) ↔ SeqEquiv M (gevreySeq 1) :=
    (isContinuousSurjectiveEntireDiff_seqWeight_tfae hM).out 1 3
  exact ⟨hEq, h13.mpr hEq, ((diffIntop_seqWeight_iff hM).1.mpr hEq).2⟩

/-- For `0 < h ≠ 1`, `M = scaleSeq (gevreySeq 1) h` violates the corresponding one-sided
constant domination and weighted space inclusion with `gevreySeq 1` (TeX lines 962–970). -/
theorem scaleSeq_gevreyOne_not_inclusion {h : ℝ} (hh : 0 < h) (hne : h ≠ 1) :
    let M := scaleSeq (gevreySeq 1) h
    have hM : IsLogConvexWeightSeq M :=
      isLogConvexWeightSeq_scaleSeq isLCWeightSeq_gevreyOne.isLogConvexWeightSeq hh
    (1 < h →
      (¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ A * (p.factorial : ℝ)) ∧
      ¬ WeightPreceq (seqWeight (gevreySeq 1)) (seqWeight M) ∧
      ∃ f : WeightedEntireInfty (seqWeight (gevreySeq 1))
          (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq),
        ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight M ‖z‖)) ∧
    (h < 1 →
      (¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, (p.factorial : ℝ) ≤ A * M p) ∧
      ¬ WeightPreceq (seqWeight M) (seqWeight (gevreySeq 1)) ∧
      ∃ f : WeightedEntireInfty (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
        ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight (gevreySeq 1) ‖z‖)) ∧
    ¬ WeightEquiv (seqWeight M) (seqWeight (gevreySeq 1)) := by
  intro M hM
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have h1 : 1 < h →
      (¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ A * (p.factorial : ℝ)) ∧
      ¬ WeightPreceq (seqWeight (gevreySeq 1)) (seqWeight M) ∧
      ∃ f : WeightedEntireInfty (seqWeight (gevreySeq 1))
          (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq),
        ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight M ‖z‖) := by
    intro hh1
    have hnot : ¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ A * gevreySeq 1 p := by
      rintro ⟨A, _, hbd⟩
      obtain ⟨p, hp⟩ := tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hh1) (A + 1)
      have hMp := hbd p
      rw [show M p = h ^ p * gevreySeq 1 p from rfl] at hMp
      have hpow : h ^ p ≤ A := le_of_mul_le_mul_right hMp (hG1.pos p)
      linarith [hp p le_rfl]
    have hnot_fac : ¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ A * (p.factorial : ℝ) := by
      simpa [gevreySeq_one_eq_factorial] using hnot
    refine ⟨hnot_fac, ?_, exists_weightedEntireInfty_not_bddAbove_of_not_forall_le hG1 hM hnot⟩
    rwa [weightPreceq_seqWeight_iff hG1 hM]
  have h2 : h < 1 →
      (¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, (p.factorial : ℝ) ≤ A * M p) ∧
      ¬ WeightPreceq (seqWeight M) (seqWeight (gevreySeq 1)) ∧
      ∃ f : WeightedEntireInfty (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
        ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight (gevreySeq 1) ‖z‖) := by
    intro hh1
    have hhinv : 1 < h⁻¹ := one_lt_inv₀ hh |>.mpr hh1
    have hnot : ¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, gevreySeq 1 p ≤ A * M p := by
      rintro ⟨A, _, hbd⟩
      obtain ⟨p, hp⟩ := tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hhinv) (A + 1)
      have hGp := hbd p
      rw [show M p = h ^ p * gevreySeq 1 p from rfl, ← mul_assoc] at hGp
      have h1_le : 1 ≤ A * h ^ p := le_of_mul_le_mul_right (by simpa using hGp) (hG1.pos p)
      have hpow_le : (h⁻¹) ^ p ≤ A := by
        rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hh p)]
        linarith [h1_le]
      linarith [hp p le_rfl]
    have hnot_fac : ¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, (p.factorial : ℝ) ≤ A * M p := by
      simpa [gevreySeq_one_eq_factorial] using hnot
    refine ⟨hnot_fac, ?_, exists_weightedEntireInfty_not_bddAbove_of_not_forall_le hM hG1 hnot⟩
    rwa [weightPreceq_seqWeight_iff hM hG1]
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  rw [weightEquiv_iff] at heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h2 hlt).2.1 heq.1
  · exact (h1 hgt).2.1 heq.2

/-! ### Section 2: Iterative `(a, b, c)` Block Construction -/

private lemma exists_kb (d : ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ k : ℕ, 1 ≤ k ∧ d ≤ r * (2 : ℝ) ^ k := by
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hr) d
  exact ⟨max k₀ 1, le_max_right k₀ 1, hk₀ (max k₀ 1) (le_max_left k₀ 1)⟩

private lemma exists_c (N : ℕ → ℝ) (hN : IsLogConvexWeightSeq N) (m : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ 4 * quotSeq N m < quotSeq N c := by
  obtain ⟨c₀, hc₀⟩ := tendsto_atTop_atTop.mp hN.tendsto_quotSeq (4 * quotSeq N m + 1)
  exact ⟨max c₀ 1, le_max_right c₀ 1, by linarith [hc₀ (max c₀ 1) (le_max_left c₀ 1)]⟩

private lemma exists_ka (d : ℝ) (rc : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ d * rc ≤ (2 : ℝ) ^ k := by
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (d * rc)
  exact ⟨max k₀ 1, le_max_right k₀ 1, hk₀ (max k₀ 1) (le_max_left k₀ 1)⟩

private def blockStep (N : ℕ → ℝ) (hN : IsLogConvexWeightSeq N) (d : ℕ → ℝ) (j : ℕ)
    (s : { p : ℕ × ℝ // 1 ≤ p.1 ∧ 0 < p.2 }) : { p : ℕ × ℝ // 1 ≤ p.1 ∧ 0 < p.2 } :=
  let kb : ℕ := Nat.find (exists_kb (d j) s.1.2 s.2.2)
  let b : ℕ := s.1.1 + kb
  let c : ℕ := Nat.find (exists_c N hN (b - 1))
  let rc : ℝ := s.1.2 * (2 : ℝ) ^ kb * (2 * quotSeq N (b - 1)) ^ (c - b) * N (b - 1) / N (c - 1)
  let ka : ℕ := Nat.find (exists_ka (d j) rc)
  ⟨(c + ka, rc * (2 : ℝ)⁻¹ ^ ka),
    ⟨by have hc := (Nat.find_spec (exists_c N hN (b - 1))).1; omega, by
      have h1 := s.2.2
      have h2 := hN.quotSeq_pos (b - 1)
      have h3 := hN.pos (b - 1)
      have h4 := hN.pos (c - 1)
      dsimp only [rc]
      positivity⟩⟩

/-- `\label{weakerrelationex}` with prescribed oscillation rate `d` (TeX lines 974–1023): for
every log-convex weight sequence `N` and positive sequence `d : ℕ → ℝ`, there exists a log-convex
weight sequence `M` with `M 0 = N 0` and `SeqEquiv M N`, together with strictly increasing block
indices `a, b : ℕ → ℕ` (`a 0 = 1`, `a j < b j < a (j + 1)`), such that
`d j * N (b j - 1) ≤ M (b j - 1)` and `d j * M (a (j + 1) - 1) ≤ N (a (j + 1) - 1)` for all
`j : ℕ`. -/
theorem exists_seqEquiv_dominating_seq {N : ℕ → ℝ} (hN : IsLogConvexWeightSeq N)
    {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) :
    ∃ M : ℕ → ℝ, ∃ a b : ℕ → ℕ,
      IsLogConvexWeightSeq M ∧ M 0 = N 0 ∧ SeqEquiv M N ∧
      StrictMono a ∧ StrictMono b ∧ a 0 = 1 ∧
      (∀ j : ℕ, a j < b j ∧ b j < a (j + 1)) ∧
      (∀ j : ℕ, d j * N (b j - 1) ≤ M (b j - 1)) ∧
      (∀ j : ℕ, d j * M (a (j + 1) - 1) ≤ N (a (j + 1) - 1)) := by
  let S : ℕ → { p : ℕ × ℝ // 1 ≤ p.1 ∧ 0 < p.2 } :=
    Nat.rec ⟨(1, 1), ⟨le_rfl, zero_lt_one⟩⟩ (blockStep N hN d)
  let kbSeq : ℕ → ℕ := fun j ↦ Nat.find (exists_kb (d j) (S j).1.2 (S j).2.2)
  let aSeq : ℕ → ℕ := fun j ↦ (S j).1.1
  let bSeq : ℕ → ℕ := fun j ↦ (S j).1.1 + kbSeq j
  let cSeq : ℕ → ℕ := fun j ↦ Nat.find (exists_c N hN (bSeq j - 1))
  let rcSeq : ℕ → ℝ := fun j ↦
    (S j).1.2 * (2 : ℝ) ^ (kbSeq j) * (2 * quotSeq N (bSeq j - 1)) ^ (cSeq j - bSeq j) *
      N (bSeq j - 1) / N (cSeq j - 1)
  have hkb_spec : ∀ j : ℕ, 1 ≤ kbSeq j ∧ d j ≤ (S j).1.2 * (2 : ℝ) ^ (kbSeq j) :=
    fun j ↦ Nat.find_spec (exists_kb (d j) (S j).1.2 (S j).2.2)
  have hc_spec : ∀ j : ℕ, 1 ≤ cSeq j ∧ 4 * quotSeq N (bSeq j - 1) < quotSeq N (cSeq j) :=
    fun j ↦ Nat.find_spec (exists_c N hN (bSeq j - 1))
  let kaSeq : ℕ → ℕ := fun j ↦ Nat.find (exists_ka (d j) (rcSeq j))
  have hka_spec : ∀ j : ℕ, 1 ≤ kaSeq j ∧ d j * rcSeq j ≤ (2 : ℝ) ^ (kaSeq j) :=
    fun j ↦ Nat.find_spec (exists_ka (d j) (rcSeq j))
  have ha0 : aSeq 0 = 1 := rfl
  have hr0 : (S 0).1.2 = 1 := rfl
  have ha_succ : ∀ j : ℕ, aSeq (j + 1) = cSeq j + kaSeq j := fun _ ↦ rfl
  have hr_succ : ∀ j : ℕ, (S (j + 1)).1.2 = rcSeq j * (2 : ℝ)⁻¹ ^ (kaSeq j) := fun _ ↦ rfl
  have ha1 : ∀ j : ℕ, 1 ≤ aSeq j := fun j ↦ (S j).2.1
  have hab : ∀ j : ℕ, aSeq j < bSeq j := fun j ↦ by
    dsimp only [bSeq, aSeq]; linarith [(hkb_spec j).1]
  have hbc : ∀ j : ℕ, bSeq j ≤ cSeq j := fun j ↦ by
    by_contra hlt
    have hle : cSeq j ≤ bSeq j - 1 := by have := hab j; omega
    have hbm1 : 1 ≤ bSeq j - 1 := by have := ha1 j; have := hab j; omega
    have hmono := hN.monotoneOn_quotSeq (hc_spec j).1 hbm1 hle
    have hpos := hN.quotSeq_pos (bSeq j - 1)
    linarith [(hc_spec j).2]
  have hca : ∀ j : ℕ, cSeq j < aSeq (j + 1) := fun j ↦ by
    rw [ha_succ j]; linarith [(hka_spec j).1]
  have ha_strict : StrictMono aSeq :=
    strictMono_nat_of_lt_succ fun j ↦ (hab j).trans ((hbc j).trans_lt (hca j))
  have hb_strict : StrictMono bSeq :=
    strictMono_nat_of_lt_succ fun j ↦ ((hbc j).trans_lt (hca j)).trans (hab (j + 1))
  have ha_ge : ∀ j : ℕ, j + 1 ≤ aSeq j := fun j ↦ by
    induction j with
    | zero => simp [ha0]
    | succ k ih =>
      have hlt : aSeq k < aSeq (k + 1) := ha_strict (Nat.lt_succ_self k)
      omega
  have hex_blk : ∀ p : ℕ, ∃ j : ℕ, p < aSeq (j + 1) := fun p ↦ ⟨p, by have := ha_ge (p + 1); omega⟩
  let jIdx : ℕ → ℕ := fun p ↦ Nat.find (hex_blk p)
  have hjIdx_hi : ∀ p : ℕ, p < aSeq (jIdx p + 1) := fun p ↦ Nat.find_spec (hex_blk p)
  have hjIdx_lo : ∀ {p : ℕ}, 1 ≤ p → aSeq (jIdx p) ≤ p := fun {p} hp ↦ by
    cases h : jIdx p with
    | zero => simpa [ha0] using hp
    | succ k =>
      have hlt_idx : k < jIdx p := by omega
      have hnot : ¬ p < aSeq (k + 1) := Nat.find_min (hex_blk p) hlt_idx
      exact not_lt.mp hnot
  have hjIdx_eq : ∀ {j p : ℕ}, aSeq j ≤ p → p < aSeq (j + 1) → jIdx p = j :=
    fun {j p} hlo hhi ↦ by
      have hle : jIdx p ≤ j := Nat.find_min' (hex_blk p) hhi
      by_contra hne
      have hlt : jIdx p + 1 ≤ j := by omega
      have hbad := (ha_strict.monotone hlt).trans hlo
      linarith [hjIdx_hi p]
  let μ : ℕ → ℝ := fun p ↦
    if p = 0 then 1
    else
      let j := jIdx p
      if p < bSeq j then 2 * quotSeq N p
      else if p < cSeq j then 2 * quotSeq N (bSeq j - 1)
      else (2 : ℝ)⁻¹ * quotSeq N p
  let M : ℕ → ℝ := fun p ↦ N 0 * ∏ i ∈ Finset.Icc 1 p, μ i
  have hμ_pos : ∀ p : ℕ, 0 < μ p := fun p ↦ by
    dsimp only [μ]
    split_ifs
    · exact zero_lt_one
    · exact mul_pos two_pos (hN.quotSeq_pos p)
    · exact mul_pos two_pos (hN.quotSeq_pos (bSeq (jIdx p) - 1))
    · exact mul_pos (by norm_num) (hN.quotSeq_pos p)
  have hM0 : M 0 = N 0 := by simp [M]
  have hM_pos : ∀ p : ℕ, 0 < M p := fun p ↦
    mul_pos (hN.pos 0) (Finset.prod_pos fun i _ ↦ hμ_pos i)
  have hquot_M : ∀ p : ℕ, quotSeq M p = μ p := fun p ↦ by
    cases p with
    | zero => simp [quotSeq_zero, μ]
    | succ n =>
      rw [quotSeq_succ]
      dsimp only [M]
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ← mul_assoc]
      exact mul_div_cancel_left₀ _ (hM_pos n).ne'
  have hμ_bounds : ∀ p ≥ 1, (2 : ℝ)⁻¹ * quotSeq N p ≤ μ p ∧ μ p ≤ 2 * quotSeq N p := fun p hp ↦ by
    have hp0 : p ≠ 0 := by omega
    dsimp only [μ]
    simp only [hp0, ↓reduceIte]
    set j := jIdx p
    have hqN := hN.quotSeq_pos p
    split_ifs with hpb hpc
    · exact ⟨by linarith, le_rfl⟩
    · have hbm1 : 1 ≤ bSeq j - 1 := by have := ha1 j; have := hab j; omega
      have hmono := hN.monotoneOn_quotSeq hbm1 hp (by omega : bSeq j - 1 ≤ p)
      have hmin : ¬ (4 * quotSeq N (bSeq j - 1) < quotSeq N p) := fun hgt ↦
        Nat.find_min (exists_c N hN (bSeq j - 1)) hpc ⟨hp, hgt⟩
      push Not at hmin
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
  have hμ_nz : ∀ {q : ℕ}, q ≠ 0 →
      μ q = if q < bSeq (jIdx q) then 2 * quotSeq N q
        else if q < cSeq (jIdx q) then 2 * quotSeq N (bSeq (jIdx q) - 1)
        else (2 : ℝ)⁻¹ * quotSeq N q := fun {q} hq ↦ by
    dsimp only [μ]; simp only [hq, ↓reduceIte]
  have hμ_step : ∀ p ≥ 1, μ p ≤ μ (p + 1) := fun p hp ↦ by
    have hp0 : p ≠ 0 := by omega
    have hp10 : p + 1 ≠ 0 := by omega
    let j := jIdx p
    have hj0 : jIdx p = j := rfl
    have hlo : aSeq j ≤ p := hjIdx_lo hp
    have hhi : p < aSeq (j + 1) := hjIdx_hi p
    rcases eq_or_lt_of_le (show p + 1 ≤ aSeq (j + 1) from hhi) with hnext | hsame
    · have hcp : ¬ p < cSeq j := by have := hca j; omega
      have hbp : ¬ p < bSeq j := by have := hbc j; omega
      have hμp : μ p = (2 : ℝ)⁻¹ * quotSeq N p := by
        rw [hμ_nz hp0, hj0]; simp only [hbp, hcp, ↓reduceIte]
      have hj1 : jIdx (p + 1) = j + 1 :=
        hjIdx_eq hnext.symm.le (by rw [hnext]; exact ha_strict (Nat.lt_succ_self (j + 1)))
      have hp1_lt : p + 1 < bSeq (j + 1) := by rw [hnext]; exact hab (j + 1)
      have hμp1 : μ (p + 1) = 2 * quotSeq N (p + 1) := by
        rw [hμ_nz hp10, hj1]; simp only [hp1_lt, ↓reduceIte]
      have hq_mono := hN.monotoneOn_quotSeq hp (by omega : 1 ≤ p + 1) (Nat.le_succ p)
      have hq_pos := hN.quotSeq_pos p
      rw [hμp, hμp1]; linarith
    · have hj1 : jIdx (p + 1) = j := hjIdx_eq (hlo.trans (Nat.le_succ p)) hsame
      by_cases hpb : p + 1 < bSeq j
      · have hpb' : p < bSeq j := by omega
        have hμp : μ p = 2 * quotSeq N p := by
          rw [hμ_nz hp0, hj0]; simp only [hpb', ↓reduceIte]
        have hμp1 : μ (p + 1) = 2 * quotSeq N (p + 1) := by
          rw [hμ_nz hp10, hj1]; simp only [hpb, ↓reduceIte]
        rw [hμp, hμp1]
        exact mul_le_mul_of_nonneg_left
          (hN.monotoneOn_quotSeq hp (by omega : 1 ≤ p + 1) (Nat.le_succ p)) zero_le_two
      · by_cases hpb0 : p < bSeq j
        · have hμp : μ p = 2 * quotSeq N (bSeq j - 1) := by
            rw [hμ_nz hp0, hj0]; simp only [hpb0, ↓reduceIte]
            rw [show p = bSeq j - 1 by omega]
          by_cases hpc1 : p + 1 < cSeq j
          · have hμp1 : μ (p + 1) = 2 * quotSeq N (bSeq j - 1) := by
              rw [hμ_nz hp10, hj1]; simp only [hpb, hpc1, ↓reduceIte]
            rw [hμp, hμp1]
          · have heqc : cSeq j = p + 1 := by have := hbc j; omega
            have hμp1 : μ (p + 1) = (2 : ℝ)⁻¹ * quotSeq N (cSeq j) := by
              rw [hμ_nz hp10, hj1]; simp only [hpb, hpc1, ↓reduceIte]; rw [heqc]
            rw [hμp, hμp1]
            linarith [(hc_spec j).2]
        · by_cases hpc1 : p + 1 < cSeq j
          · have hpc : p < cSeq j := by omega
            have hμp : μ p = 2 * quotSeq N (bSeq j - 1) := by
              rw [hμ_nz hp0, hj0]; simp only [hpb0, hpc, ↓reduceIte]
            have hμp1 : μ (p + 1) = 2 * quotSeq N (bSeq j - 1) := by
              rw [hμ_nz hp10, hj1]; simp only [hpb, hpc1, ↓reduceIte]
            rw [hμp, hμp1]
          · by_cases hpc : p < cSeq j
            · have heqc : cSeq j = p + 1 := by omega
              have hμp : μ p = 2 * quotSeq N (bSeq j - 1) := by
                rw [hμ_nz hp0, hj0]; simp only [hpb0, hpc, ↓reduceIte]
              have hμp1 : μ (p + 1) = (2 : ℝ)⁻¹ * quotSeq N (cSeq j) := by
                rw [hμ_nz hp10, hj1]; simp only [hpb, hpc1, ↓reduceIte]; rw [heqc]
              rw [hμp, hμp1]
              linarith [(hc_spec j).2]
            · have hμp : μ p = (2 : ℝ)⁻¹ * quotSeq N p := by
                rw [hμ_nz hp0, hj0]; simp only [hpb0, hpc, ↓reduceIte]
              have hμp1 : μ (p + 1) = (2 : ℝ)⁻¹ * quotSeq N (p + 1) := by
                rw [hμ_nz hp10, hj1]; simp only [hpb, hpc1, ↓reduceIte]
              rw [hμp, hμp1]
              exact mul_le_mul_of_nonneg_left
                (hN.monotoneOn_quotSeq hp (by omega : 1 ≤ p + 1) (Nat.le_succ p)) (by norm_num)
  have hμ_mono : MonotoneOn (quotSeq M) (Set.Ici 1) := by
    intro a ha b hb hab_le
    have ha_one : 1 ≤ a := ha
    clear ha hb
    rw [hquot_M a, hquot_M b]
    induction hab_le with
    | refl => exact le_rfl
    | @step m hm ih => exact ih.trans (hμ_step m (ha_one.trans hm))
  have hM_lc : IsLogConvexSeq M := isLogConvexSeq_of_monotoneOn_quotSeq hM_pos hμ_mono
  have hM_qt : Tendsto (quotSeq M) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun p hp ↦
      (hquot_M p).symm ▸ (hμ_bounds p hp).1⟩) (hN.tendsto_quotSeq.const_mul_atTop (by norm_num))
  have hM_wt : IsLogConvexWeightSeq M :=
    isLogConvexWeightSeq_of_tendsto_quotSeq hM_lc (hM0.trans hN.zero_eq) hM_qt
  have hMN_equiv : SeqEquiv M N := by
    have hprod_bd : ∀ p : ℕ, (2 : ℝ)⁻¹ ^ p * N p ≤ M p ∧ M p ≤ (2 : ℝ) ^ p * N p := fun p ↦ by
      rw [← prod_quotSeq_eq hM_wt.ne_zero hM_wt.zero_eq p,
        ← prod_quotSeq_eq hN.ne_zero hN.zero_eq p]
      have hlo : ∏ i ∈ Finset.Icc 1 p, (2 : ℝ)⁻¹ * quotSeq N i ≤
          ∏ i ∈ Finset.Icc 1 p, quotSeq M i :=
        Finset.prod_le_prod₀ (fun i _ ↦ by positivity [hN.quotSeq_pos i]) fun i hi ↦ by
          rw [hquot_M i]; exact (hμ_bounds i (Finset.mem_Icc.mp hi).1).1
      have hhi : ∏ i ∈ Finset.Icc 1 p, quotSeq M i ≤ ∏ i ∈ Finset.Icc 1 p, 2 * quotSeq N i :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hM_wt.quotSeq_pos i).le) fun i hi ↦ by
          rw [hquot_M i]; exact (hμ_bounds i (Finset.mem_Icc.mp hi).1).2
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hlo hhi
      exact ⟨hlo, hhi⟩
    rw [seqEquiv_iff, seqPreceq_iff_pow_le hM_wt.pos hN.pos hM_wt.zero_eq hN.zero_eq,
      seqPreceq_iff_pow_le hN.pos hM_wt.pos hN.zero_eq hM_wt.zero_eq]
    refine ⟨⟨2, by norm_num, fun p ↦ (hprod_bd p).2⟩, ⟨2, by norm_num, fun p ↦ ?_⟩⟩
    have h1 := (hprod_bd p).1
    rw [inv_pow] at h1
    exact (inv_mul_le_iff₀ (pow_pos two_pos p)).mp h1
  have hinv_r : ∀ j : ℕ,
      M (aSeq j - 1) / N (aSeq j - 1) = (S j).1.2 ∧
        d j * N (bSeq j - 1) ≤ M (bSeq j - 1) ∧
        d j * M (aSeq (j + 1) - 1) ≤ N (aSeq (j + 1) - 1) := by
    have hstep_all : ∀ j : ℕ, M (aSeq j - 1) / N (aSeq j - 1) = (S j).1.2 →
        d j * N (bSeq j - 1) ≤ M (bSeq j - 1) ∧
        d j * M (aSeq (j + 1) - 1) ≤ N (aSeq (j + 1) - 1) ∧
        M (aSeq (j + 1) - 1) / N (aSeq (j + 1) - 1) = (S (j + 1)).1.2 := by
      intro j hrj
      have ha1j : 1 ≤ aSeq j := ha1 j
      have habj : aSeq j < bSeq j := hab j
      have hbcj : bSeq j ≤ cSeq j := hbc j
      have hcaj : cSeq j < aSeq (j + 1) := hca j
      have hdj_pos : 0 < d j := hd j
      have hb_def : bSeq j = aSeq j + kbSeq j := rfl
      have hM_ab : M (bSeq j - 1) =
          M (aSeq j - 1) * ((2 : ℝ) ^ (kbSeq j) * (N (bSeq j - 1) / N (aSeq j - 1))) := by
        have hle : aSeq j - 1 ≤ bSeq j - 1 := by omega
        have hprod : ∏ i ∈ Finset.Ioc (aSeq j - 1) (bSeq j - 1), quotSeq M i =
            (2 : ℝ) ^ (kbSeq j) * ∏ i ∈ Finset.Ioc (aSeq j - 1) (bSeq j - 1), quotSeq N i := by
          have heq : Finset.prod (Finset.Ioc (aSeq j - 1) (bSeq j - 1)) (quotSeq M) =
              ∏ i ∈ Finset.Ioc (aSeq j - 1) (bSeq j - 1), 2 * quotSeq N i := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_mem := Finset.mem_Ioc.mp hi
            have hi0 : i ≠ 0 := by omega
            have hji : jIdx i = j := hjIdx_eq (by omega) (by have := hbcj.trans_lt hcaj; omega)
            have hib : i < bSeq j := by omega
            rw [hquot_M i]
            dsimp only [μ]
            simp only [hi0, hji, hib, ↓reduceIte]
          rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc,
            show (bSeq j - 1) - (aSeq j - 1) = kbSeq j by omega]
        have hN_tel : ∏ i ∈ Finset.Ioc (aSeq j - 1) (bSeq j - 1), quotSeq N i =
            N (bSeq j - 1) / N (aSeq j - 1) :=
          eq_div_of_mul_eq (hN.ne_zero (aSeq j - 1))
            (by rw [mul_comm]; exact mul_prod_Ioc_quotSeq hN.ne_zero hle)
        rw [← mul_prod_Ioc_quotSeq hM_wt.ne_zero hle, hprod, hN_tel]
      have hratio_b : M (bSeq j - 1) / N (bSeq j - 1) = (S j).1.2 * (2 : ℝ) ^ (kbSeq j) := by
        rw [hM_ab, ← hrj]
        field_simp [hN.ne_zero (aSeq j - 1), hN.ne_zero (bSeq j - 1)]
      have hbd_b : d j * N (bSeq j - 1) ≤ M (bSeq j - 1) := by
        rw [← le_div_iff₀ (hN.pos (bSeq j - 1)), hratio_b]
        exact (hkb_spec j).2
      have hM_bc : M (cSeq j - 1) =
          M (bSeq j - 1) * (2 * quotSeq N (bSeq j - 1)) ^ (cSeq j - bSeq j) := by
        have hle : bSeq j - 1 ≤ cSeq j - 1 := by omega
        have heq : ∏ i ∈ Finset.Ioc (bSeq j - 1) (cSeq j - 1), quotSeq M i =
            (2 * quotSeq N (bSeq j - 1)) ^ (cSeq j - bSeq j) := by
          have hcongr : ∏ i ∈ Finset.Ioc (bSeq j - 1) (cSeq j - 1), quotSeq M i =
              ∏ _i ∈ Finset.Ioc (bSeq j - 1) (cSeq j - 1), 2 * quotSeq N (bSeq j - 1) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_mem := Finset.mem_Ioc.mp hi
            have hi0 : i ≠ 0 := by omega
            have hji : jIdx i = j := hjIdx_eq (by omega) (by have := hcaj; omega)
            have hib : ¬ i < bSeq j := by omega
            have hic : i < cSeq j := by omega
            rw [hquot_M i]
            dsimp only [μ]
            simp only [hi0, hji, hib, hic, ↓reduceIte]
          rw [hcongr, Finset.prod_const, Nat.card_Ioc,
            show (cSeq j - 1) - (bSeq j - 1) = cSeq j - bSeq j by omega]
        rw [← mul_prod_Ioc_quotSeq hM_wt.ne_zero hle, heq]
      have hratio_c : M (cSeq j - 1) / N (cSeq j - 1) = rcSeq j := by
        have hMb_eq : M (bSeq j - 1) = (S j).1.2 * (2 : ℝ) ^ (kbSeq j) * N (bSeq j - 1) := by
          rw [← hratio_b, div_mul_cancel₀ _ (hN.ne_zero (bSeq j - 1))]
        rw [hM_bc, hMb_eq]
        dsimp only [rcSeq]
        ring
      have hM_ca : M (aSeq (j + 1) - 1) =
          M (cSeq j - 1) * ((2 : ℝ)⁻¹ ^ (kaSeq j) * (N (aSeq (j + 1) - 1) / N (cSeq j - 1))) := by
        have hle : cSeq j - 1 ≤ aSeq (j + 1) - 1 := by omega
        have hprod : ∏ i ∈ Finset.Ioc (cSeq j - 1) (aSeq (j + 1) - 1), quotSeq M i =
            (2 : ℝ)⁻¹ ^ (kaSeq j) *
              ∏ i ∈ Finset.Ioc (cSeq j - 1) (aSeq (j + 1) - 1), quotSeq N i := by
          have heq : ∏ i ∈ Finset.Ioc (cSeq j - 1) (aSeq (j + 1) - 1), quotSeq M i =
              ∏ i ∈ Finset.Ioc (cSeq j - 1) (aSeq (j + 1) - 1), (2 : ℝ)⁻¹ * quotSeq N i := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_mem := Finset.mem_Ioc.mp hi
            have hi0 : i ≠ 0 := by omega
            have hji : jIdx i = j := hjIdx_eq (by omega) (by omega)
            have hib : ¬ i < bSeq j := by omega
            have hic : ¬ i < cSeq j := by omega
            rw [hquot_M i]
            dsimp only [μ]
            simp only [hi0, hji, hib, hic, ↓reduceIte]
          rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc,
            show (aSeq (j + 1) - 1) - (cSeq j - 1) = kaSeq j by rw [ha_succ j]; omega]
        have hN_tel : ∏ i ∈ Finset.Ioc (cSeq j - 1) (aSeq (j + 1) - 1), quotSeq N i =
            N (aSeq (j + 1) - 1) / N (cSeq j - 1) :=
          eq_div_of_mul_eq (hN.ne_zero (cSeq j - 1))
            (by rw [mul_comm]; exact mul_prod_Ioc_quotSeq hN.ne_zero hle)
        rw [← mul_prod_Ioc_quotSeq hM_wt.ne_zero hle, hprod, hN_tel]
      have hratio_a : M (aSeq (j + 1) - 1) / N (aSeq (j + 1) - 1) = (S (j + 1)).1.2 := by
        rw [hM_ca, hr_succ j, ← hratio_c]
        field_simp [hN.ne_zero (cSeq j - 1), hN.ne_zero (aSeq (j + 1) - 1)]
      have hbd_a : d j * M (aSeq (j + 1) - 1) ≤ N (aSeq (j + 1) - 1) := by
        have hle_inv : rcSeq j * (2 : ℝ)⁻¹ ^ (kaSeq j) ≤ (d j)⁻¹ := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos two_pos (kaSeq j))]
          have h1 := (hka_spec j).2
          calc rcSeq j = (d j)⁻¹ * (d j * rcSeq j) := by
                rw [← mul_assoc, inv_mul_cancel₀ hdj_pos.ne', one_mul]
            _ ≤ (d j)⁻¹ * (2 : ℝ) ^ (kaSeq j) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdj_pos.le)
        have hdiv : M (aSeq (j + 1) - 1) / N (aSeq (j + 1) - 1) ≤ (d j)⁻¹ :=
          (hratio_a.trans (hr_succ j)).le.trans hle_inv
        have h1 : M (aSeq (j + 1) - 1) ≤ (d j)⁻¹ * N (aSeq (j + 1) - 1) :=
          (div_le_iff₀ (hN.pos (aSeq (j + 1) - 1))).mp hdiv
        calc d j * M (aSeq (j + 1) - 1)
            ≤ d j * ((d j)⁻¹ * N (aSeq (j + 1) - 1)) :=
              mul_le_mul_of_nonneg_left h1 hdj_pos.le
          _ = N (aSeq (j + 1) - 1) := by
              rw [← mul_assoc, mul_inv_cancel₀ hdj_pos.ne', one_mul]
      exact ⟨hbd_b, hbd_a, hratio_a⟩
    have hbase : ∀ j : ℕ, M (aSeq j - 1) / N (aSeq j - 1) = (S j).1.2 := fun j ↦ by
      induction j with
      | zero => simp [ha0, hr0, hM0, hN.ne_zero 0]
      | succ k ih => exact (hstep_all k ih).2.2
    intro j
    exact ⟨hbase j, (hstep_all j (hbase j)).1, (hstep_all j (hbase j)).2.1⟩
  exact ⟨M, aSeq, bSeq, hM_wt, hM0, hMN_equiv, ha_strict, hb_strict, ha0,
    fun j ↦ ⟨hab j, (hbc j).trans_lt (hca j)⟩,
    fun j ↦ (hinv_r j).2.1, fun j ↦ (hinv_r j).2.2⟩

/-- `\label{weakerrelationex}`: for every log-convex weight sequence `N`, there exists a
log-convex weight sequence `M` with `M 0 = N 0` and `SeqEquiv M N` such that neither `M ≤ A * N`
nor `N ≤ A * M` holds for any constant `A ≥ 1`. -/
theorem exists_seqEquiv_not_le_const_mul {N : ℕ → ℝ} (hN : IsLogConvexWeightSeq N) :
    ∃ M : ℕ → ℝ, IsLogConvexWeightSeq M ∧ M 0 = N 0 ∧ SeqEquiv M N ∧
      (¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ A * N p) ∧
      (¬ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p) := by
  obtain ⟨M, aSeq, bSeq, hM_wt, hM0, hMN_equiv, _, _, _, _, hbd_b, hbd_a⟩ :=
    exists_seqEquiv_dominating_seq hN (d := fun j : ℕ ↦ (j : ℝ) + 1) (fun j ↦ by positivity)
  refine ⟨M, hM_wt, hM0, hMN_equiv, ?_, ?_⟩
  · rintro ⟨A, _, hbd⟩
    obtain ⟨j, hj⟩ := exists_nat_gt A
    have h1 := hbd (bSeq j - 1)
    have h2 := hbd_b j
    have hNpos := hN.pos (bSeq j - 1)
    have : ((j : ℝ) + 1) * N (bSeq j - 1) ≤ A * N (bSeq j - 1) := h2.trans h1
    nlinarith
  · rintro ⟨A, _, hbd⟩
    obtain ⟨j, hj⟩ := exists_nat_gt A
    have h1 := hbd (aSeq (j + 1) - 1)
    have h2 := hbd_a j
    have hMpos := hM_wt.pos (aSeq (j + 1) - 1)
    have : ((j : ℝ) + 1) * M (aSeq (j + 1) - 1) ≤ A * M (aSeq (j + 1) - 1) := h2.trans h1
    nlinarith

/-- Application of `\label{weakerrelationex}` to `gevreySeq 1` (TeX line 986): there exists a
log-convex weight sequence `M ≈ G¹` with continuous surjective `D` and continuous `J` on
$H^\infty_{v_M}(\mathbb{C})$, yet neither $H^\infty_{v_M}(\mathbb{C}) \subseteq
H^\infty_{v_{G^1}}(\mathbb{C})$ nor $H^\infty_{v_{G^1}}(\mathbb{C}) \subseteq
H^\infty_{v_M}(\mathbb{C})$. -/
theorem exists_gevreyOne_equiv_incomparable_inclusions :
    ∃ M : ℕ → ℝ, ∃ hM : IsLogConvexWeightSeq M,
      SeqEquiv M (gevreySeq 1) ∧
      IsContinuousSurjectiveEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
      IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
      ¬ WeightPreceq (seqWeight M) (seqWeight (gevreySeq 1)) ∧
      ¬ WeightPreceq (seqWeight (gevreySeq 1)) (seqWeight M) ∧
      (∃ f : WeightedEntireInfty (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
        ¬ BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * seqWeight (gevreySeq 1) ‖z‖)) ∧
      (∃ g : WeightedEntireInfty (seqWeight (gevreySeq 1))
          (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq),
        ¬ BddAbove (Set.range fun z : ℂ ↦ ‖g z‖ * seqWeight M ‖z‖)) := by
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  obtain ⟨M, hM, _, hEq, hnotM, hnotG⟩ := exists_seqEquiv_not_le_const_mul hG1
  have h13 : IsContinuousSurjectiveEntireDiff (seqWeight M)
        (isEntireWeight_seqWeight hM.isWeightSeq) ↔ SeqEquiv M (gevreySeq 1) :=
    (isContinuousSurjectiveEntireDiff_seqWeight_tfae hM).out 1 3
  refine ⟨M, hM, hEq, h13.mpr hEq, ((diffIntop_seqWeight_iff hM).1.mpr hEq).2, ?_, ?_,
    exists_weightedEntireInfty_not_bddAbove_of_not_forall_le hM hG1 hnotG,
    exists_weightedEntireInfty_not_bddAbove_of_not_forall_le hG1 hM hnotM⟩
  · rwa [weightPreceq_seqWeight_iff hM hG1]
  · rwa [weightPreceq_seqWeight_iff hG1 hM]

/-! ### Section 3: Exponential Weights `u_α`, `M^α`, and Normalized `u^n_α` (TeX lines 1025–1046) -/

/-- Standard exponential weight `u_α(t) = exp(-α * t)` (TeX line 1025). -/
def expNegAlphaWeight (α t : ℝ) : ℝ := Real.exp (-α * t)

lemma expNegAlphaWeight_def (α t : ℝ) : expNegAlphaWeight α t = Real.exp (-α * t) := rfl

@[simp, grind =] lemma expNegAlphaWeight_apply (α t : ℝ) :
    expNegAlphaWeight α t = Real.exp (-α * t) := rfl

/-- Explicit associated weight sequence `M^α_p = p^p * (e * α)^{-p}` (`\eqref{Malpha}`). -/
def alphaWeightSeq (α : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ p * (Real.exp 1 * α)⁻¹ ^ p

lemma alphaWeightSeq_def (α : ℝ) (p : ℕ) :
    alphaWeightSeq α p = (p : ℝ) ^ p * (Real.exp 1 * α)⁻¹ ^ p := rfl

@[simp, grind =] lemma alphaWeightSeq_apply (α : ℝ) (p : ℕ) :
    alphaWeightSeq α p = (p : ℝ) ^ p * (Real.exp 1 * α)⁻¹ ^ p := rfl

/-- For `α > 0`, `expNegAlphaWeight α` is a log-convex entire weight. -/
theorem isLogConvexEntireWeight_expNegAlpha {α : ℝ} (hα : 0 < α) :
    IsLogConvexEntireWeight (expNegAlphaWeight α) := by
  have heq : expNegAlphaWeight α = dilateWeight (fun t : ℝ ↦ Real.exp (-t)) α := by
    ext t; simp [expNegAlphaWeight_apply, dilateWeight_apply, neg_mul]
  rw [heq]
  exact isLogConvexEntireWeight_dilateWeight isLogConvexEntireWeight_exp_neg hα

/-- `\eqref{Malpha}`: `assocWeightSeq (expNegAlphaWeight α) p = alphaWeightSeq α p` for `α > 0`. -/
theorem assocWeightSeq_expNegAlpha {α : ℝ} (hα : 0 < α) (p : ℕ) :
    assocWeightSeq (expNegAlphaWeight α) p = alphaWeightSeq α p := by
  have hv := (isLogConvexEntireWeight_expNegAlpha hα).isEntireWeight
  cases p with
  | zero => simp [assocWeightSeq_zero hv, expNegAlphaWeight_apply, alphaWeightSeq_apply]
  | succ n =>
    have hp : 1 ≤ n + 1 := Nat.succ_pos n
    have hpR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp
    refine le_antisymm (assocWeightSeq_le _ _ fun t ht ↦ ?_) ?_
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
          zero_pow, zero_mul, alphaWeightSeq_apply]
        positivity
      · let u : ℝ := t * α / ((n + 1 : ℕ) : ℝ)
        have hu_pos : 0 < u := div_pos (mul_pos htpos hα) hpR
        have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
        have hexp_u : u ^ (n + 1) ≤ Real.exp (α * t - ((n + 1 : ℕ) : ℝ)) := by
          have hmul : ((n + 1 : ℕ) : ℝ) * Real.log u ≤ α * t - ((n + 1 : ℕ) : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hlog hpR.le
            have h2 : ((n + 1 : ℕ) : ℝ) * (u - 1) = α * t - ((n + 1 : ℕ) : ℝ) := by
              dsimp only [u]; field_simp [hpR.ne']
            exact h1.trans_eq h2
          calc u ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log u) := by
                rw [Real.exp_nat_mul, Real.exp_log hu_pos]
            _ ≤ Real.exp (α * t - ((n + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hmul
        have hbase_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) * Real.exp (-α * t) := by positivity
        have h1 := mul_le_mul_of_nonneg_right hexp_u hbase_nn
        have hL : u ^ (n + 1) * ((((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) * Real.exp (-α * t)) =
            t ^ (n + 1) * expNegAlphaWeight α t := by
          dsimp only [u]
          rw [expNegAlphaWeight_apply, ← mul_assoc, ← mul_pow]
          have hcancel : t * α / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / α) = t := by
            field_simp [hpR.ne', hα.ne']
          rw [hcancel]
        have hexp_n : Real.exp (-(((n + 1 : ℕ) : ℝ))) = (Real.exp 1)⁻¹ ^ (n + 1) := by
          rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul, mul_one]
        have hR : Real.exp (α * t - ((n + 1 : ℕ) : ℝ)) *
            ((((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) * Real.exp (-α * t)) =
            alphaWeightSeq α (n + 1) := by
          rw [sub_eq_add_neg, Real.exp_add, hexp_n]
          have hexp_cancel : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (α * t) * (Real.exp 1)⁻¹ ^ (n + 1) *
                ((((n + 1 : ℕ) : ℝ) / α) ^ (n + 1) * Real.exp (-α * t))
              = (Real.exp (α * t) * Real.exp (-α * t)) *
                  (((n + 1 : ℕ) : ℝ) ^ (n + 1) *
                    ((Real.exp 1)⁻¹ ^ (n + 1) * α⁻¹ ^ (n + 1))) := by
                rw [div_pow, div_eq_mul_inv, ← inv_pow]; ring
            _ = alphaWeightSeq α (n + 1) := by
                rw [hexp_cancel, one_mul, ← mul_pow, ← mul_inv, alphaWeightSeq_apply]
        rwa [hL, hR] at h1
    · let t₀ : ℝ := ((n + 1 : ℕ) : ℝ) / α
      have ht₀ : 0 ≤ t₀ := div_nonneg hpR.le hα.le
      have hexp_n : Real.exp (-(((n + 1 : ℕ) : ℝ))) = (Real.exp 1)⁻¹ ^ (n + 1) := by
        rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul, mul_one]
      have heq : t₀ ^ (n + 1) * expNegAlphaWeight α t₀ = alphaWeightSeq α (n + 1) := by
        dsimp only [t₀]
        rw [expNegAlphaWeight_apply, show -α * (((n + 1 : ℕ) : ℝ) / α) = -(((n + 1 : ℕ) : ℝ)) by
            field_simp [hα.ne'], hexp_n, div_pow, div_eq_mul_inv, ← inv_pow]
        calc (((n + 1 : ℕ) : ℝ) ^ (n + 1) * α⁻¹ ^ (n + 1)) * (Real.exp 1)⁻¹ ^ (n + 1)
            = ((n + 1 : ℕ) : ℝ) ^ (n + 1) * ((Real.exp 1)⁻¹ ^ (n + 1) * α⁻¹ ^ (n + 1)) := by ring
          _ = alphaWeightSeq α (n + 1) := by rw [← mul_pow, ← mul_inv, alphaWeightSeq_apply]
      exact heq ▸ le_assocWeightSeq hv (n + 1) ht₀

/-- `\eqref{Malphadef1}`: two-sided Gevrey-1 comparison for `alphaWeightSeq α`. -/
theorem alphaWeightSeq_gevreyOne_bounds {α : ℝ} (hα : 0 < α) (p : ℕ) :
    (Real.exp 1 * α)⁻¹ ^ p * gevreySeq 1 p ≤ alphaWeightSeq α p ∧
      alphaWeightSeq α p ≤ α⁻¹ ^ p * gevreySeq 1 p := by
  rw [alphaWeightSeq_apply, gevreySeq_one_eq_factorial]
  refine ⟨mul_le_mul_of_nonneg_left (factorial_le_pow_self p) (by positivity) |>.trans_eq
      (mul_comm _ _), ?_⟩
  have hfac : (p : ℝ) ^ p ≤ Real.exp 1 ^ p * (p.factorial : ℝ) := by
    simpa [← Real.exp_nat_mul, mul_one] using pow_self_le_exp_mul_factorial p
  calc (p : ℝ) ^ p * (Real.exp 1 * α)⁻¹ ^ p
      ≤ (Real.exp 1 ^ p * (p.factorial : ℝ)) * (Real.exp 1 * α)⁻¹ ^ p :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (Real.exp 1 * (Real.exp 1 * α)⁻¹) ^ p * (p.factorial : ℝ) := by rw [mul_pow]; ring
    _ = α⁻¹ ^ p * (p.factorial : ℝ) := by
        congr 2; field_simp [(Real.exp_pos 1).ne', hα.ne']

/-- For `α > 0`, `alphaWeightSeq α` is a log-convex weight sequence. -/
theorem isLogConvexWeightSeq_alphaWeightSeq {α : ℝ} (hα : 0 < α) :
    IsLogConvexWeightSeq (alphaWeightSeq α) := by
  have heq : assocWeightSeq (expNegAlphaWeight α) = alphaWeightSeq α :=
    funext (assocWeightSeq_expNegAlpha hα)
  exact heq ▸ isLogConvexWeightSeq_assocWeightSeq
    (isLogConvexEntireWeight_expNegAlpha hα).isEntireWeight
    (by simp [expNegAlphaWeight_apply])

/-- For `α > 0`, `alphaWeightSeq α ≈ gevreySeq 1`. -/
theorem seqEquiv_alphaWeightSeq_gevreyOne {α : ℝ} (hα : 0 < α) :
    SeqEquiv (alphaWeightSeq α) (gevreySeq 1) := by
  have hM := isLogConvexWeightSeq_alphaWeightSeq hα
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  rw [seqEquiv_iff, seqPreceq_iff_pow_le hM.pos hG1.pos hM.zero_eq hG1.zero_eq,
    seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq]
  refine ⟨⟨max α⁻¹ 1, le_max_right _ _, fun p ↦ ?_⟩,
    ⟨max (Real.exp 1 * α) 1, le_max_right _ _, fun p ↦ ?_⟩⟩
  · exact (alphaWeightSeq_gevreyOne_bounds hα p).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hα.le) (le_max_left _ _) p)
        (hG1.pos p).le)
  · have hlow := (alphaWeightSeq_gevreyOne_bounds hα p).1
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos (by positivity) p)] at hlow
    exact hlow.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) p) (hM.pos p).le)

/-- Log-convex normalization `u^n_α` of `expNegAlphaWeight α` (TeX lines 1038–1046). -/
def normExpNegAlphaWeight (α : ℝ) (hα : 0 < α) : ℝ → ℝ :=
  normalizeLogConvexEntireWeight (expNegAlphaWeight α) (isLogConvexEntireWeight_expNegAlpha hα)

theorem normExpNegAlphaWeight_def (α : ℝ) (hα : 0 < α) :
    normExpNegAlphaWeight α hα =
      normalizeLogConvexEntireWeight (expNegAlphaWeight α)
        (isLogConvexEntireWeight_expNegAlpha hα) := rfl

/-- Full specification of `normExpNegAlphaWeight α hα`, including `\eqref{ualphanvsualphaequ}` and
`\eqref{Malphauequ}`. -/
theorem normExpNegAlphaWeight_spec {α : ℝ} (hα : 0 < α) :
    IsNormalizedEntireWeight (normExpNegAlphaWeight α hα) ∧
      IsLogConvexEntireWeight (normExpNegAlphaWeight α hα) ∧
      (∃ r₀ ≥ (1 : ℝ), ∀ t ≥ r₀, normExpNegAlphaWeight α hα t = expNegAlphaWeight α t) ∧
      (∃ A₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        A₁⁻¹ * expNegAlphaWeight α t ≤ normExpNegAlphaWeight α hα t ∧
          normExpNegAlphaWeight α hα t ≤ A₁ * expNegAlphaWeight α t) ∧
      (∃ A₁ ≥ (1 : ℝ), ∀ p : ℕ,
        A₁⁻¹ * alphaWeightSeq α p ≤ assocWeightSeq (normExpNegAlphaWeight α hα) p ∧
          assocWeightSeq (normExpNegAlphaWeight α hα) p ≤ A₁ * alphaWeightSeq α p) ∧
      IsLCWeightSeq (assocWeightSeq (normExpNegAlphaWeight α hα)) ∧
      SeqEquiv (assocWeightSeq (normExpNegAlphaWeight α hα)) (gevreySeq 1) := by
  rw [normExpNegAlphaWeight_def]
  set hlc := isLogConvexEntireWeight_expNegAlpha hα
  obtain ⟨hnorm, hvn_lc, hr₀, hequiv⟩ :=
    normalizeLogConvexEntireWeight_spec (expNegAlphaWeight α) hlc
  have htw := (weightEquiv_iff_two_sided (fun _ ht ↦ hlc.isEntireWeight.nonneg ht)
    (fun _ ht ↦ hnorm.isEntireWeight.nonneg ht)).mp hequiv
  obtain ⟨hseq_cmp, hseq_eq⟩ := assocWeightSeq_normalizeLogConvexEntireWeight hlc
  have heq_alpha : assocWeightSeq (expNegAlphaWeight α) = alphaWeightSeq α :=
    funext (assocWeightSeq_expNegAlpha hα)
  rw [heq_alpha] at hseq_cmp hseq_eq
  have hM_lc : IsLCWeightSeq (assocWeightSeq
      (normalizeLogConvexEntireWeight (expNegAlphaWeight α) hlc)) :=
    isLCWeightSeq_assocWeightSeq hnorm
  have hM_equiv : SeqEquiv (assocWeightSeq
      (normalizeLogConvexEntireWeight (expNegAlphaWeight α) hlc)) (gevreySeq 1) :=
    SeqEquiv.trans hseq_eq.symm (seqEquiv_alphaWeightSeq_gevreyOne hα)
      hM_lc.isWeightSeq.pos (isLogConvexWeightSeq_alphaWeightSeq hα).pos
      isLCWeightSeq_gevreyOne.isWeightSeq.pos
  exact ⟨hnorm, hvn_lc, hr₀, htw, hseq_cmp, hM_lc, hM_equiv⟩

/-! ### Section 4: Plateau Arguments for `\label{orliczpaperrem}` (TeX lines 1050–1056) -/

/-- First plateau bound in `\label{orliczpaperrem}`: on a strict jump
$\mu_j < \mu_{j+1} = \dots = \mu_{j+1+\ell}$, $t < \lambda_{\lceil j / c_1 \rceil}$ on
$[\mu_j, \mu_{j+1})$ implies $\mu_{j+1+i} \le \lambda_{\lceil (j+i)/c_1 \rceil}$ for all
$0 \le i \le \ell$. -/
theorem orlicz_plateau_upper {M L : ℕ → ℝ}
    (hL : IsLogConvexWeightSeq L) {c₁ : ℝ} (hc₁ : 0 < c₁) {j ℓ : ℕ} (hj : 1 ≤ j)
    (hstrict : quotSeq M j < quotSeq M (j + 1))
    (hplat : ∀ i ≤ ℓ, quotSeq M (j + 1 + i) = quotSeq M (j + 1))
    (hbound : ∀ t ∈ Set.Ico (quotSeq M j) (quotSeq M (j + 1)),
      t < quotSeq L (Nat.ceil ((j : ℝ) / c₁))) :
    ∀ i ≤ ℓ, quotSeq M (j + 1 + i) ≤ quotSeq L (Nat.ceil (((j + i : ℕ) : ℝ) / c₁)) := by
  have hbase : quotSeq M (j + 1) ≤ quotSeq L (Nat.ceil ((j : ℝ) / c₁)) := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := max (quotSeq M j) (quotSeq L (Nat.ceil ((j : ℝ) / c₁)))
    have ht_mem : t ∈ Set.Ico (quotSeq M j) (quotSeq M (j + 1)) :=
      ⟨le_max_left _ _, max_lt hstrict hlt⟩
    have ht_lt := hbound t ht_mem
    have ht_ge : quotSeq L (Nat.ceil ((j : ℝ) / c₁)) ≤ t := le_max_right _ _
    linarith
  have hceil1 : 1 ≤ Nat.ceil ((j : ℝ) / c₁) :=
    Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hj) hc₁)
  intro i hi
  have hmono_ceil : Nat.ceil ((j : ℝ) / c₁) ≤ Nat.ceil (((j + i : ℕ) : ℝ) / c₁) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right j i) hc₁.le)
  rw [hplat i hi]
  exact hbase.trans (hL.monotoneOn_quotSeq hceil1 (hceil1.trans hmono_ceil) hmono_ceil)

/-- Second plateau bound in `\label{orliczpaperrem}`: on a plateau
$\mu_j = \dots = \mu_{j+\ell}$, evaluating the lower bound at $t = \mu_{j+\ell}$ yields
$\lambda_{\lfloor (j+\ell)/c_2 \rfloor} \le \mu_{j+\ell}$, which by log-convexity of `L`
propagates to $\lambda_{\lfloor (j+i)/c_2 \rfloor} \le \mu_{j+i}$ for all $0 \le i \le \ell$. -/
theorem orlicz_plateau_lower {M L : ℕ → ℝ}
    (hL : IsLogConvexWeightSeq L) {c₂ : ℝ} (hc₂ : 0 < c₂) {j ℓ : ℕ} (hj : c₂ ≤ (j : ℝ))
    (hplat : ∀ i ≤ ℓ, quotSeq M (j + i) = quotSeq M (j + ℓ))
    (hbound : quotSeq L (Nat.floor (((j + ℓ : ℕ) : ℝ) / c₂)) ≤ quotSeq M (j + ℓ)) :
    ∀ i ≤ ℓ, quotSeq L (Nat.floor (((j + i : ℕ) : ℝ) / c₂)) ≤ quotSeq M (j + i) := by
  intro i hi
  have hfl_ge : 1 ≤ Nat.floor (((j + i : ℕ) : ℝ) / c₂) := by
    rw [Nat.one_le_floor_iff]
    refine (one_le_div hc₂).mpr (hj.trans ?_)
    exact_mod_cast Nat.le_add_right j i
  have hfl_mono : Nat.floor (((j + i : ℕ) : ℝ) / c₂) ≤ Nat.floor (((j + ℓ : ℕ) : ℝ) / c₂) :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hi j) hc₂.le)
  rw [hplat i hi]
  exact (hL.monotoneOn_quotSeq hfl_ge (hfl_ge.trans hfl_mono) hfl_mono).trans hbound

end Papers.arxiv_2610_11902
