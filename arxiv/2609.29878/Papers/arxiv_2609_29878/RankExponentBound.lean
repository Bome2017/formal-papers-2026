module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2609_29878.Conjectures
public import Papers.arxiv_2609_29878.GroupAlgebraProb
public import TauCeti.NumberTheory.LcmUpto

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannPerronKernel
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBlaschke
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_29878.ChebyshevTableUpper

/-!
# Unconditional Rank–Exponent Upper Bound for Davenport's Constant (`arXiv:2609.29878`)

Formalizes the Chebyshev $\psi$-function estimates and the main uniform upper bound from Section 6
of Guoqing Wang, *Disproving Conjectures on the Davenport and Narkiewicz Constants*
(`arXiv:2609.29878`):
- the identity $\psi(n) = \log \mathrm{lcm}(1, \dots, n)$ for integers $n \ge 1$ (indeed all
  $n \in \mathbb{N}$) and the global Rosser--Schoenfeld bound
  $\psi(x) < \min\{1.03883\,x,\; 1.01624\,x + 1.42620\sqrt{x}\}$ for all real $x > 0$
  (`\label{ub:lem:lcm}`),
- the linear-logarithmic Chebyshev inequality $\psi(x) < h x + \log(c x) - u$ for $c = 16 / 5$,
  $u = 1 - 1 / c$, $h = c - 1 - \log c$, and all real $x \ge 2$ (`\label{ub:lem:numerical}`),
- the unconditional uniform upper bound $D(G) \le \lfloor \frac{16}{5} r(G) \exp(G) \rfloor \le
  \frac{16}{5} r(G) \exp(G)$ for every nontrivial finite abelian group $G$
  (`\label{thm:rank-exponent}`),
- the combined bound $D(G) \le \exp(G) \min\{1 + \log(|G|/\exp(G)), \frac{16}{5} r(G)\}$ with
  van Emde Boas--Kruyswijk (`lines 1304–1306`) and the direct bound $D(G) \le 3.21\,r(G)\exp(G)$
  from `\label{ub:lem:lcm}` (`lines 1378–1386`), and
- the equivalence between linear rank–exponent excess bounds $\delta(G) \le C\,r(G)\exp(G)$ and
  uniform power-group bounds $D((\mathbb{Z}/n\mathbb{Z})^r) \le K\,r n$ (Section 6,
  `lines 1337–1344`).

## Main declarations

- `Papers.«arxiv-2609.29878».psi_nat_eq_log_lcmUpto`,
  `Papers.«arxiv-2609.29878».psi_lt_rosser_schoenfeld_first`,
  `Papers.«arxiv-2609.29878».psi_lt_min_rosser_schoenfeld`
  (`\label{ub:lem:lcm}`).
- `Papers.«arxiv-2609.29878».psi_lt_linear_log_bound` (`\label{ub:lem:numerical}`).
- `Papers.«arxiv-2609.29878».davenportConstant_le_rank_mul_exponent`,
  `Papers.«arxiv-2609.29878».davenportConstant_le_floor_rank_mul_exponent`
  (`\label{thm:rank-exponent}`).
- `Papers.«arxiv-2609.29878».davenportConstant_le_exponent_mul_min_log_rank`
  (Section 6, `lines 1304–1306`).
- `Papers.«arxiv-2609.29878».davenportConstant_le_321_div_100_mul_rank_mul_exponent`
  (Section 6, `lines 1378–1386`).
- `Papers.«arxiv-2609.29878».davenportExcess_le_iff_davenportConstant_pi_zmod_le`
  (Section 6, `lines 1337–1344`).

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- Section 6 (`lines 1304–1306`, `1337–1413`, `1746–1749`):
  - Lines 1304–1306: `davenportConstant_le_exponent_mul_min_log_rank`.
  - Lines 1337–1344: `davenportExcess_le_iff_davenportConstant_pi_zmod_le`.
  - `\label{ub:lem:lcm}`: `psi_nat_eq_log_lcmUpto`, `psi_lt_rosser_schoenfeld_first`,
    `psi_lt_min_rosser_schoenfeld`.
  - Lines 1378–1386: `davenportConstant_le_321_div_100_mul_rank_mul_exponent`.
  - `\label{ub:lem:numerical}`: `psi_lt_linear_log_bound`.
  - `\label{thm:rank-exponent}`: `davenportConstant_le_rank_mul_exponent`,
    `davenportConstant_le_floor_rank_mul_exponent`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid

/-! ### 1. Explicit upper bounds on Chebyshev's $\psi(x)$ (`\label{ub:lem:lcm}`) -/

/-- Prime-factorization identity (`\label{ub:lem:lcm}`, part 1): for every natural number $n$
(in particular $n \ge 1$), $\psi(n) = \log \mathrm{lcm}(1, \dots, n)$. -/
theorem psi_nat_eq_log_lcmUpto (n : ℕ) :
    Chebyshev.psi (n : ℝ) = Real.log (Nat.lcmUpto n : ℝ) :=
  Chebyshev.psi_eq_log_lcmUpto n

private lemma analyticOrderNatAt_xi_eq_zetaZeroMult
    (ρ : Complex.ZetaZeroSupport) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) =
      Complex.zetaZeroMult ρ := by
  have han : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hne_top : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) ≠ ⊤ := by
    intro htop
    have heq : Set.EqOn TauCeti.LFunctions.zetaEntireCompletion 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ (ρ : ℂ)) (analyticOrderAt_eq_top.mp htop)
    exact ExplicitPrimeAbundancy.zetaEntireCompletion_half_ne_zero (heq (Set.mem_univ (1 / 2 : ℂ)))
  have hmer : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) =
      (analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ)).map Nat.cast :=
    (han (ρ : ℂ) (Set.mem_univ _)).meromorphicOrderAt_eq
  cases ho : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) with
  | top => exact (hne_top ho).elim
  | coe m =>
    have hm1 : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) = m := by
      simp [analyticOrderNatAt, ho]
    have hm2 : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) = (m : ℤ) := by
      rw [hmer, ho]; rfl
    rw [hm1, Complex.zetaZeroMult_def, han.meromorphicOn.divisor_apply (Set.mem_univ _), hm2]
    simp

private lemma fiberwise_zetaZero_sum {B : ℝ} (_hB : 0 ≤ B)
    (P : ℝ → Prop) [DecidablePred P] (hP : ∀ t, P t → 0 < t ∧ t ≤ B) (g : ℂ → ℝ) :
    ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip B).toFinset.filter
        (fun ρ ↦ P ρ.im),
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * g ρ =
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (B + 1)).toFinset.filter
        (fun i ↦ P (Complex.zetaZeroVal i).im), g (Complex.zetaZeroVal i) := by
  let ξ := TauCeti.LFunctions.zetaEntireCompletion
  let S₀ : Finset ℂ :=
    (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip B).toFinset
  let S : Finset ℂ := S₀.filter fun ρ ↦ P ρ.im
  let F : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (B + 1)).toFinset
  let G : Finset Complex.ZetaZeroIdx := F.filter fun i ↦ P (Complex.zetaZeroVal i).im
  change (∑ ρ ∈ S, (analyticOrderNatAt ξ ρ : ℝ) * g ρ) = ∑ i ∈ G, g (Complex.zetaZeroVal i)
  have hG_maps : ∀ i ∈ G, Complex.zetaZeroVal i ∈ S := by
    intro i hi
    have hi_cond : P (Complex.zetaZeroVal i).im := (Finset.mem_filter.mp hi).2
    have hbd := hP _ hi_cond
    have hξ : ξ (Complex.zetaZeroVal i) = 0 := Complex.zetaEntireCompletion_zetaZeroVal i
    have hS₀ : Complex.zetaZeroVal i ∈ S₀ := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hξ, by rw [abs_of_pos hbd.1]; exact hbd.2⟩
    exact Finset.mem_filter.mpr ⟨hS₀, hi_cond⟩
  rw [← Finset.sum_fiberwise_of_maps_to hG_maps (fun i ↦ g (Complex.zetaZeroVal i))]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hρS₀ : ρ ∈ S₀ := (Finset.mem_filter.mp hρ).1
  have hρ_cond : P ρ.im := (Finset.mem_filter.mp hρ).2
  have hbd := hP _ hρ_cond
  have hξ : ξ ρ = 0 := ((Set.Finite.mem_toFinset _).mp hρS₀).1
  have hdiv_ne : MeromorphicOn.divisor ξ Set.univ ρ ≠ 0 :=
    (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hξ
  let ρs : Complex.ZetaZeroSupport := ⟨ρ, hdiv_ne⟩
  have hconst : ∑ i ∈ G.filter (fun i ↦ Complex.zetaZeroVal i = ρ),
      g (Complex.zetaZeroVal i) =
      ((G.filter fun i ↦ Complex.zetaZeroVal i = ρ).card : ℝ) * g ρ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hconst]
  have hcard : (G.filter fun i ↦ Complex.zetaZeroVal i = ρ).card =
      Complex.zetaZeroMult ρs := by
    rw [← Fintype.card_fin (Complex.zetaZeroMult ρs), ← Finset.card_univ]
    refine Finset.card_bij (fun i hi ↦
        Fin.cast (congrArg Complex.zetaZeroMult
          (Subtype.ext ((Complex.zetaZeroVal_def i).symm.trans (Finset.mem_filter.mp hi).2))) i.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (i₁.1 : ℂ) = ρ :=
        (Complex.zetaZeroVal_def i₁).symm.trans (Finset.mem_filter.mp hi₁).2
      have h2 : (i₂.1 : ℂ) = ρ :=
        (Complex.zetaZeroVal_def i₂).symm.trans (Finset.mem_filter.mp hi₂).2
      have hs : i₁.1 = i₂.1 := Subtype.ext (h1.trans h2.symm)
      cases i₁ with | mk s₁ k₁ =>
      cases i₂ with | mk s₂ k₂ =>
      dsimp only at hs heq
      subst hs
      congr 1
      simpa [Fin.ext_iff] using heq
    · intro k _
      let j : Complex.ZetaZeroIdx := ⟨ρs, k⟩
      have hj_val : Complex.zetaZeroVal j = ρ := Complex.zetaZeroVal_def j
      have hj_F : j ∈ F := by
        rw [Set.Finite.mem_toFinset]
        change (Complex.zetaZeroVal j).im ∈ Set.Ioo 0 (B + 1)
        rw [hj_val]
        exact ⟨hbd.1, by linarith [hbd.2]⟩
      have hj_G : j ∈ G := Finset.mem_filter.mpr ⟨hj_F, by rw [hj_val]; exact hρ_cond⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj_G, hj_val⟩, rfl⟩
  rw [hcard, analyticOrderNatAt_xi_eq_zetaZeroMult ρs]

private lemma integral_one_div_pow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ t in a..b, (1 / t ^ (n + 1) : ℝ) ≤ 1 / ((n : ℝ) * a ^ n) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_eq_add_one]
  have hn0 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -((((m + 1 : ℕ) : ℝ) * s ^ (m + 1))⁻¹))
        (1 / t ^ (m + 1 + 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := (hasDerivAt_pow (m + 1) t).const_mul ((m + 1 : ℕ) : ℝ)
    have hinv := (hd.inv (mul_ne_zero hn0 (pow_ne_zero (m + 1) ht0))).neg
    refine hinv.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    have hpm : t ^ m ≠ 0 := pow_ne_zero m ht0
    rw [pow_succ t (m + 1), pow_succ t m]
    field_simp
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / t ^ (m + 1 + 1) : ℝ)) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_pow (m + 1 + 1)) fun t ht ↦
      pow_ne_zero (m + 1 + 1) (by linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  have hb_pos : 0 < b := ha.trans_le hab
  have hpos_b : 0 ≤ (((m + 1 : ℕ) : ℝ) * b ^ (m + 1))⁻¹ := by positivity
  linarith [show -((((m + 1 : ℕ) : ℝ) * b ^ (m + 1))⁻¹) -
      -((((m + 1 : ℕ) : ℝ) * a ^ (m + 1))⁻¹) =
    1 / (((m + 1 : ℕ) : ℝ) * a ^ (m + 1)) - (((m + 1 : ℕ) : ℝ) * b ^ (m + 1))⁻¹ by
    rw [one_div]; ring]

private lemma integral_four_div_pow_five_eq {γ b : ℝ} (hγ : 0 < γ) (hγb : γ ≤ b) :
    ∫ t in γ..b, (4 / t ^ 5 : ℝ) = 1 / γ ^ 4 - 1 / b ^ 4 := by
  have hderiv : ∀ t ∈ Set.uIcc γ b,
      HasDerivAt (fun s : ℝ ↦ -(s ^ 4)⁻¹) (4 / t ^ 5) t := by
    intro t ht
    rw [Set.uIcc_of_le hγb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := ((hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht0)).neg
    refine h1.congr_deriv ?_
    field_simp [ht0]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (4 / t ^ 5 : ℝ)) (Set.Icc γ b) :=
    continuousOn_const.div (continuousOn_pow 5) fun t ht ↦ pow_ne_zero 5 (by linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hγb)]
  rw [one_div, one_div]; ring

private lemma layer_cake_inv_pow_four {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (G : Finset Complex.ZetaZeroIdx)
    (hG : ∀ i ∈ G, a < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im ≤ b) :
    ∑ i ∈ G, (1 / (Complex.zetaZeroVal i).im ^ 4 : ℝ) =
      (∫ t in a..b, ((G.filter fun i ↦ (Complex.zetaZeroVal i).im < t).card : ℝ) * (4 / t ^ 5)) +
        (G.card : ℝ) / b ^ 4 := by
  have hint_piece : ∀ i ∈ G,
      IntervalIntegrable (fun t : ℝ ↦ if (Complex.zetaZeroVal i).im < t then (4 / t ^ 5 : ℝ) else 0)
        MeasureTheory.volume a b ∧
      1 / (Complex.zetaZeroVal i).im ^ 4 - 1 / b ^ 4 =
        ∫ t in a..b, if (Complex.zetaZeroVal i).im < t then (4 / t ^ 5 : ℝ) else 0 := by
    intro i hi
    set γ : ℝ := (Complex.zetaZeroVal i).im
    have hγ_lo : a < γ := (hG i hi).1
    have hγ_hi : γ ≤ b := (hG i hi).2
    have hγ_pos : 0 < γ := ha.trans hγ_lo
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ if γ < t then (4 / t ^ 5 : ℝ) else 0)
        MeasureTheory.volume a γ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc a γ), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hγ_lo.le]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [not_lt.mpr ht.2]
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ if γ < t then (4 / t ^ 5 : ℝ) else 0)
        MeasureTheory.volume γ b := by
      have hc : ContinuousOn (fun t : ℝ ↦ (4 / t ^ 5 : ℝ)) (Set.Icc γ b) :=
        continuousOn_const.div (continuousOn_pow 5) fun t ht ↦
          pow_ne_zero 5 (by linarith [ht.1])
      refine (hc.intervalIntegrable_of_Icc hγ_hi).congr_ae ?_
      change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc γ b), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hγ_hi]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [ht.1]
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hz1 : ∫ t in a..γ, (if γ < t then (4 / t ^ 5 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hγ_lo.le]
      have heq : ∫ t in Set.Ioc a γ, (if γ < t then (4 / t ^ 5 : ℝ) else 0) =
          ∫ _ in Set.Ioc a γ, (0 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
          fun t ht ↦ by simp [not_lt.mpr ht.2]
      rw [heq, MeasureTheory.integral_zero]
    have hz2 : ∫ t in γ..b, (if γ < t then (4 / t ^ 5 : ℝ) else 0) =
        ∫ t in γ..b, (4 / t ^ 5 : ℝ) := by
      rw [intervalIntegral.integral_of_le hγ_hi, intervalIntegral.integral_of_le hγ_hi]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        fun t ht ↦ by simp [ht.1]
    rw [hz1, zero_add, hz2, integral_four_div_pow_five_eq hγ_pos hγ_hi]
  have hsum_sub :
      (∑ i ∈ G, (1 / (Complex.zetaZeroVal i).im ^ 4 - 1 / b ^ 4 : ℝ)) =
        ∫ t in a..b, ∑ i ∈ G,
          (if (Complex.zetaZeroVal i).im < t then (4 / t ^ 5 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (hint_piece i hi).1)]
    exact Finset.sum_congr rfl fun i hi ↦ (hint_piece i hi).2
  have hcongr : (fun t : ℝ ↦ ∑ i ∈ G,
        (if (Complex.zetaZeroVal i).im < t then (4 / t ^ 5 : ℝ) else 0)) =
      fun t : ℝ ↦ ((G.filter fun i ↦ (Complex.zetaZeroVal i).im < t).card : ℝ) * (4 / t ^ 5) := by
    ext t
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcongr] at hsum_sub
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_sub
  have hmul : (G.card : ℝ) * (1 / b ^ 4) = (G.card : ℝ) / b ^ 4 := by ring
  linarith

private lemma zetaZeroIdx_pow_four_tail_le {a b : ℝ} (ha : 20 ≤ a) (hab : a ≤ b)
    (G : Finset Complex.ZetaZeroIdx)
    (hG : ∀ i ∈ G, a < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im ≤ b) :
    ∑ i ∈ G, (1 / (Complex.zetaZeroVal i).im ^ 4 : ℝ) ≤
      (7 * Real.log (a / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * a ^ 3) +
        (15 * Real.log a + 79) / a ^ 4 := by
  let b1 : ℝ := b + 1
  have hab1 : a ≤ b1 := by linarith
  have ha_pos : 0 < a := by linarith
  have hb1_pos : 0 < b1 := by linarith
  let K : ℝ := 2 * Real.pi * Real.exp 1
  have hK_pos : 0 < K := by positivity
  have hK_lt_20 : K < 20 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    dsimp only [K]; nlinarith [Real.pi_pos, Real.exp_pos 1]
  have haK_ge1 : 1 ≤ a / K := (one_le_div hK_pos).mpr (hK_lt_20.le.trans ha)
  have hlog_aK_nn : 0 ≤ Real.log (a / K) := Real.log_nonneg haK_ge1
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hG1 : ∀ i ∈ G, a < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im ≤ b1 :=
    fun i hi ↦ ⟨(hG i hi).1, (hG i hi).2.trans (by linarith)⟩
  have hcake := layer_cake_inv_pow_four ha_pos hab1 G hG1
  let c1 : ℝ := Real.log (a / K) / (2 * Real.pi) + 5 / a
  let c2 : ℝ := 1 / (2 * Real.pi * a)
  let c3 : ℝ := 10 * Real.log a + 44
  have hpt : ∀ t ∈ Set.Icc a b1,
      ((G.filter fun i ↦ (Complex.zetaZeroVal i).im < t).card : ℝ) * (4 / t ^ 5) ≤
        c1 * (4 / t ^ 4) + c2 * (4 / t ^ 3) + c3 * (4 / t ^ 5) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    let Ft : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 t).toFinset
    let Fa : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 a).toFinset
    have hFa_sub : Fa ⊆ Ft := by
      intro i hi
      rw [Set.Finite.mem_toFinset] at hi ⊢
      exact ⟨hi.1, hi.2.trans_le ht.1⟩
    have hflt_sub : G.filter (fun i ↦ (Complex.zetaZeroVal i).im < t) ⊆ Ft \ Fa := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hlo := (hG i hi.1).1
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact ⟨⟨ha_pos.trans hlo, hi.2⟩, fun hlt ↦ (not_lt.mpr hlo.le) hlt.2⟩
    have hcard_le : (G.filter (fun i ↦ (Complex.zetaZeroVal i).im < t)).card ≤
        Complex.zetaZeroCount t - Complex.zetaZeroCount a := by
      rw [Complex.zetaZeroCount_eq_card t, Complex.zetaZeroCount_eq_card a,
        ← Finset.card_sdiff_of_subset hFa_sub]
      exact Finset.card_le_card hflt_sub
    have hmono_cnt : Complex.zetaZeroCount a ≤ Complex.zetaZeroCount t :=
      Complex.zetaZeroCount_mono ht.1
    have hsub_R : ((G.filter (fun i ↦ (Complex.zetaZeroVal i).im < t)).card : ℝ) ≤
        (Complex.zetaZeroCount t : ℝ) - (Complex.zetaZeroCount a : ℝ) := by
      have h1 : ((G.filter (fun i ↦ (Complex.zetaZeroVal i).im < t)).card : ℝ) ≤
          ((Complex.zetaZeroCount t - Complex.zetaZeroCount a : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      rwa [Nat.cast_sub hmono_cnt] at h1
    have hzt :=
      (abs_le.mp (Complex.abs_zetaZeroCount_sub_main_le (by linarith [ht.1] : (10 : ℝ) ≤ t))).2
    have hza := (abs_le.mp (Complex.abs_zetaZeroCount_sub_main_le (by linarith : (10 : ℝ) ≤ a))).1
    have hMt_sub : Complex.riemannVonMangoldtMain t - Complex.riemannVonMangoldtMain a ≤
        (t / (2 * Real.pi)) * Real.log (t / K) := by
      rw [Complex.riemannVonMangoldtMain_eq t, Complex.riemannVonMangoldtMain_eq a]
      have ha_nn : 0 ≤ (a / (2 * Real.pi)) * Real.log (a / K) := by
        dsimp only [K]; positivity
      dsimp only [K]
      linarith
    have hlog_ta : Real.log (t / a) ≤ t / a := by
      have h := Real.log_le_sub_one_of_pos (div_pos ht_pos ha_pos)
      linarith
    have hdiv_K : t / K = (a / K) * (t / a) := by
      field_simp [ha_pos.ne', hK_pos.ne']
    have hlog_tK : Real.log (t / K) ≤ Real.log (a / K) + t / a := by
      rw [hdiv_K, Real.log_mul (div_pos ha_pos hK_pos).ne' (div_pos ht_pos ha_pos).ne']
      linarith
    have hdiv_a : t = a * (t / a) := by field_simp [ha_pos.ne']
    have hlog_t : Real.log t ≤ Real.log a + t / a := by
      conv_lhs => rw [hdiv_a]
      rw [Real.log_mul ha_pos.ne' (div_pos ht_pos ha_pos).ne']
      linarith
    have hcnt_bnd : ((G.filter (fun i ↦ (Complex.zetaZeroVal i).im < t)).card : ℝ) ≤
        c1 * t + c2 * t ^ 2 + c3 := by
      have hM_bnd : (t / (2 * Real.pi)) * Real.log (t / K) ≤
          (t / (2 * Real.pi)) * (Real.log (a / K) + t / a) :=
        mul_le_mul_of_nonneg_left hlog_tK (by positivity)
      have hlin : (t / (2 * Real.pi)) * (Real.log (a / K) + t / a) +
          5 * (Real.log a + t / a) + 5 * Real.log a + 44 = c1 * t + c2 * t ^ 2 + c3 := by
        dsimp only [c1, c2, c3]
        field_simp [ha_pos.ne', Real.pi_pos.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcnt_bnd (by positivity : (0 : ℝ) ≤ 4 / t ^ 5)
    refine hmul.trans_eq ?_
    have ht0 : t ≠ 0 := ht_pos.ne'
    field_simp [ht0]
  have hi_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ((G.filter fun i ↦ (Complex.zetaZeroVal i).im < t).card : ℝ) * (4 / t ^ 5))
      MeasureTheory.volume a b1 := by
    have hsum_fn : (fun t : ℝ ↦ ((G.filter fun i ↦ (Complex.zetaZeroVal i).im < t).card : ℝ) *
        (4 / t ^ 5)) =
        ∑ i ∈ G, fun t : ℝ ↦
          (if (Complex.zetaZeroVal i).im < t then (4 / t ^ 5 : ℝ) else 0) := by
      ext t; rw [Finset.sum_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_fn]
    refine IntervalIntegrable.sum G fun i hi ↦ ?_
    set γ : ℝ := (Complex.zetaZeroVal i).im
    have hγ_lo : a < γ := (hG1 i hi).1
    have hγ_hi : γ ≤ b1 := (hG1 i hi).2
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ if γ < t then (4 / t ^ 5 : ℝ) else 0)
        MeasureTheory.volume a γ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc a γ), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hγ_lo.le]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [not_lt.mpr ht.2]
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ if γ < t then (4 / t ^ 5 : ℝ) else 0)
        MeasureTheory.volume γ b1 := by
      have hc : ContinuousOn (fun t : ℝ ↦ (4 / t ^ 5 : ℝ)) (Set.Icc γ b1) :=
        continuousOn_const.div (continuousOn_pow 5) fun t ht ↦
          pow_ne_zero 5 (by linarith [ht.1])
      refine (hc.intervalIntegrable_of_Icc hγ_hi).congr_ae ?_
      change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc γ b1), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hγ_hi]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [ht.1]
    exact hi1.trans hi2
  have hi4 : IntervalIntegrable (fun t : ℝ ↦ c1 * (4 / t ^ 4)) MeasureTheory.volume a b1 :=
    (ContinuousOn.mul continuousOn_const
      (continuousOn_const.div (continuousOn_pow 4) fun t ht ↦
        pow_ne_zero 4 (by linarith [ht.1]))).intervalIntegrable_of_Icc hab1
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ c2 * (4 / t ^ 3)) MeasureTheory.volume a b1 :=
    (ContinuousOn.mul continuousOn_const
      (continuousOn_const.div (continuousOn_pow 3) fun t ht ↦
        pow_ne_zero 3 (by linarith [ht.1]))).intervalIntegrable_of_Icc hab1
  have hi5 : IntervalIntegrable (fun t : ℝ ↦ c3 * (4 / t ^ 5)) MeasureTheory.volume a b1 :=
    (ContinuousOn.mul continuousOn_const
      (continuousOn_const.div (continuousOn_pow 5) fun t ht ↦
        pow_ne_zero 5 (by linarith [ht.1]))).intervalIntegrable_of_Icc hab1
  have hint_le :
      (∫ t in a..b1, ((G.filter fun i ↦ (Complex.zetaZeroVal i).im < t).card : ℝ) * (4 / t ^ 5)) ≤
        c1 * (4 / (3 * a ^ 3)) + c2 * (2 / a ^ 2) + c3 * (1 / a ^ 4) := by
    have hmono := intervalIntegral.integral_mono_on hab1 hi_lhs ((hi4.add hi3).add hi5) hpt
    rw [intervalIntegral.integral_add (hi4.add hi3) hi5,
      intervalIntegral.integral_add hi4 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hpow4 : ∫ t in a..b1, (4 / t ^ 4 : ℝ) ≤ 4 / (3 * a ^ 3) := by
      have heq : (fun t : ℝ ↦ (4 / t ^ 4 : ℝ)) = fun t ↦ 4 * (1 / t ^ (3 + 1)) := by
        ext t; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have h := integral_one_div_pow_le ha_pos hab1 (n := 3) (by omega)
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
      have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 * (1 / (3 * a ^ 3)) = 4 / (3 * a ^ 3) by ring]
    have hpow3 : ∫ t in a..b1, (4 / t ^ 3 : ℝ) ≤ 2 / a ^ 2 := by
      have heq : (fun t : ℝ ↦ (4 / t ^ 3 : ℝ)) = fun t ↦ 4 * (1 / t ^ (2 + 1)) := by
        ext t; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have h := integral_one_div_pow_le ha_pos hab1 (n := 2) (by omega)
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
      have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 * (1 / (2 * a ^ 2)) = 2 / a ^ 2 by ring]
    have hpow5 : ∫ t in a..b1, (4 / t ^ 5 : ℝ) ≤ 1 / a ^ 4 := by
      have heq : (fun t : ℝ ↦ (4 / t ^ 5 : ℝ)) = fun t ↦ 4 * (1 / t ^ (4 + 1)) := by
        ext t; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have h := integral_one_div_pow_le ha_pos hab1 (n := 4) (by omega)
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
      have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 * (1 / (4 * a ^ 4)) = 1 / a ^ 4 by ring]
    have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
    have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
    have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity
    have t4 := mul_le_mul_of_nonneg_left hpow4 hc1_nn
    have t3 := mul_le_mul_of_nonneg_left hpow3 hc2_nn
    have t5 := mul_le_mul_of_nonneg_left hpow5 hc3_nn
    linarith
  have hcard_b4 : (G.card : ℝ) / b1 ^ 4 ≤
      (Real.log (a / K) + 1) / (2 * Real.pi * a ^ 3) + (5 * Real.log a + 28) / a ^ 4 := by
    have hG_sub : G ⊆ (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 b1).toFinset := by
      intro i hi
      rw [Set.Finite.mem_toFinset]
      exact ⟨ha_pos.trans (hG i hi).1, by linarith [(hG i hi).2]⟩
    have hG_cnt : (G.card : ℝ) ≤ (Complex.zetaZeroCount b1 : ℝ) := by
      rw [Complex.zetaZeroCount_eq_card b1]
      exact_mod_cast Finset.card_le_card hG_sub
    have hzb := (abs_le.mp (Complex.abs_zetaZeroCount_sub_main_le (by linarith : (10 : ℝ) ≤ b1))).2
    rw [Complex.riemannVonMangoldtMain_eq b1] at hzb
    have hdiv_K : b1 / K = (a / K) * (b1 / a) := by field_simp [ha_pos.ne', hK_pos.ne']
    have hlog_bK : Real.log (b1 / K) ≤ Real.log (a / K) + b1 / a := by
      rw [hdiv_K, Real.log_mul (div_pos ha_pos hK_pos).ne' (div_pos hb1_pos ha_pos).ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hb1_pos ha_pos)]
    have hdiv_a : b1 = a * (b1 / a) := by field_simp [ha_pos.ne']
    have hlog_b1 : Real.log b1 ≤ Real.log a + b1 / a := by
      conv_lhs => rw [hdiv_a]
      rw [Real.log_mul ha_pos.ne' (div_pos hb1_pos ha_pos).ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hb1_pos ha_pos)]
    have hG_bnd : (G.card : ℝ) ≤
        (b1 / (2 * Real.pi)) * (Real.log (a / K) + b1 / a) +
          5 * (Real.log a + b1 / a) + 23 := by
      have hmul : (b1 / (2 * Real.pi)) * Real.log (b1 / K) ≤
          (b1 / (2 * Real.pi)) * (Real.log (a / K) + b1 / a) :=
        mul_le_mul_of_nonneg_left hlog_bK (by positivity)
      dsimp only [K] at hmul ⊢
      linarith
    have hdiv_b4 := div_le_div_of_nonneg_right hG_bnd (by positivity : (0 : ℝ) ≤ b1 ^ 4)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have ha3_le : a ^ 3 ≤ b1 ^ 3 := pow_le_pow_left₀ ha_pos.le hab1 3
    have ha2_le : a ^ 2 ≤ b1 ^ 2 := pow_le_pow_left₀ ha_pos.le hab1 2
    have ha4_le : a ^ 4 ≤ b1 ^ 4 := pow_le_pow_left₀ ha_pos.le hab1 4
    have ht1 : Real.log (a / K) / (2 * Real.pi * b1 ^ 3) ≤
        Real.log (a / K) / (2 * Real.pi * a ^ 3) :=
      div_le_div_of_nonneg_left hlog_aK_nn (by positivity) (by nlinarith)
    have ht2 : 1 / (2 * Real.pi * a * b1 ^ 2) ≤ 1 / (2 * Real.pi * a ^ 3) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      rw [show 2 * Real.pi * a ^ 3 = (2 * Real.pi * a) * a ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left ha2_le (by positivity)
    have ht3 : (5 * Real.log a + 23) / b1 ^ 4 ≤ (5 * Real.log a + 23) / a ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ha4_le
    have ht4 : 5 / (a * b1 ^ 3) ≤ 5 / a ^ 4 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      rw [show a ^ 4 = a * a ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left ha3_le ha_pos.le
    have hsplit : ((b1 / (2 * Real.pi)) * (Real.log (a / K) + b1 / a) +
          5 * (Real.log a + b1 / a) + 23) / b1 ^ 4 =
        Real.log (a / K) / (2 * Real.pi * b1 ^ 3) + 1 / (2 * Real.pi * a * b1 ^ 2) +
          (5 * Real.log a + 23) / b1 ^ 4 + 5 / (a * b1 ^ 3) := by
      field_simp [hb1_pos.ne', ha_pos.ne', hpi_pos.ne']
      ring
    have hcombine : Real.log (a / K) / (2 * Real.pi * a ^ 3) + 1 / (2 * Real.pi * a ^ 3) +
          (5 * Real.log a + 23) / a ^ 4 + 5 / a ^ 4 =
        (Real.log (a / K) + 1) / (2 * Real.pi * a ^ 3) + (5 * Real.log a + 28) / a ^ 4 := by
      ring
    linarith
  have hcombine_all :
      (c1 * (4 / (3 * a ^ 3)) + c2 * (2 / a ^ 2) + c3 * (1 / a ^ 4)) +
        ((Real.log (a / K) + 1) / (2 * Real.pi * a ^ 3) + (5 * Real.log a + 28) / a ^ 4) ≤
      (7 * Real.log (a / K) + 9) / (6 * Real.pi * a ^ 3) + (15 * Real.log a + 79) / a ^ 4 := by
    have hrew :
        (c1 * (4 / (3 * a ^ 3)) + c2 * (2 / a ^ 2) + c3 * (1 / a ^ 4)) +
          ((Real.log (a / K) + 1) / (2 * Real.pi * a ^ 3) + (5 * Real.log a + 28) / a ^ 4) =
        (7 * Real.log (a / K) + 9) / (6 * Real.pi * a ^ 3) +
          (15 * Real.log a + (236 / 3 : ℝ)) / a ^ 4 := by
      dsimp only [c1, c2, c3]
      field_simp [ha_pos.ne', Real.pi_pos.ne']
      ring
    rw [hrew]
    have hrem : (15 * Real.log a + (236 / 3 : ℝ)) / a ^ 4 ≤ (15 * Real.log a + 79) / a ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  linarith

private lemma zetaZeroSum_hann_le {L y C2 C3 tail2 tail3 : ℝ}
    (hL : 0 < L) (hy : 1 ≤ y) (hω2 : 2 * Real.pi / L < 670)
    (hω3 : 2 * Real.pi / L < 9019)
    (hC2 : (8 * Real.pi ^ 2 / L ^ 3) / (1 - (2 * Real.pi / (L * 670)) ^ 2) = C2)
    (hC3 : (8 * Real.pi ^ 2 / L ^ 3) / (1 - (2 * Real.pi / (L * 9019)) ^ 2) = C3)
    (ht2 : (7 * Real.log (670 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 670 ^ 3) +
      (15 * Real.log 670 + 79) / 670 ^ 4 = tail2)
    (ht3 : (7 * Real.log (9019 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 9019 ^ 3) +
      (15 * Real.log 9019 + 79) / 9019 ^ 4 = tail3)
    (hC2_nn : 0 ≤ C2) (hC3_nn : 0 ≤ C3) (T : ℝ) :
    ExplicitPrimeAbundancy.zetaZeroSum L y T ≤
      y ^ (1 / 2 : ℝ) * (7 / 4 : ℝ) + y ^ (1 / 2 : ℝ) * (C2 * tail2) + y * (C3 * tail3) := by
  let ξ := TauCeti.LFunctions.zetaEntireCompletion
  let T' : ℝ := max 9019 T
  have hy_pos : 0 < y := by linarith
  have hT'_ge : 9019 ≤ T' := le_max_left 9019 T
  let S₀ : Finset ℂ :=
    (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T').toFinset
  let f : ℂ → ℝ := fun ρ ↦ y ^ ρ.re * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
  have hsupp_T : (Function.support fun ρ : ℂ ↦
      if 0 < ρ.im ∧ ρ.im ≤ T then (analyticOrderNatAt ξ ρ : ℝ) * f ρ else 0) ⊆
      (S₀ : Set ℂ) := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · have hξ : ξ ρ = 0 := by
        by_contra hne
        have han : AnalyticAt ℂ ξ ρ :=
          TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
        have h0 : analyticOrderNatAt ξ ρ = 0 := by
          rw [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hne, ENat.toNat_zero]
        simp [h0] at hρ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨hξ, by rw [abs_of_pos hcond.1]; exact hcond.2.trans (le_max_right 9019 T)⟩
    · exact (hρ rfl).elim
  have hsum_split : ExplicitPrimeAbundancy.zetaZeroSum L y T ≤
      (∑ ρ ∈ S₀.filter (fun ρ ↦ 0 < ρ.im ∧ ρ.im ≤ 670), (analyticOrderNatAt ξ ρ : ℝ) * f ρ) +
      (∑ ρ ∈ S₀.filter (fun ρ ↦ 670 < ρ.im ∧ ρ.im ≤ 9019), (analyticOrderNatAt ξ ρ : ℝ) * f ρ) +
      (∑ ρ ∈ S₀.filter (fun ρ ↦ 9019 < ρ.im ∧ ρ.im ≤ T'), (analyticOrderNatAt ξ ρ : ℝ) * f ρ) := by
    have hrew : ExplicitPrimeAbundancy.zetaZeroSum L y T =
        ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then (analyticOrderNatAt ξ ρ : ℝ) * f ρ else 0 := by
      rw [ExplicitPrimeAbundancy.zetaZeroSum_eq]
      congr 1; ext ρ
      by_cases h : 0 < ρ.im ∧ ρ.im ≤ T
      · simp only [h, and_self, ↓reduceIte]; dsimp only [ξ, f]; ring
      · simp only [h, ↓reduceIte]
    rw [hrew, finsum_eq_sum_of_support_subset _ hsupp_T]
    have hle_S₀ :
        (∑ ρ ∈ S₀, if 0 < ρ.im ∧ ρ.im ≤ T then (analyticOrderNatAt ξ ρ : ℝ) * f ρ else 0) ≤
          ∑ ρ ∈ S₀,
            ((if 0 < ρ.im ∧ ρ.im ≤ 670 then (analyticOrderNatAt ξ ρ : ℝ) * f ρ else 0) +
            (if 670 < ρ.im ∧ ρ.im ≤ 9019 then (analyticOrderNatAt ξ ρ : ℝ) * f ρ else 0) +
            (if 9019 < ρ.im ∧ ρ.im ≤ T' then (analyticOrderNatAt ξ ρ : ℝ) * f ρ else 0)) := by
      refine Finset.sum_le_sum fun ρ _ ↦ ?_
      by_cases hT : 0 < ρ.im ∧ ρ.im ≤ T
      · by_cases h670 : ρ.im ≤ 670
        · simp [hT, h670, not_lt.mpr h670, show ¬(9019 < ρ.im) by linarith]
        · by_cases h9019 : ρ.im ≤ 9019
          · simp [hT, h670, lt_of_not_ge h670, h9019, show ¬(9019 < ρ.im) by linarith]
          · have hT' : ρ.im ≤ T' := hT.2.trans (le_max_right 9019 T)
            simp [hT, h670, h9019, lt_of_not_ge h9019, hT']
      · simp only [hT, ↓reduceIte]
        dsimp only [f]; positivity
    refine hle_S₀.trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_filter]
  have hb1 : (∑ ρ ∈ S₀.filter (fun ρ ↦ 0 < ρ.im ∧ ρ.im ≤ 670),
      (analyticOrderNatAt ξ ρ : ℝ) * f ρ) ≤ y ^ (1 / 2 : ℝ) * (7 / 4 : ℝ) := by
    rw [fiberwise_zetaZero_sum (by linarith) (fun t ↦ 0 < t ∧ t ≤ 670)
      (fun _ ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩) f]
    let F671 : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset
    let G1 : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (T' + 1)).toFinset.filter
        fun i ↦ 0 < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im ≤ 670
    change ∑ i ∈ G1, f (Complex.zetaZeroVal i) ≤ y ^ (1 / 2 : ℝ) * (7 / 4 : ℝ)
    have hpt : ∀ i ∈ G1, f (Complex.zetaZeroVal i) ≤
        (y ^ (1 / 2 : ℝ) / 2) * (2 / (Complex.zetaZeroVal i).im) := by
      intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hξ : ξ (Complex.zetaZeroVal i) = 0 := Complex.zetaEntireCompletion_zetaZeroVal i
      obtain ⟨hre0, _, hζ0⟩ :=
        ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ
      have him_abs : |(Complex.zetaZeroVal i).im| ≤ 9019 := by
        rw [abs_of_pos hbd.1]; linarith [hbd.2]
      have hre_half : (Complex.zetaZeroVal i).re = 1 / 2 :=
        (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ0 hre0 him_abs).1
      have hlap := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_one_div_im hL hre0.le hbd.1
      dsimp only [f]
      rw [hre_half]
      calc y ^ (1 / 2 : ℝ) *
            ‖ExplicitPrimeAbundancy.hannLaplace L (Complex.zetaZeroVal i) /
              Complex.zetaZeroVal i‖
        _ ≤ y ^ (1 / 2 : ℝ) * (1 / (Complex.zetaZeroVal i).im) :=
            mul_le_mul_of_nonneg_left hlap (by positivity)
        _ = (y ^ (1 / 2 : ℝ) / 2) * (2 / (Complex.zetaZeroVal i).im) := by ring
    have hG1_sub : G1 ⊆ F671 := by
      intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      rw [Set.Finite.mem_toFinset]
      exact ⟨hbd.1, by linarith [hbd.2]⟩
    have hsum_F671 : ∑ i ∈ G1, (2 : ℝ) / (Complex.zetaZeroVal i).im ≤
        ∑ i ∈ F671, (2 : ℝ) / (Complex.zetaZeroVal i).im :=
      Finset.sum_le_sum_of_subset_of_nonneg hG1_sub fun i hi _ ↦ by
        rw [Set.Finite.mem_toFinset] at hi
        exact div_nonneg (by norm_num) hi.1.le
    calc ∑ i ∈ G1, f (Complex.zetaZeroVal i)
      _ ≤ ∑ i ∈ G1, (y ^ (1 / 2 : ℝ) / 2) * (2 / (Complex.zetaZeroVal i).im) :=
          Finset.sum_le_sum hpt
      _ = (y ^ (1 / 2 : ℝ) / 2) * ∑ i ∈ G1, (2 : ℝ) / (Complex.zetaZeroVal i).im := by
          rw [← Finset.mul_sum]
      _ ≤ (y ^ (1 / 2 : ℝ) / 2) * (7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (hsum_F671.trans Complex.sum_two_div_im_zetaZeroVal_le_seven_halves)
            (by positivity)
      _ = y ^ (1 / 2 : ℝ) * (7 / 4 : ℝ) := by ring
  have hb2 : (∑ ρ ∈ S₀.filter (fun ρ ↦ 670 < ρ.im ∧ ρ.im ≤ 9019),
      (analyticOrderNatAt ξ ρ : ℝ) * f ρ) ≤ y ^ (1 / 2 : ℝ) * (C2 * tail2) := by
    rw [fiberwise_zetaZero_sum (by linarith) (fun t ↦ 670 < t ∧ t ≤ 9019)
      (fun _ ht ↦ ⟨by linarith [ht.1], ht.2.trans hT'_ge⟩) f]
    let G2 : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (T' + 1)).toFinset.filter
        fun i ↦ 670 < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im ≤ 9019
    change ∑ i ∈ G2, f (Complex.zetaZeroVal i) ≤ y ^ (1 / 2 : ℝ) * (C2 * tail2)
    have hpt : ∀ i ∈ G2, f (Complex.zetaZeroVal i) ≤
        (y ^ (1 / 2 : ℝ) * C2) * (1 / (Complex.zetaZeroVal i).im ^ 4) := by
      intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hξ : ξ (Complex.zetaZeroVal i) = 0 := Complex.zetaEntireCompletion_zetaZeroVal i
      obtain ⟨hre0, _, hζ0⟩ :=
        ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ
      have him_abs : |(Complex.zetaZeroVal i).im| ≤ 9019 := by
        rw [abs_of_pos (by linarith [hbd.1])]; exact hbd.2
      have hre_half : (Complex.zetaZeroVal i).re = 1 / 2 :=
        (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ0 hre0 him_abs).1
      have hlap := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL hω2 hre0.le hbd.1
      rw [hC2] at hlap
      dsimp only [f]
      rw [hre_half]
      calc y ^ (1 / 2 : ℝ) *
            ‖ExplicitPrimeAbundancy.hannLaplace L (Complex.zetaZeroVal i) /
              Complex.zetaZeroVal i‖
        _ ≤ y ^ (1 / 2 : ℝ) * (C2 / (Complex.zetaZeroVal i).im ^ 4) :=
            mul_le_mul_of_nonneg_left hlap (by positivity)
        _ = (y ^ (1 / 2 : ℝ) * C2) * (1 / (Complex.zetaZeroVal i).im ^ 4) := by ring
    have htail := zetaZeroIdx_pow_four_tail_le (a := 670) (b := 9019)
      (by norm_num) (by norm_num) G2 (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    rw [ht2] at htail
    calc ∑ i ∈ G2, f (Complex.zetaZeroVal i)
      _ ≤ ∑ i ∈ G2, (y ^ (1 / 2 : ℝ) * C2) * (1 / (Complex.zetaZeroVal i).im ^ 4) :=
          Finset.sum_le_sum hpt
      _ = (y ^ (1 / 2 : ℝ) * C2) * ∑ i ∈ G2, (1 / (Complex.zetaZeroVal i).im ^ 4) := by
          rw [← Finset.mul_sum]
      _ ≤ (y ^ (1 / 2 : ℝ) * C2) * tail2 := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = y ^ (1 / 2 : ℝ) * (C2 * tail2) := by ring
  have hb3 : (∑ ρ ∈ S₀.filter (fun ρ ↦ 9019 < ρ.im ∧ ρ.im ≤ T'),
      (analyticOrderNatAt ξ ρ : ℝ) * f ρ) ≤ y * (C3 * tail3) := by
    rw [fiberwise_zetaZero_sum (by linarith) (fun t ↦ 9019 < t ∧ t ≤ T')
      (fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩) f]
    let G3 : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (T' + 1)).toFinset.filter
        fun i ↦ 9019 < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im ≤ T'
    change ∑ i ∈ G3, f (Complex.zetaZeroVal i) ≤ y * (C3 * tail3)
    have hpt : ∀ i ∈ G3, f (Complex.zetaZeroVal i) ≤
        (y * C3) * (1 / (Complex.zetaZeroVal i).im ^ 4) := by
      intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hξ : ξ (Complex.zetaZeroVal i) = 0 := Complex.zetaEntireCompletion_zetaZeroVal i
      obtain ⟨hre0, hre1, _⟩ :=
        ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ
      have hy_le : y ^ (Complex.zetaZeroVal i).re ≤ y := by
        simpa using Real.rpow_le_rpow_of_exponent_le hy hre1.le
      have hlap := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL hω3 hre0.le hbd.1
      rw [hC3] at hlap
      dsimp only [f]
      calc y ^ (Complex.zetaZeroVal i).re *
            ‖ExplicitPrimeAbundancy.hannLaplace L (Complex.zetaZeroVal i) /
              Complex.zetaZeroVal i‖
        _ ≤ y * (C3 / (Complex.zetaZeroVal i).im ^ 4) :=
            mul_le_mul hy_le hlap (norm_nonneg _) (by positivity)
        _ = (y * C3) * (1 / (Complex.zetaZeroVal i).im ^ 4) := by ring
    have htail := zetaZeroIdx_pow_four_tail_le (a := 9019) (b := T')
      (by norm_num) hT'_ge G3 (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    rw [ht3] at htail
    calc ∑ i ∈ G3, f (Complex.zetaZeroVal i)
      _ ≤ ∑ i ∈ G3, (y * C3) * (1 / (Complex.zetaZeroVal i).im ^ 4) := Finset.sum_le_sum hpt
      _ = (y * C3) * ∑ i ∈ G3, (1 / (Complex.zetaZeroVal i).im ^ 4) := by
          rw [← Finset.mul_sum]
      _ ≤ (y * C3) * tail3 := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = y * (C3 * tail3) := by ring
  linarith

private lemma hannLaplace_one_re_le {L : ℝ} (hL : 0 < L) :
    (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ 1 - L / 2 + L ^ 2 := by
  rw [ExplicitPrimeAbundancy.hannLaplace_one_eq_real, Complex.ofReal_re]
  have h1 : ∫ u in (0 : ℝ)..L, (1 - u + L ^ 2) * ExplicitPrimeAbundancy.hannWeight L u =
      1 - L / 2 + L ^ 2 := by
    have hsplit : (fun u : ℝ ↦ (1 - u + L ^ 2) * ExplicitPrimeAbundancy.hannWeight L u) =
        fun u ↦ (1 + L ^ 2) * ExplicitPrimeAbundancy.hannWeight L u -
          u * ExplicitPrimeAbundancy.hannWeight L u := by
      ext u; ring
    have hw_cont := ExplicitPrimeAbundancy.continuous_hannWeight L
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ (1 + L ^ 2) * ExplicitPrimeAbundancy.hannWeight L u)
        MeasureTheory.volume 0 L :=
      (continuous_const.mul hw_cont).intervalIntegrable 0 L
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ u * ExplicitPrimeAbundancy.hannWeight L u)
        MeasureTheory.volume 0 L :=
      (continuous_id.mul hw_cont).intervalIntegrable 0 L
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      ExplicitPrimeAbundancy.integral_hannWeight hL,
      ExplicitPrimeAbundancy.integral_mul_hannWeight hL]
    ring
  rw [← h1]
  refine intervalIntegral.integral_mono_on hL.le
    (((Real.continuous_exp.comp continuous_neg).mul
      (ExplicitPrimeAbundancy.continuous_hannWeight L)).intervalIntegrable 0 L)
    (((continuous_const.sub continuous_id |>.add continuous_const).mul
      (ExplicitPrimeAbundancy.continuous_hannWeight L)).intervalIntegrable 0 L)
    fun u hu ↦ ?_
  have hexp_ge : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hu_pos : 0 < 1 + u := by linarith [hu.1]
  have hexp_le : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    rw [Real.exp_neg]
    calc (Real.exp u)⁻¹
      _ ≤ (1 + u)⁻¹ := inv_anti₀ hu_pos (by linarith)
      _ ≤ 1 - u + u ^ 2 := by
          rw [inv_le_iff_one_le_mul₀ hu_pos]
          have hcub : 0 ≤ u ^ 3 := pow_nonneg hu.1 3
          nlinarith
  have hu_sq : u ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
  exact mul_le_mul_of_nonneg_right (by linarith) (ExplicitPrimeAbundancy.hannWeight_nonneg hL u)

private lemma hann_C2_le :
    (8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3) /
        (1 - (2 * Real.pi / ((3 / 250 : ℝ) * 670)) ^ 2) ≤
      117380000 := by
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsq : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
  have hnum : 8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3 ≤ 45692650 := by
    calc 8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3
      _ ≤ 8 * (3141593 / 1000000 : ℝ) ^ 2 / (3 / 250 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
      _ ≤ 45692650 := by norm_num
  have hden : (389272 / 1000000 : ℝ) ≤ 1 - (2 * Real.pi / ((3 / 250 : ℝ) * 670)) ^ 2 := by
    have hratio : 2 * Real.pi / ((3 / 250 : ℝ) * 670) ≤ 6283186 / 8040000 := by
      calc 2 * Real.pi / ((3 / 250 : ℝ) * 670)
        _ ≤ 2 * (3141593 / 1000000 : ℝ) / ((3 / 250 : ℝ) * 670) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_hi.le (by norm_num))
              (by positivity)
        _ = 6283186 / 8040000 := by norm_num
    have hsq2 : (2 * Real.pi / ((3 / 250 : ℝ) * 670)) ^ 2 ≤ (6283186 / 8040000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    have hsq2_num : (6283186 / 8040000 : ℝ) ^ 2 ≤ 1 - (389272 / 1000000 : ℝ) := by norm_num
    linarith
  calc (8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3) /
        (1 - (2 * Real.pi / ((3 / 250 : ℝ) * 670)) ^ 2)
    _ ≤ 45692650 / (389272 / 1000000 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ ≤ 117380000 := by norm_num

private lemma hann_C3_le :
    (8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3) /
        (1 - (2 * Real.pi / ((3 / 250 : ℝ) * 9019)) ^ 2) ≤
      45848000 := by
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsq : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
  have hnum : 8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3 ≤ 45692650 := by
    calc 8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3
      _ ≤ 8 * (3141593 / 1000000 : ℝ) ^ 2 / (3 / 250 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
      _ ≤ 45692650 := by norm_num
  have hden : (99662 / 100000 : ℝ) ≤ 1 - (2 * Real.pi / ((3 / 250 : ℝ) * 9019)) ^ 2 := by
    have hratio : 2 * Real.pi / ((3 / 250 : ℝ) * 9019) ≤ 6283186 / 108228000 := by
      calc 2 * Real.pi / ((3 / 250 : ℝ) * 9019)
        _ ≤ 2 * (3141593 / 1000000 : ℝ) / ((3 / 250 : ℝ) * 9019) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_hi.le (by norm_num))
              (by positivity)
        _ = 6283186 / 108228000 := by norm_num
    have hsq2 : (2 * Real.pi / ((3 / 250 : ℝ) * 9019)) ^ 2 ≤
        (6283186 / 108228000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    have hsq2_num : (6283186 / 108228000 : ℝ) ^ 2 ≤ 1 - (99662 / 100000 : ℝ) := by norm_num
    linarith
  calc (8 * Real.pi ^ 2 / (3 / 250 : ℝ) ^ 3) /
        (1 - (2 * Real.pi / ((3 / 250 : ℝ) * 9019)) ^ 2)
    _ ≤ 45692650 / (99662 / 100000 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ ≤ 45848000 := by norm_num

private lemma hann_tail2_le :
    (7 * Real.log (670 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 670 ^ 3) +
        (15 * Real.log 670 + 79) / 670 ^ 4 ≤
      77 / 10000000000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have he1_lo : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog670 : Real.log 670 ≤ 7 := by
    have h1 : Real.log 670 ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have hlog_sub : Real.log (670 / (2 * Real.pi * Real.exp 1)) ≤ 416 / 100 := by
    have hK_lo : (670 : ℝ) / 64 ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
    have hdiv_le : (670 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ (2 : ℝ) ^ (6 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 : Real.log (670 / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((2 : ℝ) ^ (6 : ℕ)) :=
      Real.log_le_log (by positivity) hdiv_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have h1 : (7 * Real.log (670 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 670 ^ 3) ≤
      (7 * (416 / 100 : ℝ) + 9) / (6 * (3141592 / 1000000) * 670 ^ 3) := by
    refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
    nlinarith
  have h2 : (15 * Real.log 670 + 79) / 670 ^ 4 ≤ (15 * 7 + 79) / 670 ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  norm_num at h1 h2
  linarith

private lemma hann_tail3_le :
    (7 * Real.log (9019 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 9019 ^ 3) +
        (15 * Real.log 9019 + 79) / 9019 ^ 4 ≤
      39 / 10000000000000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hlog_sub : Real.log (9019 / (2 * Real.pi * Real.exp 1)) ≤ 627 / 100 := by
    rw [Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [ExplicitPrimeAbundancy.log_9019_lt, ExplicitPrimeAbundancy.log_two_pi_gt]
  have h1 : (7 * Real.log (9019 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 9019 ^ 3) ≤
      (7 * (627 / 100 : ℝ) + 9) / (6 * (3141592 / 1000000) * 9019 ^ 3) := by
    refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
    nlinarith
  have h2 : (15 * Real.log 9019 + 79) / 9019 ^ 4 ≤
      (15 * (91072 / 10000 : ℝ) + 79) / 9019 ^ 4 :=
    div_le_div_of_nonneg_right (by linarith [ExplicitPrimeAbundancy.log_9019_lt]) (by positivity)
  norm_num at h1 h2
  linarith

private lemma hannLeftLineBound_three_div_250_le {x y : ℝ}
    (hx : (458752 : ℝ) ≤ x) (hx_le_y : x ≤ y) :
    ExplicitPrimeAbundancy.hannLeftLineBound (3 / 250) y ≤ (1 / 100000 : ℝ) * x := by
  rw [ExplicitPrimeAbundancy.hannLeftLineBound_eq]
  have hy_pos : 0 < y := by linarith
  have hy_neg_half : y ^ (-(1 / 2 : ℝ)) ≤ 1 / (67731 / 100) := by
    rw [Real.rpow_neg hy_pos.le, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hle : (67731 / 100 : ℝ) ≤ Real.sqrt y :=
      (Real.le_sqrt (by norm_num) hy_pos.le).mpr (by norm_num; linarith)
    rwa [← Real.sqrt_eq_rpow]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hlog_num1 : Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) ≤ 8 := by
    have hlt : 4 * Real.pi / (3 / 250 : ℝ) + 2 ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num; linarith
    have h1 : Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) :=
      Real.log_le_log (by positivity) hlt
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have hlog_num2 : Real.log (4 * Real.pi / (3 / 250 : ℝ)) ≤ 8 := by
    have hlt : 4 * Real.pi / (3 / 250 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num; linarith
    have h1 : Real.log (4 * Real.pi / (3 / 250 : ℝ)) ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) :=
      Real.log_le_log (by positivity) hlt
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have hlog_num2_nn : 0 ≤ Real.log (4 * Real.pi / (3 / 250 : ℝ)) :=
    Real.log_nonneg ((one_le_div (by norm_num)).mpr (by norm_num; linarith))
  have hpos1 : 0 ≤ Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) + 28 := by
    have hge1 : (1 : ℝ) ≤ 4 * Real.pi / (3 / 250 : ℝ) + 2 := by
      have : 0 ≤ 4 * Real.pi / (3 / 250 : ℝ) := by positivity
      linarith
    have := Real.log_nonneg hge1
    linarith
  have hfac :
      40 + (Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) + 28) *
          Real.log (4 * Real.pi / (3 / 250 : ℝ)) + 1 / (3 / 250 : ℝ) ≤ 412 := by
    have hmul : (Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) + 28) *
        Real.log (4 * Real.pi / (3 / 250 : ℝ)) ≤ (8 + 28) * 8 :=
      mul_le_mul (by linarith) hlog_num2 hlog_num2_nn (by norm_num)
    norm_num at hmul ⊢; linarith
  have hfac_nn :
      0 ≤ 40 + (Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) + 28) *
        Real.log (4 * Real.pi / (3 / 250 : ℝ)) + 1 / (3 / 250 : ℝ) := by
    have hmul_nn : 0 ≤ (Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) + 28) *
        Real.log (4 * Real.pi / (3 / 250 : ℝ)) := mul_nonneg hpos1 hlog_num2_nn
    linarith [show (0 : ℝ) ≤ 1 / (3 / 250 : ℝ) by norm_num]
  have hbnd : y ^ (-(1 / 2 : ℝ)) *
      (40 + (Real.log (4 * Real.pi / (3 / 250 : ℝ) + 2) + 28) *
        Real.log (4 * Real.pi / (3 / 250 : ℝ)) + 1 / (3 / 250 : ℝ)) ≤
      (1 / (67731 / 100 : ℝ)) * 412 :=
    mul_le_mul hy_neg_half hfac hfac_nn (by positivity)
  linarith

private lemma psi_lt_one_point_zero_one_six_two_four_of_ge {x : ℝ}
    (hx : (458752 : ℝ) ≤ x) :
    Chebyshev.psi x < (101624 / 100000 : ℝ) * x := by
  let L : ℝ := 3 / 250
  have hL : 0 < L := by norm_num [L]
  have hL1 : L ≤ 1 := by norm_num [L]
  let y : ℝ := x * Real.exp L
  have hx_pos : 0 < x := by linarith
  have hy_ge_x : x ≤ y := le_mul_of_one_le_right hx_pos.le (Real.one_le_exp hL.le)
  have hy1 : 1 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hpsi_le_int : Chebyshev.psi x ≤
      ∫ u in (0 : ℝ)..L,
        Chebyshev.psi (y * Real.exp (-u)) * ExplicitPrimeAbundancy.hannWeight L u := by
    have hconst : Chebyshev.psi x =
        ∫ u in (0 : ℝ)..L, Chebyshev.psi x * ExplicitPrimeAbundancy.hannWeight L u := by
      rw [intervalIntegral.integral_const_mul, ExplicitPrimeAbundancy.integral_hannWeight hL,
        mul_one]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hL.le
      ((continuous_const.mul
        (ExplicitPrimeAbundancy.continuous_hannWeight L)).intervalIntegrable 0 L)
      ?_ fun u hu ↦ ?_
    · have hanti : AntitoneOn (fun u ↦ Chebyshev.psi (y * Real.exp (-u))) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le hL.le]
        intro a _ b _ hab
        exact Chebyshev.psi_mono
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hab)) hy_pos.le)
      exact hanti.intervalIntegrable.mul_continuousOn
        (ExplicitPrimeAbundancy.continuous_hannWeight L).continuousOn
    · have harg : x ≤ y * Real.exp (-u) := by
        calc x = x * Real.exp 0 := by simp
          _ ≤ x * Real.exp (L - u) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2])) hx_pos.le
          _ = y * Real.exp (-u) := by
              rw [sub_eq_add_neg, Real.exp_add]; ring
      exact mul_le_mul_of_nonneg_right (Chebyshev.psi_mono harg)
        (ExplicitPrimeAbundancy.hannWeight_nonneg hL u)
  have hexpL_le : Real.exp L ≤ 250 / 247 := by
    have h1 : (247 / 250 : ℝ) ≤ Real.exp (-L) := by
      have h := Real.add_one_le_exp (-L)
      norm_num [L] at h ⊢; linarith
    rw [Real.exp_neg] at h1
    have hinv := (le_inv_comm₀ (by norm_num) (Real.exp_pos L)).mp h1
    exact hinv.trans (by norm_num)
  have hexpL2_le : Real.exp (L / 2) ≤ 500 / 497 := by
    have h1 : (497 / 500 : ℝ) ≤ Real.exp (-(L / 2)) := by
      have h := Real.add_one_le_exp (-(L / 2))
      norm_num [L] at h ⊢; linarith
    rw [Real.exp_neg] at h1
    have hinv := (le_inv_comm₀ (by norm_num) (Real.exp_pos (L / 2))).mp h1
    exact hinv.trans (by norm_num)
  have hsqrt_x : (67731 / 100 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hx_pos.le).mpr (by norm_num; linarith)
  have hy_half_div_x : y ^ (1 / 2 : ℝ) / x ≤ (500 / 497 : ℝ) / (67731 / 100) := by
    have hpow : y ^ (1 / 2 : ℝ) = Real.sqrt x * Real.exp (L / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hx_pos.le, ← Real.exp_half]
    rw [hpow, show Real.sqrt x * Real.exp (L / 2) / x = Real.exp (L / 2) / Real.sqrt x by
      field_simp [(by positivity : Real.sqrt x ≠ 0)]
      rw [Real.sq_sqrt hx_pos.le]]
    exact div_le_div₀ (by norm_num) hexpL2_le (by norm_num) hsqrt_x
  have hy_half_le : y ^ (1 / 2 : ℝ) ≤ x * ((500 / 497 : ℝ) / (67731 / 100)) := by
    rwa [div_le_iff₀ hx_pos, mul_comm] at hy_half_div_x
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hω2 : 2 * Real.pi / L < 670 := by norm_num [L]; linarith
  have hω3 : 2 * Real.pi / L < 9019 := by linarith
  let C2 : ℝ := (8 * Real.pi ^ 2 / L ^ 3) / (1 - (2 * Real.pi / (L * 670)) ^ 2)
  let C3 : ℝ := (8 * Real.pi ^ 2 / L ^ 3) / (1 - (2 * Real.pi / (L * 9019)) ^ 2)
  let tail2 : ℝ :=
    (7 * Real.log (670 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 670 ^ 3) +
      (15 * Real.log 670 + 79) / 670 ^ 4
  let tail3 : ℝ :=
    (7 * Real.log (9019 / (2 * Real.pi * Real.exp 1)) + 9) / (6 * Real.pi * 9019 ^ 3) +
      (15 * Real.log 9019 + 79) / 9019 ^ 4
  have hC2_le : C2 ≤ 117380000 := hann_C2_le
  have hC3_le : C3 ≤ 45848000 := hann_C3_le
  have htail2_le : tail2 ≤ 77 / 10000000000 := hann_tail2_le
  have htail3_le : tail3 ≤ 39 / 10000000000000 := hann_tail3_le
  have hC2_nn : 0 ≤ C2 := by
    have hden : 0 < 1 - (2 * Real.pi / (L * 670)) ^ 2 := by
      have : 2 * Real.pi / (L * 670) < 4 / 5 := by norm_num [L]; linarith
      have hsq2 : (2 * Real.pi / (L * 670)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) this.le 2
      linarith
    dsimp only [C2]; exact div_nonneg (by positivity) hden.le
  have hC3_nn : 0 ≤ C3 := by
    have hden : 0 < 1 - (2 * Real.pi / (L * 9019)) ^ 2 := by
      have : 2 * Real.pi / (L * 9019) < 1 / 10 := by norm_num [L]; linarith
      have hsq2 : (2 * Real.pi / (L * 9019)) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) this.le 2
      linarith
    dsimp only [C3]; exact div_nonneg (by positivity) hden.le
  have htail2_nn : 0 ≤ tail2 := by
    have hK_lt : 2 * Real.pi * Real.exp 1 < 670 := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.pi_pos]
    have h1 : 0 ≤ Real.log (670 / (2 * Real.pi * Real.exp 1)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hK_lt.le)
    have h2 : 0 ≤ Real.log 670 := Real.log_nonneg (by norm_num)
    dsimp only [tail2]; positivity
  have htail3_nn : 0 ≤ tail3 := by
    have hK_lt : 2 * Real.pi * Real.exp 1 < 9019 := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.pi_pos]
    have h1 : 0 ≤ Real.log (9019 / (2 * Real.pi * Real.exp 1)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hK_lt.le)
    have h2 : 0 ≤ Real.log 9019 := Real.log_nonneg (by norm_num)
    dsimp only [tail3]; positivity
  let B : ℝ := y ^ (1 / 2 : ℝ) * (7 / 4 : ℝ) + y ^ (1 / 2 : ℝ) * (C2 * tail2) + y * (C3 * tail3)
  have hB : ∀ T : ℝ, 1 ≤ T → ExplicitPrimeAbundancy.zetaZeroSum L y T ≤ B :=
    fun T _ ↦ zetaZeroSum_hann_le hL hy1 hω2 hω3 rfl rfl rfl rfl hC2_nn hC3_nn T
  have hexp_formula := ExplicitPrimeAbundancy.hann_explicit_formula_abs_le hL hL1 hy1 hB
  have hlogDeriv0 : |(logDeriv riemannZeta 0).re| ≤ 136 := by
    have h := ExplicitPrimeAbundancy.abs_logDeriv_riemannZeta_zero_re_le (B₁ := 1 / 2)
      (fun T _ ↦ ExplicitPrimeAbundancy.zetaZeroSum_one_one_le T)
    linarith
  have hmain_term : y * (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤
      (100622 / 100000 : ℝ) * x := by
    have hre_le := hannLaplace_one_re_le hL
    have hre_bnd : (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ (994144 / 1000000 : ℝ) := by
      norm_num [L] at hre_le; linarith
    have hre_nn : 0 ≤ (ExplicitPrimeAbundancy.hannLaplace L 1).re := by
      have := ExplicitPrimeAbundancy.one_sub_hannLaplace_one_re_le hL
      norm_num [L] at this; linarith
    calc y * (ExplicitPrimeAbundancy.hannLaplace L 1).re
      _ ≤ (x * (250 / 247)) * (994144 / 1000000 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexpL_le hx_pos.le) hre_bnd hre_nn (by positivity)
      _ ≤ (100622 / 100000 : ℝ) * x := by linarith
  have hB1_le : 2 * (y ^ (1 / 2 : ℝ) * (7 / 4 : ℝ)) ≤ (521 / 100000 : ℝ) * x := by
    have h := mul_le_mul_of_nonneg_right hy_half_le (by norm_num : (0 : ℝ) ≤ 7 / 2)
    linarith
  have hB2_le : 2 * (y ^ (1 / 2 : ℝ) * (C2 * tail2)) ≤ (269 / 100000 : ℝ) * x := by
    have hCtail : C2 * tail2 ≤ 117380000 * (77 / 10000000000 : ℝ) :=
      mul_le_mul hC2_le htail2_le htail2_nn (by positivity)
    have h1 : y ^ (1 / 2 : ℝ) * (C2 * tail2) ≤
        x * ((500 / 497 : ℝ) / (67731 / 100)) * (117380000 * (77 / 10000000000 : ℝ)) :=
      mul_le_mul hy_half_le hCtail (mul_nonneg hC2_nn htail2_nn) (by positivity)
    linarith
  have hB3_le : 2 * (y * (C3 * tail3)) ≤ (37 / 100000 : ℝ) * x := by
    have hCtail : C3 * tail3 ≤ 45848000 * (39 / 10000000000000 : ℝ) :=
      mul_le_mul hC3_le htail3_le htail3_nn (by positivity)
    have hy_le : y ≤ x * (250 / 247) := mul_le_mul_of_nonneg_left hexpL_le hx_pos.le
    have h1 : y * (C3 * tail3) ≤
        (x * (250 / 247)) * (45848000 * (39 / 10000000000000 : ℝ)) :=
      mul_le_mul hy_le hCtail (mul_nonneg hC3_nn htail3_nn) (by positivity)
    linarith
  have hleft_le : ExplicitPrimeAbundancy.hannLeftLineBound L y ≤
      (1 / 100000 : ℝ) * x :=
    hannLeftLineBound_three_div_250_le hx hy_ge_x
  have hconst_le : (136 : ℝ) ≤ (30 / 100000 : ℝ) * x := by linarith
  have hexp_upper := (abs_le.mp hexp_formula).2
  dsimp only [B] at hexp_upper
  have hlog_upper := (abs_le.mp hlogDeriv0).2
  have hlog_lower := (abs_le.mp hlogDeriv0).1
  linarith

/-- Explicit Rosser--Schoenfeld Chebyshev $\psi(x)$ inequality (`\label{ub:lem:lcm}`, part 2):
for every real number $x > 0$,
$$\psi(x) < \min\{1.03883\,x,\; 1.01624\,x + 1.42620\sqrt{x}\}.$$ -/
theorem psi_lt_min_rosser_schoenfeld {x : ℝ} (hx : 0 < x) :
    Chebyshev.psi x <
      min (1.03883 * x) (1.01624 * x + 1.42620 * Real.sqrt x) := by
  by_cases hx2 : x < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two hx2]
    have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    exact lt_min (by linarith) (by linarith)
  · push Not at hx2
    by_cases hx_top : x < (458752 : ℝ)
    · exact psi_lt_min_rosser_schoenfeld_of_lt_bound hx2 hx_top
    · push Not at hx_top
      have hpsi := psi_lt_one_point_zero_one_six_two_four_of_ge hx_top
      exact lt_min
        (hpsi.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hx.le))
        (hpsi.trans_le (by
          have h1 : (101624 / 100000 : ℝ) * x ≤ 1.01624 * x :=
            mul_le_mul_of_nonneg_right (by norm_num) hx.le
          have h2 : 0 ≤ 1.42620 * Real.sqrt x := mul_nonneg (by norm_num) (Real.sqrt_nonneg x)
          linarith))

/-- Global first Rosser--Schoenfeld bound (`\label{ub:lem:lcm}`): for every real number $x > 0$,
$$\psi(x) < 1.03883\,x.$$ -/
theorem psi_lt_rosser_schoenfeld_first {x : ℝ} (hx : 0 < x) :
    Chebyshev.psi x < 1.03883 * x :=
  (psi_lt_min_rosser_schoenfeld hx).trans_le (min_le_left _ _)

/-! ### 2. Linear-logarithmic Chebyshev bound and rank–exponent bound -/

private lemma log_sixteen_div_five_bounds :
    (116315 / 100000 : ℝ) ≤ Real.log (16 / 5) ∧
      Real.log (16 / 5) ≤ (116316 / 100000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hcert : (5 : ℤ) * (Complex.fpS : ℤ) ≤ 16 * (Complex.expNegSplit 1163150000 - 25) := by
      decide
    have h1 := Complex.le_log_of_expNegSplit (y := (16 / 5 : ℝ)) (by norm_num) (n := 1163150000) (by
      have hR : (5 : ℝ) * (Complex.fpS : ℝ) ≤
          16 * ((Complex.expNegSplit 1163150000 - 25 : ℤ) : ℝ) := by
        exact_mod_cast hcert
      rw [div_mul_div_comm, one_le_div (by norm_num [Complex.fpS_def])]; exact hR)
    have heq : (1163150000 : ℝ) / (Complex.fpS : ℝ) = 116315 / 100000 := by
      norm_num [Complex.fpS_def]
    linarith
  · have hcert : (16 : ℤ) * (Complex.expNegSplit 1163160000 + 25) ≤ 5 * (Complex.fpS : ℤ) := by
      decide
    have h2 := Complex.log_le_of_expNegSplit (y := (16 / 5 : ℝ)) (by norm_num) (n := 1163160000) (by
      have hR : (16 : ℝ) * ((Complex.expNegSplit 1163160000 + 25 : ℤ) : ℝ) ≤
          5 * (Complex.fpS : ℝ) := by
        exact_mod_cast hcert
      rw [div_mul_div_comm, div_le_one (by norm_num [Complex.fpS_def])]; exact hR)
    have heq : (1163160000 : ℝ) / (Complex.fpS : ℝ) = 116316 / 100000 := by
      norm_num [Complex.fpS_def]
    linarith

/-- Linear-logarithmic Chebyshev inequality (`\label{ub:lem:numerical}`): for $c = 16 / 5$,
$u = 1 - 1 / c$, $h = c - 1 - \log c$, and every real number $x \ge 2$,
$$\psi(x) < h x + \log(c x) - u.$$ -/
theorem psi_lt_linear_log_bound {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x <
      ((16 / 5 : ℝ) - 1 - Real.log (16 / 5)) * x +
        Real.log ((16 / 5 : ℝ) * x) - (1 - 1 / (16 / 5 : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  rcases log_sixteen_div_five_bounds with ⟨hlogc_lo, hlogc_hi⟩
  have hlog2_lo : (6931 / 10000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogcx : Real.log ((16 / 5 : ℝ) * x) = Real.log (16 / 5) + Real.log x :=
    Real.log_mul (by norm_num) hx_pos.ne'
  have hlcm := psi_lt_min_rosser_schoenfeld hx_pos
  by_cases hx4000 : x ≤ 4000
  · have hpsi1 : Chebyshev.psi x < 1.03883 * x := hlcm.trans_le (min_le_left _ _)
    have hlogx_ge : Real.log x ≥
        if x ≤ 10 then Real.log 2
        else if x ≤ 100 then 3 * Real.log 2
        else if x ≤ 1024 then 6 * Real.log 2
        else if x ≤ 2048 then 10 * Real.log 2
        else 11 * Real.log 2 := by
      split_ifs with h10 h100 h1024 h2048
      · exact Real.log_le_log (by norm_num) hx
      · have h1 : Real.log ((2 : ℝ) ^ (3 : ℕ)) ≤ Real.log x :=
          Real.log_le_log (by norm_num) (by linarith)
        rw [Real.log_pow] at h1; norm_num at h1; exact h1
      · have h1 : Real.log ((2 : ℝ) ^ (6 : ℕ)) ≤ Real.log x :=
          Real.log_le_log (by norm_num) (by linarith)
        rw [Real.log_pow] at h1; norm_num at h1; exact h1
      · have h1 : Real.log ((2 : ℝ) ^ (10 : ℕ)) ≤ Real.log x :=
          Real.log_le_log (by norm_num) (by linarith)
        rw [Real.log_pow] at h1; norm_num at h1; exact h1
      · have h1 : Real.log ((2 : ℝ) ^ (11 : ℕ)) ≤ Real.log x :=
          Real.log_le_log (by norm_num) (by linarith)
        rw [Real.log_pow] at h1; norm_num at h1; exact h1
    rw [hlogcx]
    split_ifs at hlogx_ge with h10 h100 h1024 h2048
    · nlinarith
    · nlinarith
    · nlinarith
    · have hmul_x : (103684 / 100000 : ℝ) * x ≤
          ((16 / 5 : ℝ) - 1 - Real.log (16 / 5)) * x :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hx_diff : (199 / 100000 : ℝ) * x ≤ (199 / 100000 : ℝ) * 2048 := by linarith
      have hlogx_lo : (6931 / 1000 : ℝ) ≤ Real.log x := by linarith
      norm_num at hpsi1 hmul_x ⊢
      linarith
    · have hmul_x : (103684 / 100000 : ℝ) * x ≤
          ((16 / 5 : ℝ) - 1 - Real.log (16 / 5)) * x :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hx_diff : (199 / 100000 : ℝ) * x ≤ (199 / 100000 : ℝ) * 4000 := by linarith
      have hlogx_lo : (76241 / 10000 : ℝ) ≤ Real.log x := by linarith
      norm_num at hpsi1 hmul_x ⊢
      linarith
  · push Not at hx4000
    have hpsi2 : Chebyshev.psi x < 1.01624 * x + 1.42620 * Real.sqrt x :=
      hlcm.trans_le (min_le_right _ _)
    have hlogx_ge : 11 * Real.log 2 ≤ Real.log x := by
      have h1 : Real.log ((2 : ℝ) ^ (11 : ℕ)) ≤ Real.log x :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_pow] at h1; norm_num at h1; exact h1
    set t : ℝ := Real.sqrt x
    have ht_sq : t ^ 2 = x := Real.sq_sqrt hx_pos.le
    have ht_ge : (632455 / 10000 : ℝ) ≤ t := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]
      linarith
    have hsq_nonneg : 0 ≤ (t - 632455 / 10000 : ℝ) ^ 2 := sq_nonneg _
    have hsq_expand : (t - 632455 / 10000 : ℝ) ^ 2 =
        t ^ 2 - 2 * (632455 / 10000 : ℝ) * t + (632455 / 10000 : ℝ) ^ 2 := by ring
    have hquad : 0 ≤ (2060 / 100000 : ℝ) * x - 1.42620 * t + (809 / 100 : ℝ) := by
      rw [← ht_sq]
      linarith
    have hmul_x : (103684 / 100000 : ℝ) * x ≤
        ((16 / 5 : ℝ) - 1 - Real.log (16 / 5)) * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
    rw [hlogcx]
    norm_num at hpsi2 hmul_x hquad ⊢
    linarith

/-- Unconditional uniform rank–exponent Davenport bound (`\label{thm:rank-exponent}`): for every
nontrivial finite additive abelian group $G$,
$$D(G) \le \frac{16}{5}\,r(G)\exp(G).$$ -/
theorem davenportConstant_le_rank_mul_exponent (G : Type*) [AddCommGroup G] [Finite G]
    [Nontrivial G] :
    (davenportConstant G : ℝ) ≤
      (16 / 5 : ℝ) * (AddGroup.rank G : ℝ) * (AddMonoid.exponent G : ℝ) := by
  refine davenportConstant_le_of_psi_numerical_bound (fun x hx ↦ ?_) G
  have h := psi_lt_linear_log_bound hx
  norm_num at h ⊢
  linarith

/-- Integer-floor form of the unconditional rank–exponent Davenport bound
(`\label{thm:rank-exponent}`, `line 1748`): for every nontrivial finite additive abelian group $G$,
$$D(G) \le \left\lfloor \frac{16}{5}\,r(G)\exp(G) \right\rfloor.$$ -/
theorem davenportConstant_le_floor_rank_mul_exponent (G : Type*) [AddCommGroup G] [Finite G]
    [Nontrivial G] :
    davenportConstant G ≤
      Nat.floor ((16 / 5 : ℝ) * (AddGroup.rank G : ℝ) * (AddMonoid.exponent G : ℝ)) :=
  Nat.le_floor (davenportConstant_le_rank_mul_exponent G)

/-- Combined van Emde Boas--Kruyswijk and rank--exponent Davenport bound (Section 6,
`lines 1304–1306`): for every nontrivial finite additive abelian group $G$,
$$D(G) \le \exp(G) \min\left\{1 + \log\frac{|G|}{\exp(G)},\; \frac{16}{5}\,r(G)\right\}.$$ -/
theorem davenportConstant_le_exponent_mul_min_log_rank (G : Type*) [AddCommGroup G] [Finite G]
    [Nontrivial G] :
    (davenportConstant G : ℝ) ≤
      (AddMonoid.exponent G : ℝ) *
        min (1 + Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)))
          ((16 / 5 : ℝ) * (AddGroup.rank G : ℝ)) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine le_min (AddCommGroup.davenportConstant_le_exponent_mul_one_add_log G) ?_
  have h := davenportConstant_le_rank_mul_exponent G
  linarith

private lemma log_three_twenty_one_div_hundred_bounds :
    (11662 / 10000 : ℝ) ≤ Real.log (321 / 100) ∧
      Real.log (321 / 100) ≤ (11663 / 10000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hcert :
        (100 : ℤ) * (Complex.fpS : ℤ) ≤ 321 * (Complex.expNegSplit 1166200000 - 25) := by
      decide
    have h1 := Complex.le_log_of_expNegSplit (y := (321 / 100 : ℝ)) (by norm_num)
      (n := 1166200000) (by
        have hR : (100 : ℝ) * (Complex.fpS : ℝ) ≤
            321 * ((Complex.expNegSplit 1166200000 - 25 : ℤ) : ℝ) := by
          exact_mod_cast hcert
        rw [div_mul_div_comm, one_le_div (by norm_num [Complex.fpS_def])]; exact hR)
    have heq : (1166200000 : ℝ) / (Complex.fpS : ℝ) = 11662 / 10000 := by
      norm_num [Complex.fpS_def]
    linarith
  · have hcert :
        (321 : ℤ) * (Complex.expNegSplit 1166300000 + 25) ≤ 100 * (Complex.fpS : ℤ) := by
      decide
    have h2 := Complex.log_le_of_expNegSplit (y := (321 / 100 : ℝ)) (by norm_num)
      (n := 1166300000) (by
        have hR : (321 : ℝ) * ((Complex.expNegSplit 1166300000 + 25 : ℤ) : ℝ) ≤
            100 * (Complex.fpS : ℝ) := by
          exact_mod_cast hcert
        rw [div_mul_div_comm, div_le_one (by norm_num [Complex.fpS_def])]; exact hR)
    have heq : (1166300000 : ℝ) / (Complex.fpS : ℝ) = 11663 / 10000 := by
      norm_num [Complex.fpS_def]
    linarith

/-- Direct rank--exponent Davenport bound from Rosser--Schoenfeld (`\label{ub:lem:lcm}`, Section 6,
`lines 1378–1386`): for every nontrivial finite additive abelian group $G$,
$$D(G) \le \frac{321}{100}\,r(G)\exp(G),$$
derived directly from `psi_lt_rosser_schoenfeld_first` via `davenportConstant_le_of_psi_bound`
without using `\label{ub:lem:numerical}`. -/
theorem davenportConstant_le_321_div_100_mul_rank_mul_exponent (G : Type*) [AddCommGroup G]
    [Finite G] [Nontrivial G] :
    (davenportConstant G : ℝ) ≤
      (321 / 100 : ℝ) * (AddGroup.rank G : ℝ) * (AddMonoid.exponent G : ℝ) := by
  refine davenportConstant_le_of_psi_bound (321 / 100) (by norm_num) (fun x hx ↦ ?_) G
  have hx_pos : 0 < x := by linarith
  rcases log_three_twenty_one_div_hundred_bounds with ⟨hlogc_lo, hlogc_hi⟩
  have hpsi : Chebyshev.psi x < 1.03883 * x := psi_lt_rosser_schoenfeld_first hx_pos
  have hlogcx : Real.log ((321 / 100 : ℝ) * x) = Real.log (321 / 100) + Real.log x :=
    Real.log_mul (by norm_num) hx_pos.ne'
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmul_x : (103883 / 100000 : ℝ) * x ≤
      ((321 / 100 : ℝ) - 1 - Real.log (321 / 100)) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
  rw [hlogcx]
  norm_num at hpsi hmul_x ⊢
  linarith

/-- Equivalence remark (`lines 1337–1344`): a linear rank–exponent Davenport excess bound
$\delta(G) \le C\,r(G)\exp(G)$ across all nontrivial finite abelian groups is equivalent to a
uniform linear power-group bound $D((\mathbb{Z}/n\mathbb{Z})^r) \le K\,r n$ across all $r \ge 1$
and $n \ge 2$. -/
theorem davenportExcess_le_iff_davenportConstant_pi_zmod_le :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      (davenportExcess G : ℝ) ≤ C * (AddGroup.rank G : ℝ) * (AddMonoid.exponent G : ℝ)) ↔
    (∃ K : ℝ, 0 ≤ K ∧ ∀ (r n : ℕ), 1 ≤ r → 2 ≤ n →
      (davenportConstant (Fin r → ZMod n) : ℝ) ≤ K * (r : ℝ) * (n : ℝ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C + 1, by linarith, fun r n hr hn ↦ ?_⟩
    have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨hn⟩
    have hnt : Nontrivial (Fin r → ZMod n) := by
      refine ⟨⟨0, fun _ ↦ 1, fun h0 ↦ ?_⟩⟩
      exact zero_ne_one (congrFun h0 ⟨0, by omega⟩)
    have hchain : IsInvariantFactorChain (List.replicate r n) := by
      have h0 : IsInvariantFactorChain ([] : List ℕ) :=
        isInvariantFactorChain_iff.mpr ⟨fun _ hx ↦ by simp at hx, List.isChain_nil⟩
      simpa using isInvariantFactorChain_replicate_append hn h0 (fun _ hx ↦ by simp at hx) r
    have hinv : invariantFactors (Fin r → ZMod n) = List.replicate r n :=
      invariantFactors_of_list_equiv hchain (piReplicateZModEquiv (k := r) (m := n))
    have hdstar : invariantFactorDavenportBound (Fin r → ZMod n) = r * (n - 1) + 1 := by
      rw [invariantFactorDavenportBound_def, hinv,
        List.map_replicate, List.sum_replicate, smul_eq_mul]
      ring
    have hrk : AddGroup.rank (Fin r → ZMod n) = r := by
      rw [rank_eq_length_invariantFactors, hinv, List.length_replicate]
    have hexp : AddMonoid.exponent (Fin r → ZMod n) = n := by
      refine Nat.dvd_antisymm ?_ ?_
      · refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun f ↦ ?_
        ext i
        change n • f i = 0
        rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
      · have h0 : (AddMonoid.exponent (Fin r → ZMod n)) • (fun _ : Fin r ↦ (1 : ZMod n)) = 0 :=
          AddMonoid.exponent_nsmul_eq_zero _
        have h1 : ((AddMonoid.exponent (Fin r → ZMod n) : ℕ) : ZMod n) = 0 := by
          simpa using congrFun h0 ⟨0, by omega⟩
        exact (ZMod.natCast_eq_zero_iff _ n).mp h1
    have hbound := hC (Fin r → ZMod n)
    rw [davenportExcess_def, hrk, hexp] at hbound
    have hle := invariantFactorDavenportBound_le_davenportConstant (Fin r → ZMod n)
    have hD_sub : ((davenportConstant (Fin r → ZMod n) -
        invariantFactorDavenportBound (Fin r → ZMod n) : ℕ) : ℝ) =
        (davenportConstant (Fin r → ZMod n) : ℝ) -
          (invariantFactorDavenportBound (Fin r → ZMod n) : ℝ) :=
      Nat.cast_sub hle
    rw [hD_sub, hdstar] at hbound
    have hrn_le : ((r * (n - 1) + 1 : ℕ) : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
      have hnat : r * (n - 1) + 1 ≤ r * n := by
        have h1 : r * (n - 1) + r = r * n := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_right r (by omega))]
        omega
      exact_mod_cast hnat
    nlinarith [show (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) by positivity]
  · rintro ⟨K, hK0, hK⟩
    refine ⟨K, hK0, fun G _ _ _ ↦ ?_⟩
    let r := AddGroup.rank G
    let n := AddMonoid.exponent G
    have hr : 1 ≤ r := AddGroup.rank_pos G
    have hn : 2 ≤ n := AddMonoid.one_lt_exponent
    have : NeZero n := ⟨by omega⟩
    obtain ⟨S, hScard, hScl⟩ := AddGroup.rank_spec G
    let Φ : (S → ZMod n) →+ G :=
      { toFun := fun c ↦ ∑ s : S, (c s).val • s.1
        map_zero' := by simp
        map_add' := fun c₁ c₂ ↦ by
          simp only [Pi.add_apply]
          have hterm : ∀ s : S, ((c₁ s + c₂ s).val : ℕ) • s.1 =
              (c₁ s).val • s.1 + (c₂ s).val • s.1 := fun s ↦ by
            have hval : (c₁ s + c₂ s).val = ((c₁ s).val + (c₂ s).val) % n :=
              ZMod.val_add (c₁ s) (c₂ s)
            have hq : ((c₁ s).val + (c₂ s).val) =
                n * (((c₁ s).val + (c₂ s).val) / n) + ((c₁ s).val + (c₂ s).val) % n :=
              (Nat.div_add_mod _ _).symm
            have hmod : (((c₁ s).val + (c₂ s).val) % n) • s.1 =
                ((c₁ s).val + (c₂ s).val) • s.1 := by
              calc (((c₁ s).val + (c₂ s).val) % n) • s.1
                _ = 0 + (((c₁ s).val + (c₂ s).val) % n) • s.1 := (zero_add _).symm
                _ = (n * (((c₁ s).val + (c₂ s).val) / n)) • s.1 +
                      (((c₁ s).val + (c₂ s).val) % n) • s.1 := by
                    rw [mul_comm n, mul_nsmul', AddMonoid.exponent_nsmul_eq_zero, nsmul_zero]
                _ = ((c₁ s).val + (c₂ s).val) • s.1 := by rw [← add_nsmul, ← hq]
            rw [hval, hmod, add_nsmul]
          simp_rw [hterm, Finset.sum_add_distrib] }
    have hS_sub : (S : Set G) ⊆ Φ.range := fun v hv ↦ by
      let s₀ : S := ⟨v, hv⟩
      refine ⟨Pi.single (M := fun _ : S ↦ ZMod n) s₀ 1, ?_⟩
      change ∑ s : S,
        (Pi.single (M := fun _ : S ↦ ZMod n) s₀ (1 : ZMod n) s).val • s.1 = v
      rw [Finset.sum_eq_single s₀]
      · have : Fact (1 < n) := ⟨hn⟩
        simp [s₀, ZMod.val_one]
      · intro s _ hs; simp [hs]
      · intro hs; exact absurd (Finset.mem_univ s₀) hs
    have hsurj : Function.Surjective Φ :=
      AddMonoidHom.range_eq_top.mp (top_unique (hScl ▸ (AddSubgroup.closure_le Φ.range).mpr hS_sub))
    have eS : S ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hScard, r])
    let Ψ : (Fin r → ZMod n) →+ G :=
      { toFun := fun f ↦ Φ (fun s ↦ f (eS s))
        map_zero' := by simp [Φ]
        map_add' := fun f g ↦ by
          have : (fun s : S ↦ (f + g) (eS s)) = (fun s ↦ f (eS s)) + (fun s ↦ g (eS s)) := rfl
          rw [this, map_add] }
    have hΨ_surj : Function.Surjective Ψ := by
      intro g
      obtain ⟨c, rfl⟩ := hsurj g
      refine ⟨fun i ↦ c (eS.symm i), ?_⟩
      dsimp only [Ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      ext s
      simp
    have hD_le : davenportConstant G ≤ davenportConstant (Fin r → ZMod n) :=
      davenportConstant_le_of_surjective Ψ hΨ_surj
    have hexcess_le : (davenportExcess G : ℝ) ≤ (davenportConstant G : ℝ) := by
      rw [davenportExcess_def]
      exact_mod_cast Nat.sub_le _ _
    have hD_leR : (davenportConstant G : ℝ) ≤ (davenportConstant (Fin r → ZMod n) : ℝ) := by
      exact_mod_cast hD_le
    exact hexcess_le.trans (hD_leR.trans (hK r n hr hn))

end Papers.arxiv_2609_29878

end
