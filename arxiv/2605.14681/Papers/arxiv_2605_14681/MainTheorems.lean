module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Simone Warzel, "Lower
   bound on the mixing time of $p$-spin glasses", arXiv:2605.14681,
   https://arxiv.org/abs/2605.14681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14681.SecondMoment
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Papers.arxiv_2605_14681.Bottleneck
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Good-Event Convergence and Main Mixing-Time Lower Bound

Ball-volume concentration bounds (`cor:P1`), null-measurability and probability-$1$ convergence of
the good energy-landscape event (`def:G`), and the repaired main mixing-time lower bound
(`thm:main`) with $p$-dependent exponent $c(p)$ for general single-spin-flip chains and
`standardGlauberMatrix` (`arXiv:2605.14681`, Kouraich–Warzel), formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2605_14681.hammingBallCard_mono`,
  `Papers.arxiv_2605_14681.hammingBallCard_le_exp_binEntropy`,
  `Papers.arxiv_2605_14681.exists_hammingBallCard_div_integral_le_exp`,
  `Papers.arxiv_2605_14681.measureReal_hammingBallCard_lt_card_largeFluctuationSet_ge`,
  `Papers.arxiv_2605_14681.tendsto_measureReal_hammingBallCard_lt_card_largeFluctuationSet`:
  Hamming-ball entropy bounds, exponential ratio decay, Paley–Zygmund concentration, and
  asymptotic probability-$1$ survival of $|\mathcal{L}_\varepsilon| > |B_{2r}|$.
- `Papers.arxiv_2605_14681.nullMeasurableSet_card_largeFluctuationSet_gt`,
  `Papers.arxiv_2605_14681.nullMeasurableSet_goodEvent`:
  null-measurability of fluctuation cardinality and good landscape events under
  `IsStandardNormalDisorder`.
- `Papers.arxiv_2605_14681.paramX`, `Papers.arxiv_2605_14681.paramRadius`,
  `Papers.arxiv_2605_14681.goodEventCutoffBeta`, `Papers.arxiv_2605_14681.cutoffConst`:
  Gaussian-decomposition radius parameters, finite-$p$ cutoff temperature, and asymptotic prefactor.
- `Papers.arxiv_2605_14681.tendsto_measureReal_goodEvent_atTop`:
  asymptotically full probability of the good event with integer-aligned radii.
- `Papers.arxiv_2605_14681.exists_mixingTime_ge_exp_of_goodEventCutoffBeta`,
  `Papers.arxiv_2605_14681.exists_mixingTime_ge_exp_of_gt`,
  `Papers.arxiv_2605_14681.exists_mixingTime_standardGlauberMatrix_ge_exp_of_gt`:
  repaired main mixing-time lower bound for general single-spin-flip chains and
  `standardGlauberMatrix`.

## Source correspondence

In `main.tex` (`arXiv:2605.14681`):
- Corollary (`\label{cor:P1}`, `main.tex:373-400`), Eq. ,
  :
  `exists_hammingBallCard_div_integral_le_exp`,
  `measureReal_hammingBallCard_lt_card_largeFluctuationSet_ge`,
  `tendsto_measureReal_hammingBallCard_lt_card_largeFluctuationSet`.
- Section `2.3` (`main.tex:429-461`), Eq. , ,
  : `paramX`, `paramRadius`, `goodEventCutoffBeta`, `cutoffConst`,
  `tendsto_measureReal_goodEvent_atTop`, `binEntropy_paramRadius_le`.
- Theorem `1.1` (`\label{thm:main}`, `main.tex:190-196`, repaired with $p$-dependent exponent):
  `exists_mixingTime_ge_exp_of_gt`, `exists_mixingTime_standardGlauberMatrix_ge_exp_of_gt`.

## Formalization Notes

- **Quantifier order in `main.tex` (`\label{thm:main}`, lines 192–194)**:
  The printed theorem states $\exists c, C \in (0, \infty),\, \exists p_0 \in \mathbb{N}$ before
  $\forall p \ge p_0$, making the exponential mixing-time rate $c$ independent of $p$. In fact,
  `standardGlauberMatrix` mixes in time at most $\exp(O(N (\ln p)/p))$ with high probability when
  $\beta = (C + 1) (\ln p)/p$ (see `not_thm_main_uniform_c` in `SpectralBounds.lean`). Placing
  $\exists c > 0$ after $\forall p \ge p_0$ (uniformly in $\beta$, disorder realizations, and
  single-spin-flip chains) restores validity (`exists_mixingTime_ge_exp_of_gt`).
- **Integer radius alignment in Section `2.3`**: Applying Lemma `\label{lem:bottlesum}` requires
  $r N \in \mathbb{N}$; `tendsto_measureReal_goodEvent_atTop` and `exists_mixingTime_ge_exp_of_gt`
  use $r_N = \lfloor r_{\varepsilon,\delta}(p) N \rfloor / N$.
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology

/-! ### 1. Hamming-ball volume bounds and Corollary `cor:P1` -/

section BallBoundsAndCorP1

/-- Monotonicity of `hammingBallCard N r` in the normalized radius $r$. -/
theorem hammingBallCard_mono {N : ℕ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    hammingBallCard N r₁ ≤ hammingBallCard N r₂ := by
  rw [hammingBallCard_def, hammingBallCard_def]
  refine Finset.card_le_card fun σ hσ ↦ ?_
  rw [mem_hammingBall_iff] at hσ ⊢
  exact hσ.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N))

private lemma choose_le_choose_of_le_half {n j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n / 2) :
    Nat.choose n j ≤ Nat.choose n k := by
  induction hjk using Nat.decreasingInduction with
  | self => rfl
  | of_succ m hm ih => exact (Nat.choose_le_succ_of_lt_half_left (hm.trans_le hk)).trans ih

/-- Binary-entropy volume bound for Hamming balls of radius $s \in [0, 1/2]$:
$|B_s| \le (s N + 1) \exp(N H_2(s))$. -/
theorem hammingBallCard_le_exp_binEntropy {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    (hammingBallCard N s : ℝ) ≤ (s * (N : ℝ) + 1) * Real.exp ((N : ℝ) * Real.binEntropy s) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hcard : hammingBallCard 0 s ≤ 1 := by
      rw [hammingBallCard_def]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    have h1 : (hammingBallCard 0 s : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa using h1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let k : ℕ := Nat.floor (s * (N : ℝ))
  have hk_real : (k : ℝ) ≤ s * (N : ℝ) := Nat.floor_le (mul_nonneg hs0 hN_pos.le)
  have hk_half : k ≤ N / 2 := by
    have h2k : 2 * (k : ℝ) ≤ (N : ℝ) := by nlinarith [hk_real, hs2, hN_pos]
    have h2k_nat : 2 * k ≤ N := by exact_mod_cast h2k
    omega
  have hkN : k ≤ N := hk_half.trans (Nat.div_le_self N 2)
  let σ₀ : Fin N → Bool := fun _ ↦ false
  have hball_eq : hammingBall s σ₀ =
      (Finset.range (k + 1)).biUnion
        (fun j ↦ Finset.univ.filter fun σ : Fin N → Bool ↦ hammingDist σ σ₀ = j) := by
    ext σ
    simp only [mem_hammingBall_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.lt_succ_iff]
    constructor
    · intro hσ
      refine ⟨hammingDist σ σ₀, (Nat.le_floor_iff (mul_nonneg hs0 hN_pos.le)).mpr hσ, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (Nat.cast_le.mpr hj).trans hk_real
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
      (fun j ↦ Finset.univ.filter fun σ : Fin N → Bool ↦ hammingDist σ σ₀ = j) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hi hj
    rw [Finset.mem_filter] at hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hcard_eq : hammingBallCard N s = ∑ j ∈ Finset.range (k + 1), N.choose j := by
    rw [hammingBallCard_def]
    change (hammingBall s σ₀).card = _
    rw [hball_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hkN
    have hsph : (Finset.univ.filter fun σ : Fin N → Bool ↦ hammingDist σ σ₀ = j) =
        hammingSphere ((j : ℝ) / (N : ℝ)) σ₀ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingSphere_iff,
        div_mul_cancel₀ _ hN_pos.ne']
      exact Nat.cast_inj.symm
    rw [hsph, card_hammingSphere_eq_choose (div_mul_cancel₀ _ hN_pos.ne').symm σ₀]
  have hsum_le : (hammingBallCard N s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (N.choose k : ℝ) := by
    rw [hcard_eq, Nat.cast_sum]
    calc ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)
        ≤ ∑ _j ∈ Finset.range (k + 1), (N.choose k : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ Nat.cast_le.mpr ?_
          exact choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk_half
      _ = ((k + 1 : ℕ) : ℝ) * (N.choose k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hchoose : (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy s) := by
    refine (choose_le_exp_mul_binEntropy N k).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
    have hkdiv_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_pos.le
    have hkdiv_le : (k : ℝ) / (N : ℝ) ≤ s := (div_le_iff₀ hN_pos).mpr hk_real
    have hs2' : s ≤ (2⁻¹ : ℝ) := by linarith
    exact Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hkdiv_nn, hkdiv_le.trans hs2'⟩ ⟨hs0, hs2'⟩ hkdiv_le
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ s * (N : ℝ) + 1 := by push_cast; linarith
  exact hsum_le.trans (mul_le_mul hk1_le hchoose (Nat.cast_nonneg _) (by positivity))

/-- Doubled-radius Hamming ball bound for $r \in [0, 1/4]$:
$|B_{2r}| \le (2 r N + 1) \exp(2 N H_2(r))$. -/
theorem hammingBallCard_two_mul_le_exp_two_mul_binEntropy {N : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4) :
    (hammingBallCard N (2 * r) : ℝ) ≤
      (2 * r * (N : ℝ) + 1) * Real.exp (2 * (N : ℝ) * Real.binEntropy r) := by
  have h1 := hammingBallCard_le_exp_binEntropy (N := N) (s := 2 * r) (by linarith) (by linarith)
  have h2 := binEntropy_two_mul_le hr0 (by linarith : r ≤ 1 / 2)
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

private lemma tendsto_poly_sqrt_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-c * (N : ℝ)))
      atTop (𝓝 0) := by
  have hpow2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hscaled : Tendsto (fun N : ℕ ↦ 2 * (c ^ 2)⁻¹ * ((c * (N : ℝ)) ^ 2 * Real.exp (-(c * N))))
      atTop (𝓝 0) := by
    have hcomp := (hpow2.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul
      (2 * (c ^ 2)⁻¹)
    simpa [mul_zero] using hcomp
  refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_ hscaled
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq (by linarith)
  have hpoly : ((N : ℝ) + 1) * Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hcoeff : 2 * (c ^ 2)⁻¹ * (c * (N : ℝ)) ^ 2 = 2 * (N : ℝ) ^ 2 := by
    have hc0 : c ≠ 0 := hc.ne'
    field_simp [hc0]
  rw [← mul_assoc _ ((c * (N : ℝ)) ^ 2), hcoeff, show -c * (N : ℝ) = -(c * (N : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

/-- Corollary `cor:P1` (ratio bound, Eq. `eq:ratio`): for $\varepsilon \in (0, 1)$,
$r \in (0, 1/4)$, and $H_2(r) \le \frac{1}{4} \beta_c^2 \varepsilon$, there exist $c > 0$ and
$N_0 \ge 1$ such that $|B_{2r}| / \mathbb{E}[|\mathcal{L}_\varepsilon|] \le \exp(-N c)$ for
all $N \ge N_0$ (uniformly in $p$ and disorder space). -/
theorem exists_hammingBallCard_div_integral_le_exp {ε r : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 (1 / 4))
    (hent : Real.binEntropy r ≤ (1 / 4) * criticalBeta ^ 2 * ε) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∀ {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {g : Ω → (Fin p → Fin N) → ℝ}, IsStandardNormalDisorder μ g →
        (hammingBallCard N (2 * r) : ℝ) /
          ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ ≤
        Real.exp (-((N : ℝ) * c)) := by
  have hc_pos : 0 < criticalBeta ^ 2 / 4 * ε * (1 - ε) := by
    have := criticalBeta_pos
    have := hε.1
    have : 0 < 1 - ε := sub_pos.mpr hε.2
    positivity
  let c : ℝ := criticalBeta ^ 2 / 4 * ε * (1 - ε)
  let C₁ : ℝ := 2 * Real.sqrt (2 * Real.pi) * criticalBeta * (1 - ε)
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hC₁_pos : 0 < C₁ := by
    have := criticalBeta_pos
    dsimp only [C₁]
    positivity
  have hlim : Tendsto (fun N : ℕ ↦ C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) *
      Real.exp (-c * (N : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_poly_sqrt_mul_exp_neg_atTop hc_pos).const_mul C₁
  have hev_one : ∀ᶠ N : ℕ in atTop,
      C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-c * (N : ℝ))) ≤ 1 :=
    (Metric.tendsto_nhds.mp hlim 1 zero_lt_one).mono fun N hN ↦ by
      rw [Real.dist_eq, sub_zero] at hN
      exact (le_abs_self _).trans hN.le
  have hinv_half : ∀ᶠ N : ℕ in atTop,
      (criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ))⁻¹ ≤ 1 / 2 := by
    have hmul : 0 < criticalBeta ^ 2 * (1 - ε) ^ 2 := by
      have := criticalBeta_pos
      positivity
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 / (criticalBeta ^ 2 * (1 - ε) ^ 2)) + 1)]
      with N hN
    have hN_gt : 2 / (criticalBeta ^ 2 * (1 - ε) ^ 2) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_lt (by omega : _ < N))
    have h2_le : 2 ≤ criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ) := by
      calc 2 = (criticalBeta ^ 2 * (1 - ε) ^ 2) * (2 / (criticalBeta ^ 2 * (1 - ε) ^ 2)) :=
            (mul_div_cancel₀ 2 hmul.ne').symm
        _ ≤ criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hN_gt hmul.le
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_one.and (hinv_half.and (eventually_ge_atTop 1)))
  refine ⟨c, hc_pos, N₀, (hN₀ N₀ le_rfl).2.2, fun N hN {p} {Ω} _ {μ} {g} hg ↦ ?_⟩
  obtain ⟨hle_one, hinv_le, hN1⟩ := hN₀ N hN
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hE_ge0 := integral_card_largeFluctuationSet_ge hN_pos hg hε.2
  have hhalf_le : 1 / 2 ≤ 1 - (criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ))⁻¹ := by linarith
  have hE_ge : (C₁ * Real.sqrt (N : ℝ))⁻¹ *
      Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) ≤
      ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ := by
    refine le_trans ?_ hE_ge0
    have hsqrt_eq : C₁ * Real.sqrt (N : ℝ) =
        2 * (Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε)) := by
      dsimp only [C₁]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (N : ℝ)]
      ring
    rw [hsqrt_eq, mul_inv]
    have hβc_pos : 0 < criticalBeta := criticalBeta_pos
    calc (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε))⁻¹ *
            Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε)))
        = (Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε))⁻¹ * (1 / 2) *
            Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi * (N : ℝ)) * criticalBeta * (1 - ε))⁻¹ *
            (1 - (criticalBeta ^ 2 * (1 - ε) ^ 2 * (N : ℝ))⁻¹) *
            Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hhalf_le (by positivity)) (Real.exp_pos _).le
  have hB_le : (hammingBallCard N (2 * r) : ℝ) ≤
      ((N : ℝ) + 1) * Real.exp ((N : ℝ) * ((1 / 2 : ℝ) * criticalBeta ^ 2 * ε)) := by
    have hb := hammingBallCard_two_mul_le_exp_two_mul_binEntropy (N := N) hr.1.le hr.2.le
    refine hb.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    · nlinarith [hr.2]
    · nlinarith
  have hE_lb_pos : 0 < (C₁ * Real.sqrt (N : ℝ))⁻¹ *
      Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) := by positivity
  have hdiv1 := div_le_div₀ (by positivity) hB_le hE_lb_pos hE_ge
  have hexp_gap : Real.exp ((N : ℝ) * ((1 / 2 : ℝ) * criticalBeta ^ 2 * ε)) /
      Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))) =
      Real.exp (-((N : ℝ) * c)) * Real.exp (-c * (N : ℝ)) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real).ne'
  calc (hammingBallCard N (2 * r) : ℝ) /
          ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ
      ≤ ((N : ℝ) + 1) * Real.exp ((N : ℝ) * ((1 / 2 : ℝ) * criticalBeta ^ 2 * ε)) /
          ((C₁ * Real.sqrt (N : ℝ))⁻¹ *
            Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε)))) := hdiv1
    _ = C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-c * (N : ℝ))) *
          Real.exp (-((N : ℝ) * c)) := by
        calc ((N : ℝ) + 1) * Real.exp ((N : ℝ) * ((1 / 2 : ℝ) * criticalBeta ^ 2 * ε)) /
                ((C₁ * Real.sqrt (N : ℝ))⁻¹ *
                  Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε))))
            = (C₁ * Real.sqrt (N : ℝ)) * ((N : ℝ) + 1) *
                (Real.exp ((N : ℝ) * ((1 / 2 : ℝ) * criticalBeta ^ 2 * ε)) /
                  Real.exp ((N : ℝ) * (criticalBeta ^ 2 / 2 * ε * (2 - ε)))) := by
              field_simp [hC₁_pos.ne', hsN_ne]
          _ = (C₁ * Real.sqrt (N : ℝ)) * ((N : ℝ) + 1) *
                (Real.exp (-((N : ℝ) * c)) * Real.exp (-c * (N : ℝ))) := by rw [hexp_gap]
          _ = C₁ * (((N : ℝ) + 1) * Real.sqrt (N : ℝ) * Real.exp (-c * (N : ℝ))) *
                Real.exp (-((N : ℝ) * c)) := by ring
    _ ≤ 1 * Real.exp (-((N : ℝ) * c)) :=
        mul_le_mul_of_nonneg_right hle_one (Real.exp_pos _).le
    _ = Real.exp (-((N : ℝ) * c)) := one_mul _

/-- Corollary `cor:P1` (Paley–Zygmund lower bound, Eq. `eq:remprob`): whenever
$|B_{2r}| \le \mathbb{E}[|\mathcal{L}_\varepsilon|]$ and $N > 0$,
$\mathbb{P}(|\mathcal{L}_\varepsilon| > |B_{2r}|) \ge
(1 - |B_{2r}| / \mathbb{E}[|\mathcal{L}_\varepsilon|])^2
\frac{\mathbb{E}[|\mathcal{L}_\varepsilon|]^2}{\mathbb{E}[|\mathcal{L}_\varepsilon|^2]}$. -/
theorem measureReal_hammingBallCard_lt_card_largeFluctuationSet_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N p : ℕ} (hN : 0 < N)
    {g : Ω → (Fin p → Fin N) → ℝ} (hg : IsStandardNormalDisorder μ g)
    {ε r : ℝ} (hle : (hammingBallCard N (2 * r) : ℝ) ≤
      ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ) :
    (1 - (hammingBallCard N (2 * r) : ℝ) /
        ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ) ^ 2 *
      ((∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ∂μ) ^ 2 /
        ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ) ^ 2 ∂μ) ≤
      μ.real {ω | hammingBallCard N (2 * r) <
        (largeFluctuationSet ε (pSpinHamiltonian (g ω))).card} := by
  have := hg.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ ((largeFluctuationSet ε (pSpinHamiltonian (g ω))).card : ℝ)
  have hZ_Lp : MemLp Z 2 μ := memLp_two_card_largeFluctuationSet hN hg ε
  have hZ_nn : 0 ≤ᵐ[μ] Z := Eventually.of_forall fun ω ↦ Nat.cast_nonneg _
  have hE_eq : ∫ ω, Z ω ∂μ =
      (2 : ℝ) ^ N * ProbabilityTheory.gaussianQ (Real.sqrt (N : ℝ) * criticalBeta * (1 - ε)) :=
    integral_card_largeFluctuationSet_eq hN hg ε
  have hE_pos : 0 < ∫ ω, Z ω ∂μ := by
    rw [hE_eq]
    exact mul_pos (by positivity) (ProbabilityTheory.gaussianQ_pos _)
  let θ : ℝ := (hammingBallCard N (2 * r) : ℝ) / ∫ ω, Z ω ∂μ
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) hE_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hE_pos).mpr hle
  have hpz := ProbabilityTheory.paley_zygmund_gt hZ_Lp hZ_nn hE_pos hθ0 hθ1
  have hmul_eq : θ * ∫ x, Z x ∂μ = (hammingBallCard N (2 * r) : ℝ) :=
    div_mul_cancel₀ _ hE_pos.ne'
  have hset_eq : {ω | θ * ∫ x, Z x ∂μ < Z ω} =
      {ω | hammingBallCard N (2 * r) <
        (largeFluctuationSet ε (pSpinHamiltonian (g ω))).card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmul_eq, Z, Nat.cast_lt]
  rw [hset_eq, mul_div_assoc] at hpz
  exact hpz

/-- Combined consequence of `cor:P1` and second-moment concentration (`prop_concentration`):
for fixed $\varepsilon \in (0, 1)$, $r \in (0, 1/4)$ satisfying $H_2(r) \le \frac{1}{4}\beta_c^2
\varepsilon$, and $p \ge p_0(\varepsilon)$,
$\lim_{N \to \infty} \mathbb{P}(|\mathcal{L}_\varepsilon| > |B_{2r}|) = 1$. -/
theorem tendsto_measureReal_hammingBallCard_lt_card_largeFluctuationSet
    {ε r : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 (1 / 4))
    (hent : Real.binEntropy r ≤ (1 / 4) * criticalBeta ^ 2 * ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
        (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ),
        (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
        Tendsto (fun N ↦ (μ N).real {ω | hammingBallCard N (2 * r) <
          (largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card}) atTop (𝓝 1) := by
  obtain ⟨p₀, hp₀⟩ := tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq hε
  obtain ⟨c, hc_pos, N₀, hN₀_pos, hN₀⟩ := exists_hammingBallCard_div_integral_le_exp hε hr hent
  refine ⟨p₀, fun p hp Ω _ μ g hg ↦ ?_⟩
  have hconc := hp₀ p hp Ω μ g hg
  let θ : ℕ → ℝ := fun N ↦ (hammingBallCard N (2 * r) : ℝ) /
    ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)
  have hθ_tendsto : Tendsto θ atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-c * (N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos)).congr fun N ↦ by
            dsimp only [Function.comp_def]; ring)
    refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hexp_lim
    · exact div_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop N₀] with N hN
      have hbd := hN₀ N hN (hg N)
      simpa [θ, mul_comm] using hbd
  have hlow_lim : Tendsto (fun N ↦ (1 - θ N) ^ 2 *
      ((∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)) ^ 2 /
        ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ^ 2 ∂(μ N)))
      atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tendsto).pow 2
    simpa using h1.mul hconc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN
    have := (hg N).isProbabilityMeasure
    have hE_eq := integral_card_largeFluctuationSet_eq hN_pos (hg N) ε
    have hE_pos : 0 < ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N) :=
      by rw [hE_eq]; exact mul_pos (by positivity) (ProbabilityTheory.gaussianQ_pos _)
    have hθ_le : θ N ≤ 1 := (hN₀ N hN (hg N)).trans (Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith))
    have hle := (div_le_one hE_pos).mp hθ_le
    exact measureReal_hammingBallCard_lt_card_largeFluctuationSet_ge hN_pos (hg N) hle
  · exact Eventually.of_forall fun N ↦ by
      have := (hg N).isProbabilityMeasure
      exact measureReal_le_one

end BallBoundsAndCorP1

/-! ### 2. Null-measurability of landscape events under `IsStandardNormalDisorder` -/

section NullMeasurability

private lemma nullMeasurableSet_lt_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (c : ℝ) :
    NullMeasurableSet {ω | c < X ω} μ := by
  have hm : NullMeasurableSet {ω | c < hX.mk X ω} μ :=
    (measurableSet_lt measurable_const hX.measurable_mk).nullMeasurableSet
  refine hm.congr ?_
  filter_upwards [hX.ae_eq_mk] with ω hω
  simp only [hω]

private lemma nullMeasurableSet_le_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (c : ℝ) :
    NullMeasurableSet {ω | c ≤ X ω} μ := by
  have hm : NullMeasurableSet {ω | c ≤ hX.mk X ω} μ :=
    (measurableSet_le measurable_const hX.measurable_mk).nullMeasurableSet
  refine hm.congr ?_
  filter_upwards [hX.ae_eq_mk] with ω hω
  simp only [hω]

/-- Each spin membership event `σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))` is
null-measurable under `IsStandardNormalDisorder`. -/
theorem nullMeasurableSet_mem_largeFluctuationSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (ε : ℝ) (σ : Fin N → Bool) :
    NullMeasurableSet {ω | σ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))} μ := by
  have hX : AEMeasurable (fun ω ↦ -pSpinHamiltonian (g ω) σ) μ :=
    (hasGaussianLaw_pSpinHamiltonian hg σ).aemeasurable.neg
  simpa only [mem_largeFluctuationSet_iff] using
    nullMeasurableSet_lt_of_aemeasurable hX (criticalBeta * (1 - ε) * (N : ℝ))

/-- Cardinality exceedance `{ω | k < |L_ε|}` is null-measurable under
`IsStandardNormalDisorder`. -/
theorem nullMeasurableSet_card_largeFluctuationSet_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (ε : ℝ) (k : ℕ) :
    NullMeasurableSet {ω | k < (largeFluctuationSet ε (pSpinHamiltonian (g ω))).card} μ := by
  let c : ℝ := criticalBeta * (1 - ε) * (N : ℝ)
  let X : (Fin N → Bool) → Ω → ℝ := fun σ ω ↦ -pSpinHamiltonian (g ω) σ
  have hX : ∀ σ : Fin N → Bool, AEMeasurable (X σ) μ := fun σ ↦
    (hasGaussianLaw_pSpinHamiltonian hg σ).aemeasurable.neg
  let Y : Ω → ℕ := fun ω ↦ ∑ σ : Fin N → Bool, if c < (hX σ).mk (X σ) ω then 1 else 0
  have hY : Measurable Y := by
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    exact Measurable.ite (measurableSet_lt measurable_const (hX σ).measurable_mk)
      measurable_const measurable_const
  have hm : NullMeasurableSet {ω | k < Y ω} μ :=
    (measurableSet_lt measurable_const hY).nullMeasurableSet
  refine hm.congr ?_
  have hae : ∀ᵐ ω ∂μ, ∀ σ : Fin N → Bool, (hX σ).mk (X σ) ω = X σ ω :=
    ae_all_iff.mpr fun σ ↦ (hX σ).ae_eq_mk.symm
  filter_upwards [hae] with ω hω
  have hcard : (largeFluctuationSet ε (pSpinHamiltonian (g ω))).card = Y ω := by
    rw [largeFluctuationSet_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [c, X, hω σ]
  simp only [hcard]

/-- The good landscape event `goodEvent ε δ r g` is null-measurable under
`IsStandardNormalDisorder`. -/
theorem nullMeasurableSet_goodEvent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N p : ℕ} {g : Ω → (Fin p → Fin N) → ℝ}
    (hg : IsStandardNormalDisorder μ g) (ε δ r : ℝ) :
    NullMeasurableSet (goodEvent ε δ r g) μ := by
  let B : ℝ := -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r))
  have heq : goodEvent ε δ r g =
      {ω | hammingBallCard N (2 * r) < (largeFluctuationSet ε (pSpinHamiltonian (g ω))).card} ∩
        ⋂ σ₀ : Fin N → Bool,
          ({ω | σ₀ ∈ largeFluctuationSet ε (pSpinHamiltonian (g ω))}ᶜ ∪
            ⋂ τ ∈ hammingSphere r σ₀,
              {ω | B ≤ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ}) := by
    ext ω
    simp only [mem_goodEvent_iff, inGoodEvent_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, B, imp_iff_not_or]
  rw [heq]
  refine (nullMeasurableSet_card_largeFluctuationSet_gt hg ε _).inter
    (NullMeasurableSet.iInter fun σ₀ ↦
      (nullMeasurableSet_mem_largeFluctuationSet hg ε σ₀).compl.union
      (Finset.nullMeasurableSet_biInter _ fun τ _ ↦ ?_))
  have hG : AEMeasurable (fun ω ↦ gaussianDecomp p (pSpinHamiltonian (g ω)) σ₀ τ) μ :=
    measurable_snd.comp_aemeasurable
      (hasGaussianLaw_pSpinHamiltonian_gaussianDecomp_pair hg σ₀ τ).aemeasurable
  exact nullMeasurableSet_le_of_aemeasurable hG B

end NullMeasurability

/-! ### 3. Parameter choices, good-event convergence, and repaired `thm:main` -/

section MainTheorem

/-- Parameter $x_{\varepsilon,\delta} = \frac{3\varepsilon}{(1 - \varepsilon)^2 \delta^2}$ from
Section 2.3. -/
noncomputable def paramX (ε δ : ℝ) : ℝ := 3 * ε / ((1 - ε) ^ 2 * δ ^ 2)

/-- Definitional unfolding of `paramX`. -/
theorem paramX_def (ε δ : ℝ) : paramX ε δ = 3 * ε / ((1 - ε) ^ 2 * δ ^ 2) := rfl

/-- Positivity of `paramX ε δ` for $\varepsilon \in (0, 1)$ and $\delta \ne 0$. -/
theorem paramX_pos {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : δ ≠ 0) : 0 < paramX ε δ := by
  rw [paramX_def]
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  positivity

/-- Good-event Hamming radius $r_{\varepsilon,\delta}(p) = \mathrm{artanh}(x_{\varepsilon,\delta}) /
p$ (Eq. `def:r`). -/
noncomputable def paramRadius (ε δ : ℝ) (p : ℕ) : ℝ :=
  Real.artanh (paramX ε δ) / (p : ℝ)

/-- Definitional unfolding of `paramRadius`. -/
theorem paramRadius_def (ε δ : ℝ) (p : ℕ) :
    paramRadius ε δ p = Real.artanh (paramX ε δ) / (p : ℝ) := rfl

/-- Explicit logarithmic formula `r_{ε,δ}(p) = (1 / (2p)) * log ((1 + x)/(1 - x))`. -/
theorem paramRadius_eq_half_log_div {ε δ : ℝ} {p : ℕ} (hx : paramX ε δ ∈ Set.Icc (-1 : ℝ) 1) :
    paramRadius ε δ p = (1 / (2 * (p : ℝ))) * Real.log ((1 + paramX ε δ) / (1 - paramX ε δ)) := by
  rw [paramRadius_def, Real.artanh_eq_half_log hx]
  ring

/-- Positivity of `paramRadius ε δ p` when $p \ge 1$ and $x_{\varepsilon,\delta} \in (0, 1)$. -/
theorem paramRadius_pos {ε δ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx0 : 0 < paramX ε δ)
    (hx1 : paramX ε δ < 1) : 0 < paramRadius ε δ p := by
  rw [paramRadius_def]
  exact div_pos (Real.artanh_pos ⟨hx0, hx1⟩) (Nat.cast_pos.mpr (by omega))

/-- Cutoff inverse temperature threshold (Eq. `eq:cutoff_beta`):
$\frac{\gamma(r_{\varepsilon,\delta}(p)) (1 + x_{\varepsilon,\delta})}{\beta_c (1 - \varepsilon)(1 -
\delta) \cdot 2 x_{\varepsilon,\delta}}$. -/
noncomputable def goodEventCutoffBeta (ε δ : ℝ) (p : ℕ) : ℝ :=
  Real.binEntropy (paramRadius ε δ p) * (1 + paramX ε δ) /
    (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ))

/-- Definitional unfolding of `goodEventCutoffBeta`. -/
theorem goodEventCutoffBeta_def (ε δ : ℝ) (p : ℕ) :
    goodEventCutoffBeta ε δ p =
      Real.binEntropy (paramRadius ε δ p) * (1 + paramX ε δ) /
        (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ)) := rfl

/-- Asymptotic inverse-temperature constant $C_{\varepsilon,\delta}$ from `main.tex:471`:
$\frac{\mathrm{artanh}(x_{\varepsilon,\delta}) (1 + x_{\varepsilon,\delta})}{2 \beta_c
(1 - \varepsilon)(1 - \delta) x_{\varepsilon,\delta}}$. -/
noncomputable def cutoffConst (ε δ : ℝ) : ℝ :=
  Real.artanh (paramX ε δ) * (1 + paramX ε δ) /
    (2 * criticalBeta * (1 - ε) * (1 - δ) * paramX ε δ)

/-- Definitional unfolding of `cutoffConst`. -/
theorem cutoffConst_def (ε δ : ℝ) :
    cutoffConst ε δ =
      Real.artanh (paramX ε δ) * (1 + paramX ε δ) /
        (2 * criticalBeta * (1 - ε) * (1 - δ) * paramX ε δ) := rfl

/-- Covariance profile upper bound at `r = paramRadius ε δ p`:
$c_p(r) \le (1 - x) / (1 + x)$ when $p \ge 1$ and $0 \le r \le 1/2$. -/
theorem covarianceProfile_paramRadius_le {ε δ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hx : paramX ε δ ∈ Set.Ico (0 : ℝ) 1) (hr2 : paramRadius ε δ p ≤ 1 / 2) :
    covarianceProfile p (paramRadius ε δ p) ≤ (1 - paramX ε δ) / (1 + paramX ε δ) := by
  let r : ℝ := paramRadius ε δ p
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    rw [paramRadius_def]
    exact div_nonneg (Real.artanh_nonneg hx.1) (Nat.cast_nonneg p)
  have h12r_nn : 0 ≤ 1 - 2 * r := by linarith
  have h12r_exp : 1 - 2 * r ≤ Real.exp (-2 * r) := by
    linarith [Real.add_one_le_exp (-2 * r)]
  have hpow : (1 - 2 * r) ^ p ≤ Real.exp (-2 * r) ^ p := pow_le_pow_left₀ h12r_nn h12r_exp p
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pr : (p : ℝ) * (-2 * r) = -Real.log ((1 + paramX ε δ) / (1 - paramX ε δ)) := by
    dsimp only [r]
    rw [paramRadius_eq_half_log_div ⟨by linarith [hx.1], hx.2.le⟩]
    field_simp [hp0]
  have hpos_rat : 0 < (1 + paramX ε δ) / (1 - paramX ε δ) :=
    div_pos (by linarith [hx.1]) (sub_pos.mpr hx.2)
  rw [covarianceProfile_def]
  refine hpow.trans_eq ?_
  rw [← Real.exp_nat_mul, h2pr, Real.exp_neg, Real.exp_log hpos_rat, inv_div]

/-- Correlation-ratio lower bound $(1 - \varepsilon)^2 \delta^2
\frac{1 - c_p(r_{\varepsilon,\delta}(p))}{1 + c_p(r_{\varepsilon,\delta}(p))} \ge 3\varepsilon$. -/
theorem correlation_ratio_paramRadius_ge {ε δ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hx1 : paramX ε δ < 1) (hr2 : paramRadius ε δ p ≤ 1 / 2) :
    3 * ε ≤ (1 - ε) ^ 2 * δ ^ 2 *
      ((1 - covarianceProfile p (paramRadius ε δ p)) /
        (1 + covarianceProfile p (paramRadius ε δ p))) := by
  have hx0 : 0 < paramX ε δ := paramX_pos hε.1 hε.2 hδ.1.ne'
  have hr_nn : 0 ≤ paramRadius ε δ p := by
    rw [paramRadius_def]
    exact div_nonneg (Real.artanh_nonneg hx0.le) (Nat.cast_nonneg p)
  have hc_nn : 0 ≤ covarianceProfile p (paramRadius ε δ p) := covarianceProfile_nonneg hr2
  have hc_le := covarianceProfile_paramRadius_le hp ⟨hx0.le, hx1⟩ hr2
  have h1px_pos : 0 < 1 + paramX ε δ := by linarith
  have h1pc_pos : 0 < 1 + covarianceProfile p (paramRadius ε δ p) := by linarith
  have hfrac_ge : paramX ε δ ≤
      (1 - covarianceProfile p (paramRadius ε δ p)) /
        (1 + covarianceProfile p (paramRadius ε δ p)) := by
    have hrat_eq : paramX ε δ =
        (1 - (1 - paramX ε δ) / (1 + paramX ε δ)) /
          (1 + (1 - paramX ε δ) / (1 + paramX ε δ)) := by
      field_simp [h1px_pos.ne']
      ring
    rw [hrat_eq, div_le_div_iff₀ (by positivity) h1pc_pos]
    nlinarith [hc_le]
  have h1mε_ne : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
  have hδ_ne : δ ≠ 0 := hδ.1.ne'
  have hx_eq : (1 - ε) ^ 2 * δ ^ 2 * paramX ε δ = 3 * ε := by
    rw [paramX_def]
    field_simp [h1mε_ne, hδ_ne]
  calc 3 * ε = (1 - ε) ^ 2 * δ ^ 2 * paramX ε δ := hx_eq.symm
    _ ≤ (1 - ε) ^ 2 * δ ^ 2 *
        ((1 - covarianceProfile p (paramRadius ε δ p)) /
          (1 + covarianceProfile p (paramRadius ε δ p))) :=
      mul_le_mul_of_nonneg_left hfrac_ge (by positivity)

/-- Binary-entropy bound at `paramRadius ε δ p` (`main.tex:460`):
$\gamma(r_{\varepsilon,\delta}(p)) \le
\frac{2\,\mathrm{artanh}(x_{\varepsilon,\delta})}{p}
\ln\frac{p}{\mathrm{artanh}(x_{\varepsilon,\delta})}$. -/
theorem binEntropy_paramRadius_le {ε δ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hx : paramX ε δ ∈ Set.Ioo (0 : ℝ) 1) (hr2 : paramRadius ε δ p ≤ 1 / 2) :
    Real.binEntropy (paramRadius ε δ p) ≤
      (2 * Real.artanh (paramX ε δ) / (p : ℝ)) *
        Real.log ((p : ℝ) / Real.artanh (paramX ε δ)) := by
  have ha_pos : 0 < Real.artanh (paramX ε δ) := Real.artanh_pos hx
  have hr0 : 0 ≤ paramRadius ε δ p := (paramRadius_pos hp hx.1 hx.2).le
  have hbd := binEntropy_le_two_mul_log_inv hr0 hr2
  have hr_inv : (paramRadius ε δ p)⁻¹ = (p : ℝ) / Real.artanh (paramX ε δ) := by
    rw [paramRadius_def, inv_div]
  rw [hr_inv, paramRadius_def] at hbd
  simpa [paramRadius_def, mul_div_assoc'] using hbd

/-- Upper bound on `goodEventCutoffBeta ε δ p` in terms of `cutoffConst ε δ`. -/
theorem goodEventCutoffBeta_le_two_mul_cutoffConst {ε δ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hx1 : paramX ε δ < 1) (hr2 : paramRadius ε δ p ≤ 1 / 2) :
    goodEventCutoffBeta ε δ p ≤
      2 * cutoffConst ε δ * (Real.log ((p : ℝ) / Real.artanh (paramX ε δ)) / (p : ℝ)) := by
  have hx0 : 0 < paramX ε δ := paramX_pos hε.1 hε.2 hδ.1.ne'
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hβc : 0 < criticalBeta := criticalBeta_pos
  have hden : 0 < criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ) := by positivity
  have hbin := binEntropy_paramRadius_le hp ⟨hx0, hx1⟩ hr2
  rw [goodEventCutoffBeta_def, cutoffConst_def]
  calc Real.binEntropy (paramRadius ε δ p) * (1 + paramX ε δ) /
          (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ))
      ≤ ((2 * Real.artanh (paramX ε δ) / (p : ℝ)) *
            Real.log ((p : ℝ) / Real.artanh (paramX ε δ))) * (1 + paramX ε δ) /
          (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbin (by linarith [hx0])) hden.le
    _ = 2 * (Real.artanh (paramX ε δ) * (1 + paramX ε δ) /
            (2 * criticalBeta * (1 - ε) * (1 - δ) * paramX ε δ)) *
          (Real.log ((p : ℝ) / Real.artanh (paramX ε δ)) / (p : ℝ)) := by
        have hden0 : criticalBeta * (1 - ε) * (1 - δ) * paramX ε δ ≠ 0 := by positivity
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hden0, hp0]

private theorem exists_p0_goodEvent_params {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hx1 : paramX ε δ < 1) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧
      (∀ p ≥ p₀,
        paramRadius ε δ p < 1 / 4 ∧ Real.binEntropy (paramRadius ε δ p) ≤ criticalBeta ^ 2 * ε / 4)
      ∧ (∀ p ≥ p₀, ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
          (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ),
          (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
          Tendsto (fun N ↦
            (∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)) ^ 2 /
              ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ^ 2 ∂(μ N))
            atTop (𝓝 1)) := by
  obtain ⟨p_conc, hp_conc⟩ := tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq hε
  have ha_pos : 0 < Real.artanh (paramX ε δ) :=
    Real.artanh_pos ⟨paramX_pos hε.1 hε.2 hδ.1.ne', hx1⟩
  have hr_lim : Tendsto (fun p : ℕ ↦ paramRadius ε δ p) atTop (𝓝 0) := by
    have hinv : Tendsto (fun p : ℕ ↦ ((p : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [paramRadius_def, div_eq_mul_inv, mul_zero] using
      hinv.const_mul (Real.artanh (paramX ε δ))
  have hent_lim : Tendsto (fun p : ℕ ↦ Real.binEntropy (paramRadius ε δ p)) atTop (𝓝 0) := by
    have hcomp := (Real.binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hr_lim
    rw [Real.binEntropy_zero] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  have htarget_pos : 0 < criticalBeta ^ 2 * ε / 4 := by
    have := criticalBeta_pos
    have := hε.1
    positivity
  have hev_r : ∀ᶠ p : ℕ in atTop, paramRadius ε δ p < 1 / 4 :=
    hr_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_ent : ∀ᶠ p : ℕ in atTop,
      Real.binEntropy (paramRadius ε δ p) ≤ criticalBeta ^ 2 * ε / 4 :=
    hent_lim.eventually ((gt_mem_nhds htarget_pos).mono fun _ hx ↦ hx.le)
  obtain ⟨p_ent, hp_ent⟩ := eventually_atTop.mp (hev_r.and hev_ent)
  refine ⟨max 1 (max p_conc p_ent), le_max_left _ _, ?_, ?_⟩
  · intro p hp
    exact hp_ent p (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp)
  · intro p hp
    exact hp_conc p (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp)

private theorem tendsto_floor_radius_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun N : ℕ ↦ (Nat.floor (r * (N : ℝ)) : ℝ) / (N : ℝ)) atTop (𝓝 r) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfl_le : (Nat.floor (r * (N : ℝ)) : ℝ) ≤ r * (N : ℝ) :=
    Nat.floor_le (mul_nonneg hr hN_pos.le)
  have hfl_gt : r * (N : ℝ) - 1 < (Nat.floor (r * (N : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor (r * (N : ℝ))
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · dsimp only [Function.comp_def]
    rw [le_sub_iff_add_le, neg_add_eq_sub]
    have hrew : r - ((N : ℝ))⁻¹ = (r * (N : ℝ) - 1) / (N : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ hN_pos.ne', one_div]
    rw [hrew]
    exact (div_le_div_iff_of_pos_right hN_pos).mpr hfl_gt.le
  · rw [sub_le_iff_le_add]
    calc (Nat.floor (r * (N : ℝ)) : ℝ) / (N : ℝ)
        ≤ (r * (N : ℝ)) / (N : ℝ) := (div_le_div_iff_of_pos_right hN_pos).mpr hfl_le
      _ = r := mul_div_cancel_right₀ _ hN_pos.ne'
      _ ≤ ((N : ℝ))⁻¹ + r := le_add_of_nonneg_left (inv_nonneg.mpr hN_pos.le)

/-- Good-event convergence (`main.tex:432-455`): for $\varepsilon, \delta \in (0, 1)$ with
$x_{\varepsilon,\delta} < 1$, there exists $p_0 \ge 1$ such that for all $p \ge p_0$, taking the
integer-aligned radius $r_N = \lfloor r_{\varepsilon,\delta}(p) N \rfloor / N$ yields
$\lim_{N \to \infty} \mathbb{P}(\mathcal{G}_{\varepsilon,\delta}(r_N)) = 1$. -/
theorem tendsto_measureReal_goodEvent_atTop {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hx1 : paramX ε δ < 1) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧
      (∀ p ≥ p₀, paramRadius ε δ p < 1 / 4 ∧
        Real.binEntropy (paramRadius ε δ p) ≤ criticalBeta ^ 2 * ε / 4) ∧
      ∀ p ≥ p₀,
        ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
          (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ),
          (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
          Tendsto (fun N ↦ (μ N).real
            (goodEvent ε δ ((Nat.floor (paramRadius ε δ p * (N : ℝ)) : ℝ) / (N : ℝ)) (g N)))
            atTop (𝓝 1) := by
  obtain ⟨p₀, hp₀_pos, hparams, hconc⟩ := exists_p0_goodEvent_params hε hδ hx1
  refine ⟨p₀, hp₀_pos, hparams, fun p hp Ω _ μ g hg ↦ ?_⟩
  have hp1 : 1 ≤ p := le_trans hp₀_pos hp
  have hx0 : 0 < paramX ε δ := paramX_pos hε.1 hε.2 hδ.1.ne'
  let r : ℝ := paramRadius ε δ p
  have hr_pos : 0 < r := paramRadius_pos hp1 hx0 hx1
  obtain ⟨hr_lt, hent⟩ := hparams p hp
  have hr_mem : r ∈ Set.Ioo 0 (1 / 4) := ⟨hr_pos, hr_lt⟩
  let rN : ℕ → ℝ := fun N ↦ (Nat.floor (r * (N : ℝ)) : ℝ) / (N : ℝ)
  have hrN_lim : Tendsto rN atTop (𝓝 r) := tendsto_floor_radius_of_nonneg hr_pos.le
  have hent' : Real.binEntropy r ≤ (1 / 4) * criticalBeta ^ 2 * ε := by
    dsimp only [r]
    linarith
  obtain ⟨c_rat, hc_rat_pos, N_rat, hN_rat_pos, hN_rat⟩ :=
    exists_hammingBallCard_div_integral_le_exp hε hr_mem hent'
  have hconc_p := hconc p hp Ω μ g hg
  have hP1_lim : Tendsto (fun N ↦ (μ N).real
      {ω | hammingBallCard N (2 * rN N) <
        (largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card}) atTop (𝓝 1) := by
    have hP1_r : Tendsto (fun N ↦ (μ N).real
        {ω | hammingBallCard N (2 * r) <
          (largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card}) atTop (𝓝 1) := by
      let θ : ℕ → ℝ := fun N ↦ (hammingBallCard N (2 * r) : ℝ) /
        ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)
      have hθ_lim : Tendsto θ atTop (𝓝 0) := by
        have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-c_rat * (N : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((Filter.tendsto_neg_atTop_atBot.comp
              (tendsto_natCast_atTop_atTop.atTop_mul_const hc_rat_pos)).congr fun N ↦ by
                dsimp only [Function.comp_def]; ring)
        refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hexp_lim
        · exact div_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        · filter_upwards [eventually_ge_atTop N_rat] with N hN
          simpa [θ, mul_comm] using hN_rat N hN (hg N)
      have hlow : Tendsto (fun N ↦ (1 - θ N) ^ 2 *
          ((∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ∂(μ N)) ^ 2 /
            ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ) ^ 2 ∂(μ N)))
          atTop (𝓝 1) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).pow 2).mul hconc_p
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop N_rat] with N hN
        have hN_pos : 0 < N := lt_of_lt_of_le hN_rat_pos hN
        have := (hg N).isProbabilityMeasure
        have hE_eq := integral_card_largeFluctuationSet_eq hN_pos (hg N) ε
        have hE_pos : 0 < ∫ ω, ((largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card : ℝ)
            ∂(μ N) := by
          rw [hE_eq]
          exact mul_pos (by positivity) (ProbabilityTheory.gaussianQ_pos _)
        have hθ_le : θ N ≤ 1 := (hN_rat N hN (hg N)).trans (Real.exp_le_one_iff.mpr (by
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          nlinarith))
        exact measureReal_hammingBallCard_lt_card_largeFluctuationSet_ge hN_pos (hg N)
          ((div_le_one hE_pos).mp hθ_le)
      · exact Eventually.of_forall fun N ↦ by
          have := (hg N).isProbabilityMeasure
          exact measureReal_le_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP1_r tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have := (hg N).isProbabilityMeasure
      have hrN_le : rN N ≤ r := by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        dsimp only [rN]
        exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hr_pos.le hN_pos.le))
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
      exact lt_of_le_of_lt (hammingBallCard_mono (by linarith)) hω
    · exact Eventually.of_forall fun N ↦ by
        have := (hg N).isProbabilityMeasure
        exact measureReal_le_one
  have hL_compl_lim : Tendsto (fun N ↦ (μ N).real
      {ω | hammingBallCard N (2 * rN N) <
        (largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card}ᶜ) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hP1_lim
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have := (hg N).isProbabilityMeasure
    exact (probReal_compl_eq_one_sub₀
      (nullMeasurableSet_card_largeFluctuationSet_gt (hg N) ε _)).symm
  let pref : ℝ → ℝ := fun s ↦
    Real.sqrt (1 + covarianceProfile p s) /
      (2 * Real.pi * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ * Real.sqrt (1 - covarianceProfile p s))
  let expRate : ℝ → ℝ := fun s ↦
    criticalBeta ^ 2 *
      ((1 - ε) ^ 2 * δ ^ 2 * ((1 - covarianceProfile p s) / (1 + covarianceProfile p s)) -
        2 * ε * (1 - ε / 2)) - 2 * Real.binEntropy s
  have hc_lt1 : covarianceProfile p r < 1 :=
    covarianceProfile_lt_one_of_mem_Ioo hp1 ⟨hr_pos, by linarith⟩
  have hc_pos : 0 < covarianceProfile p r := covarianceProfile_pos (by linarith)
  have h1mc_pos : 0 < 1 - covarianceProfile p r := sub_pos.mpr hc_lt1
  have h1pc_pos : 0 < 1 + covarianceProfile p r := by linarith
  have hcov_cont : Continuous (covarianceProfile p) := by
    simp only [funext (covarianceProfile_def p)]
    fun_prop
  have hpref_cont : ContinuousAt pref r := by
    dsimp only [pref]
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuous_const.add hcov_cont).sqrt.continuousAt
    · refine ContinuousAt.mul continuousAt_const ?_
      exact ((continuous_const.sub hcov_cont).sqrt.continuousAt)
    · have := criticalBeta_pos
      have : 0 < 1 - ε := sub_pos.mpr hε.2
      have : 0 < δ := hδ.1
      have : 0 < Real.sqrt (1 - covarianceProfile p r) := Real.sqrt_pos.mpr h1mc_pos
      positivity
  have hrate_cont : ContinuousAt expRate r := by
    dsimp only [expRate]
    refine ContinuousAt.sub ?_ (continuousAt_const.mul Real.binEntropy_continuous.continuousAt)
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ continuousAt_const)
    refine ContinuousAt.mul continuousAt_const ?_
    exact ContinuousAt.div (continuousAt_const.sub hcov_cont.continuousAt)
      (continuousAt_const.add hcov_cont.continuousAt) h1pc_pos.ne'
  have hpref_lim : Tendsto (fun N : ℕ ↦ pref (rN N) / (N : ℝ)) atTop (𝓝 0) := by
    have hdiv := hpref_cont.tendsto.comp hrN_lim |>.div_atTop tendsto_natCast_atTop_atTop
    simpa using hdiv
  have hrate_r_pos : 0 < expRate r := by
    have hcorr := correlation_ratio_paramRadius_ge hp1 hε hδ hx1 (by linarith : r ≤ 1 / 2)
    have hβ_pos : 0 < criticalBeta := criticalBeta_pos
    have hε_pos : 0 < ε := hε.1
    dsimp only [expRate, r] at hcorr ⊢
    nlinarith [sq_pos_of_pos hβ_pos, sq_pos_of_pos hε_pos]
  have hev_rate : ∀ᶠ N : ℕ in atTop, 0 ≤ expRate (rN N) :=
    (hrate_cont.tendsto.comp hrN_lim).eventually
      ((lt_mem_nhds hrate_r_pos).mono fun _ hx ↦ hx.le)
  have hev_rN : ∀ᶠ N : ℕ in atTop, rN N ∈ Set.Ioo 0 (1 / 2) :=
    hrN_lim.eventually (Ioo_mem_nhds hr_pos (by linarith))
  have hG_bad_lim : Tendsto (fun N ↦ (μ N).real
      {ω | ∃ σ₀ ∈ largeFluctuationSet ε (pSpinHamiltonian (g N ω)),
        ∃ τ ∈ hammingSphere (rN N) σ₀,
          gaussianDecomp p (pSpinHamiltonian (g N ω)) σ₀ τ <
            -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p (rN N)))})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpref_lim
    filter_upwards [eventually_ge_atTop 1, hev_rN, hev_rate] with N hN1 hrN_mem hrate_nn
    have hN_pos : 0 < N := by omega
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hP2 := measureReal_exists_gaussianDecomp_lt_le hN_pos hp1 (hg N) hε hδ hrN_mem
    have hexp_le1 : Real.exp (-((N : ℝ) / 2) * expRate (rN N)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hrate_nn)
    have hpref_rew :
        Real.sqrt (1 + covarianceProfile p (rN N)) /
            (2 * Real.pi * (N : ℝ) * criticalBeta ^ 2 * (1 - ε) ^ 2 * δ *
              Real.sqrt (1 - covarianceProfile p (rN N))) =
          pref (rN N) / (N : ℝ) := by
      dsimp only [pref]
      rw [div_div]
      congr 1
      ring
    have hpref_nn : 0 ≤ pref (rN N) / (N : ℝ) := by
      have hc1 : 0 < 1 - covarianceProfile p (rN N) :=
        sub_pos.mpr (covarianceProfile_lt_one_of_mem_Ioo hp1 hrN_mem)
      have hc0 : 0 ≤ covarianceProfile p (rN N) := covarianceProfile_nonneg hrN_mem.2.le
      have : 0 < 1 - ε := sub_pos.mpr hε.2
      have : 0 < δ := hδ.1
      have : 0 < criticalBeta := criticalBeta_pos
      dsimp only [pref]
      positivity
    calc (μ N).real _
        ≤ (pref (rN N) / (N : ℝ)) * Real.exp (-((N : ℝ) / 2) * expRate (rN N)) := by
          simpa [hpref_rew, expRate] using hP2
      _ ≤ (pref (rN N) / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp_le1 hpref_nn
      _ = pref (rN N) / (N : ℝ) := mul_one _
  have hcompl_lim : Tendsto (fun N ↦ (μ N).real (goodEvent ε δ (rN N) (g N))ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using hL_compl_lim.add hG_bad_lim)
    filter_upwards [eventually_ge_atTop 1] with N _
    have := (hg N).isProbabilityMeasure
    have hsub : (goodEvent ε δ (rN N) (g N))ᶜ ⊆
        {ω | hammingBallCard N (2 * rN N) <
          (largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card}ᶜ ∪
        {ω | ∃ σ₀ ∈ largeFluctuationSet ε (pSpinHamiltonian (g N ω)),
          ∃ τ ∈ hammingSphere (rN N) σ₀,
            gaussianDecomp p (pSpinHamiltonian (g N ω)) σ₀ τ <
              -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p (rN N)))} := by
      intro ω hω
      rw [Set.mem_compl_iff, mem_goodEvent_iff, inGoodEvent_iff, not_and] at hω
      by_cases hL : hammingBallCard N (2 * rN N) <
          (largeFluctuationSet ε (pSpinHamiltonian (g N ω))).card
      · right
        have hnot := hω hL
        push Not at hnot
        exact hnot
      · left
        exact hL
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hres := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_lim
  rw [sub_zero] at hres
  refine hres.congr fun N ↦ ?_
  have := (hg N).isProbabilityMeasure
  have heq : (goodEvent ε δ (rN N) (g N))ᶜᶜ = goodEvent ε δ (rN N) (g N) := compl_compl _
  rw [← heq, probReal_compl_eq_one_sub₀ (nullMeasurableSet_goodEvent (hg N) ε δ (rN N)).compl,
    compl_compl]

/-- Parameterized mixing-time lower bound for any $\varepsilon, \delta \in (0, 1)$ with
$x_{\varepsilon,\delta} < 1$ and $\beta > \beta_{\mathrm{cutoff}}(\varepsilon, \delta, p)$. -/
theorem exists_mixingTime_ge_exp_of_goodEventCutoffBeta {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hx1 : paramX ε δ < 1) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p ≥ p₀, ∀ β > goodEventCutoffBeta ε δ p, ∃ c > 0,
      ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
        (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ)
        (P : ∀ N, Ω N → Matrix (Fin N → Bool) (Fin N → Bool) ℝ),
        (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
        (∀ N ω, IsStochasticMatrix (P N ω)) →
        (∀ N ω, (P N ω).IsIrreducible) →
        (∀ N ω, (P N ω).IsAperiodic) →
        (∀ N ω, IsStationaryMeasure (P N ω) (gibbsDist (pSpinHamiltonian (g N ω)) β)) →
        (∀ N ω, IsSingleSpinFlipWalk (P N ω)) →
        Tendsto (fun N ↦ (μ N).real {ω |
          Real.exp ((N : ℝ) * c) ≤
            ((P N ω).mixingTime (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ)})
          atTop (𝓝 1) := by
  obtain ⟨p₀, hp₀_pos, hparams, hgood_lim⟩ := tendsto_measureReal_goodEvent_atTop hε hδ hx1
  refine ⟨p₀, hp₀_pos, fun p hp β hβ ↦ ?_⟩
  have hp1 : 1 ≤ p := le_trans hp₀_pos hp
  have hx0 : 0 < paramX ε δ := paramX_pos hε.1 hε.2 hδ.1.ne'
  let r : ℝ := paramRadius ε δ p
  have hr_pos : 0 < r := paramRadius_pos hp1 hx0 hx1
  obtain ⟨hr_lt, _⟩ := hparams p hp
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hβc : 0 < criticalBeta := criticalBeta_pos
  have hcut_nn : 0 ≤ goodEventCutoffBeta ε δ p := by
    rw [goodEventCutoffBeta_def]
    have hbin_nn := Real.binEntropy_nonneg hr_pos.le (by linarith)
    positivity
  have hβ_pos : 0 < β := lt_of_le_of_lt hcut_nn hβ
  have hc_cov_le := covarianceProfile_paramRadius_le hp1 ⟨hx0.le, hx1⟩ (by linarith)
  have h1mc_ge : 2 * paramX ε δ / (1 + paramX ε δ) ≤ 1 - covarianceProfile p r := by
    have h1px : 0 < 1 + paramX ε δ := by linarith
    have hrew : 1 - (1 - paramX ε δ) / (1 + paramX ε δ) = 2 * paramX ε δ / (1 + paramX ε δ) := by
      field_simp [h1px.ne']
      ring
    linarith
  let gap_r : ℝ :=
    β * criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p r) - Real.binEntropy r
  have hgap_r_pos : 0 < gap_r := by
    have hden_pos : 0 < criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ) := by positivity
    have hprod_lt : Real.binEntropy r * (1 + paramX ε δ) <
        β * (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ)) := by
      rw [goodEventCutoffBeta_def] at hβ
      exact (div_lt_iff₀ hden_pos).mp hβ
    have h1px : 0 < 1 + paramX ε δ := by linarith
    have hmul_gt : Real.binEntropy r <
        β * criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ / (1 + paramX ε δ)) := by
      have hdiv := (lt_div_iff₀ h1px).mpr hprod_lt
      refine hdiv.trans_eq ?_
      ring
    have hle : β * criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ / (1 + paramX ε δ)) ≤
        β * criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p r) :=
      mul_le_mul_of_nonneg_left h1mc_ge (by positivity)
    dsimp only [gap_r]
    linarith
  refine ⟨gap_r / 4, by positivity, fun Ω _ μ g P hg hP hIrr hAp hstat hwalk ↦ ?_⟩
  let rN : ℕ → ℝ := fun N ↦ (Nat.floor (r * (N : ℝ)) : ℝ) / (N : ℝ)
  have hrN_lim : Tendsto rN atTop (𝓝 r) := tendsto_floor_radius_of_nonneg hr_pos.le
  have hcov_cont : Continuous (covarianceProfile p) := by
    simp only [funext (covarianceProfile_def p)]
    fun_prop
  let gap : ℝ → ℝ := fun s ↦
    β * criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p s) - Real.binEntropy s
  have hgap_cont : ContinuousAt gap r :=
    (continuousAt_const.mul (continuousAt_const.sub hcov_cont.continuousAt)).sub
      Real.binEntropy_continuous.continuousAt
  have hev_gap : ∀ᶠ N : ℕ in atTop, gap_r / 2 ≤ gap (rN N) :=
    (hgap_cont.tendsto.comp hrN_lim).eventually
      ((lt_mem_nhds (by linarith : gap_r / 2 < gap_r)).mono fun _ hx ↦ hx.le)
  have hev_rN_lo : ∀ᶠ N : ℕ in atTop, ((N : ℝ))⁻¹ ≤ rN N := by
    have hr_half : 0 < r / 2 := half_pos hr_pos
    have h1 : ∀ᶠ N : ℕ in atTop, r / 2 ≤ rN N :=
      hrN_lim.eventually ((lt_mem_nhds (by linarith : r / 2 < r)).mono fun _ hx ↦ hx.le)
    have h2 : ∀ᶠ N : ℕ in atTop, ((N : ℝ))⁻¹ ≤ r / 2 :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
        ((gt_mem_nhds hr_half).mono fun _ hx ↦ hx.le)
    filter_upwards [h1, h2] with N hN1 hN2 using hN2.trans hN1
  have hev_rN_hi : ∀ᶠ N : ℕ in atTop, rN N < 1 / 2 :=
    hrN_lim.eventually (gt_mem_nhds (by linarith : r < 1 / 2))
  have hev_four : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ Real.exp ((N : ℝ) * (gap_r / 4)) := by
    have hlim : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (gap_r / 4))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    exact hlim.eventually_ge_atTop 4
  have hgood := hgood_lim p hp Ω μ g hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_gap, hev_rN_lo, hev_rN_hi, hev_four]
      with N hN1 hgap_N hr_lo hr_hi h4
    have := (hg N).isProbabilityMeasure
    have hN_pos : 0 < N := by omega
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    rw [mem_goodEvent_iff] at hω
    have hkr : ∃ k : ℕ, (k : ℝ) = rN N * (N : ℝ) :=
      ⟨Nat.floor (r * (N : ℝ)), (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')).symm⟩
    have hdet := four_mul_mixingTime_ge_of_inGoodEvent hN_pos hβ_pos.le hr_lo hr_hi hkr
      (hP N ω) (hIrr N ω) (hAp N ω) (hstat N ω) (hwalk N ω) hω
    have hbot : Real.exp ((N : ℝ) * (gap_r / 2)) ≤
        4 * ((P N ω).mixingTime (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hdet
      exact mul_le_mul_of_nonneg_left hgap_N (Nat.cast_nonneg N)
    have hexp_split : Real.exp ((N : ℝ) * (gap_r / 2)) =
        Real.exp ((N : ℝ) * (gap_r / 4)) * Real.exp ((N : ℝ) * (gap_r / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4_le : 4 * Real.exp ((N : ℝ) * (gap_r / 4)) ≤
        Real.exp ((N : ℝ) * (gap_r / 2)) := by
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    change Real.exp ((N : ℝ) * (gap_r / 4)) ≤ _
    linarith
  · exact Eventually.of_forall fun N ↦ by
      have := (hg N).isProbabilityMeasure
      exact measureReal_le_one

private lemma half_lt_artanh_25_48 : (1 / 2 : ℝ) < Real.artanh (25 / 48) := by
  have hmem : (25 / 48 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [Real.artanh_eq_half_log hmem, show (1 + 25 / 48 : ℝ) / (1 - 25 / 48) = 73 / 23 by norm_num]
  have hexp1 : Real.exp 1 < 73 / 23 := by linarith [Real.exp_one_lt_d9]
  have hlog1 : 1 < Real.log (73 / 23) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  linarith

/-- Repaired main result (`\label{thm:main}`, `main.tex:190-196`): there exist $C > 0$ and
$p_0 \ge 1$ such that for all $p \ge p_0$, there exists $c = c(p) > 0$ (uniform in $\beta$,
disorder probability spaces, and chains) such that for all $\beta > C \frac{\ln p}{p}$ and every
stochastic, irreducible, aperiodic, single-spin-flip chain with stationary distribution
`gibbsDist`, $\lim_{N \to \infty} \mathbb{P}(t_{\mathrm{mix}} \ge e^{N c}) = 1$. -/
theorem exists_mixingTime_ge_exp_of_gt :
    ∃ C > 0, ∃ p₀ : ℕ, 1 ≤ p₀ ∧
      ∀ p ≥ p₀, ∃ c > 0, ∀ β > C * (Real.log (p : ℝ) / (p : ℝ)),
        ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
          (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ)
          (P : ∀ N, Ω N → Matrix (Fin N → Bool) (Fin N → Bool) ℝ),
          (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
          (∀ N ω, IsStochasticMatrix (P N ω)) →
          (∀ N ω, (P N ω).IsIrreducible) →
          (∀ N ω, (P N ω).IsAperiodic) →
          (∀ N ω, IsStationaryMeasure (P N ω) (gibbsDist (pSpinHamiltonian (g N ω)) β)) →
          (∀ N ω, IsSingleSpinFlipWalk (P N ω)) →
          Tendsto (fun N ↦ (μ N).real {ω |
            Real.exp ((N : ℝ) * c) ≤
              ((P N ω).mixingTime (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ)})
            atTop (𝓝 1) := by
  let ε : ℝ := 1 / 25
  let δ : ℝ := 1 / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [ε]
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [δ]
  have hx_eq : paramX ε δ = 25 / 48 := by norm_num [paramX_def, ε, δ]
  have hx0 : 0 < paramX ε δ := by rw [hx_eq]; norm_num
  have hx1 : paramX ε δ < 1 := by rw [hx_eq]; norm_num
  obtain ⟨p₁, hp₁_pos, hparams, hgood_lim⟩ := tendsto_measureReal_goodEvent_atTop hε hδ hx1
  have ha_half : 1 / 2 < Real.artanh (paramX ε δ) := by rw [hx_eq]; exact half_lt_artanh_25_48
  let C : ℝ := 8 * cutoffConst ε δ
  have hC_pos : 0 < C := by
    have hβc : 0 < criticalBeta := criticalBeta_pos
    have h1px : 0 < 1 + paramX ε δ := by linarith
    have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
    have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
    dsimp only [C]
    rw [cutoffConst_def]
    positivity
  refine ⟨C, hC_pos, max 2 p₁, le_trans (by norm_num) (le_max_left 2 p₁), fun p hp ↦ ?_⟩
  have hp2 : 2 ≤ p := le_trans (le_max_left 2 p₁) hp
  have hp_ge1 : p₁ ≤ p := le_trans (le_max_right 2 p₁) hp
  have hp1 : 1 ≤ p := by omega
  let r : ℝ := paramRadius ε δ p
  obtain ⟨hr_lt, _⟩ := hparams p hp_ge1
  have hr_pos : 0 < r := paramRadius_pos hp1 hx0 hx1
  have hbin_r_pos : 0 < Real.binEntropy r := Real.binEntropy_pos hr_pos (by linarith)
  let c : ℝ := Real.binEntropy r / 4
  refine ⟨c, by positivity, fun β hβ Ω _ μ g P hg hP hIrr hAp hstat hwalk ↦ ?_⟩
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hratio_le : Real.log ((p : ℝ) / Real.artanh (paramX ε δ)) ≤ 2 * Real.log (p : ℝ) := by
    have hnum_le : (p : ℝ) / Real.artanh (paramX ε δ) ≤ (p : ℝ) ^ 2 := by
      have ha_pos : 0 < Real.artanh (paramX ε δ) := by linarith
      rw [div_le_iff₀ ha_pos]
      nlinarith
    have hpos : 0 < (p : ℝ) / Real.artanh (paramX ε δ) := by positivity
    calc Real.log ((p : ℝ) / Real.artanh (paramX ε δ))
        ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log hpos hnum_le
      _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
  have hcut_le : 2 * goodEventCutoffBeta ε δ p ≤ C * (Real.log (p : ℝ) / (p : ℝ)) := by
    have hbd := goodEventCutoffBeta_le_two_mul_cutoffConst hp1 hε hδ hx1 (by linarith)
    have hcc_nn : 0 ≤ cutoffConst ε δ := by dsimp only [C] at hC_pos; linarith
    calc 2 * goodEventCutoffBeta ε δ p
        ≤ 2 * (2 * cutoffConst ε δ *
            (Real.log ((p : ℝ) / Real.artanh (paramX ε δ)) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd zero_le_two
      _ ≤ 2 * (2 * cutoffConst ε δ * ((2 * Real.log (p : ℝ)) / (p : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            zero_le_two
          exact div_le_div_of_nonneg_right hratio_le (Nat.cast_nonneg p)
      _ = C * (Real.log (p : ℝ) / (p : ℝ)) := by dsimp only [C]; ring
  have hβ_gt : 2 * goodEventCutoffBeta ε δ p < β := lt_of_le_of_lt hcut_le hβ
  have hcut_nn : 0 ≤ goodEventCutoffBeta ε δ p := by
    rw [goodEventCutoffBeta_def]
    have h1px : 0 < 1 + paramX ε δ := by linarith
    have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
    have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
    have hβc : 0 < criticalBeta := criticalBeta_pos
    have hbin_nn := hbin_r_pos.le
    positivity
  have hβ_pos : 0 < β := lt_of_le_of_lt (by linarith) hβ_gt
  have hc_cov_le := covarianceProfile_paramRadius_le hp1 ⟨hx0.le, hx1⟩ (by linarith)
  have h1mc_ge : 2 * paramX ε δ / (1 + paramX ε δ) ≤ 1 - covarianceProfile p r := by
    have h1px : 0 < 1 + paramX ε δ := by linarith
    have hrew : 1 - (1 - paramX ε δ) / (1 + paramX ε δ) = 2 * paramX ε δ / (1 + paramX ε δ) := by
      field_simp [h1px.ne']
      ring
    linarith
  have hβ_prod_ge : 2 * Real.binEntropy r ≤
      β * criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p r) := by
    have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
    have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
    have hβc : 0 < criticalBeta := criticalBeta_pos
    have h1px : 0 < 1 + paramX ε δ := by linarith
    have hden_pos : 0 < criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ) := by positivity
    have hcut_rew : goodEventCutoffBeta ε δ p *
        (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ / (1 + paramX ε δ))) =
        Real.binEntropy r := by
      dsimp only [r]
      rw [goodEventCutoffBeta_def]
      field_simp [hden_pos.ne', h1px.ne']
    calc 2 * Real.binEntropy r
        = 2 * goodEventCutoffBeta ε δ p *
            (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ / (1 + paramX ε δ))) := by
          rw [← hcut_rew]; ring
      _ ≤ β * (criticalBeta * (1 - ε) * (1 - δ) * (2 * paramX ε δ / (1 + paramX ε δ))) :=
          mul_le_mul_of_nonneg_right hβ_gt.le (by positivity)
      _ ≤ β * (criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mc_ge (by positivity)) hβ_pos.le
      _ = β * criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p r) := by ring
  let rN : ℕ → ℝ := fun N ↦ (Nat.floor (r * (N : ℝ)) : ℝ) / (N : ℝ)
  have hrN_lim : Tendsto rN atTop (𝓝 r) := tendsto_floor_radius_of_nonneg hr_pos.le
  have hcov_cont : Continuous (covarianceProfile p) := by
    simp only [funext (covarianceProfile_def p)]
    fun_prop
  let gap : ℝ → ℝ := fun s ↦
    β * criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p s) - Real.binEntropy s
  have hgap_cont : ContinuousAt gap r :=
    (continuousAt_const.mul (continuousAt_const.sub hcov_cont.continuousAt)).sub
      Real.binEntropy_continuous.continuousAt
  have hgap_r_ge : Real.binEntropy r ≤ gap r := by dsimp only [gap]; linarith
  have hev_gap : ∀ᶠ N : ℕ in atTop, 2 * c ≤ gap (rN N) :=
    (hgap_cont.tendsto.comp hrN_lim).eventually
      ((lt_mem_nhds (by dsimp only [c]; linarith : 2 * c < gap r)).mono fun _ hx ↦ hx.le)
  have hev_rN_lo : ∀ᶠ N : ℕ in atTop, ((N : ℝ))⁻¹ ≤ rN N := by
    have hr_half : 0 < r / 2 := half_pos hr_pos
    have h1 : ∀ᶠ N : ℕ in atTop, r / 2 ≤ rN N :=
      hrN_lim.eventually ((lt_mem_nhds (by linarith : r / 2 < r)).mono fun _ hx ↦ hx.le)
    have h2 : ∀ᶠ N : ℕ in atTop, ((N : ℝ))⁻¹ ≤ r / 2 :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
        ((gt_mem_nhds hr_half).mono fun _ hx ↦ hx.le)
    filter_upwards [h1, h2] with N hN1 hN2 using hN2.trans hN1
  have hev_rN_hi : ∀ᶠ N : ℕ in atTop, rN N < 1 / 2 :=
    hrN_lim.eventually (gt_mem_nhds (by linarith : r < 1 / 2))
  have hev_four : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ Real.exp ((N : ℝ) * c) := by
    have hlim : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * c)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    exact hlim.eventually_ge_atTop 4
  have hgood := hgood_lim p hp_ge1 Ω μ g hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_gap, hev_rN_lo, hev_rN_hi, hev_four]
      with N hN1 hgap_N hr_lo hr_hi h4
    have := (hg N).isProbabilityMeasure
    have hN_pos : 0 < N := by omega
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    rw [mem_goodEvent_iff] at hω
    have hkr : ∃ k : ℕ, (k : ℝ) = rN N * (N : ℝ) :=
      ⟨Nat.floor (r * (N : ℝ)), (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')).symm⟩
    have hdet := four_mul_mixingTime_ge_of_inGoodEvent hN_pos hβ_pos.le hr_lo hr_hi hkr
      (hP N ω) (hIrr N ω) (hAp N ω) (hstat N ω) (hwalk N ω) hω
    have hbot : Real.exp ((N : ℝ) * (2 * c)) ≤
        4 * ((P N ω).mixingTime (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hdet
      exact mul_le_mul_of_nonneg_left hgap_N (Nat.cast_nonneg N)
    have hexp_split : Real.exp ((N : ℝ) * (2 * c)) =
        Real.exp ((N : ℝ) * c) * Real.exp ((N : ℝ) * c) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4_le : 4 * Real.exp ((N : ℝ) * c) ≤ Real.exp ((N : ℝ) * (2 * c)) := by
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    change Real.exp ((N : ℝ) * c) ≤ _
    linarith
  · exact Eventually.of_forall fun N ↦ by
      have := (hg N).isProbabilityMeasure
      exact measureReal_le_one

/-- Specialization of `exists_mixingTime_ge_exp_of_gt` to `standardGlauberMatrix`. -/
theorem exists_mixingTime_standardGlauberMatrix_ge_exp_of_gt :
    ∃ C > 0, ∃ p₀ : ℕ, 1 ≤ p₀ ∧
      ∀ p ≥ p₀, ∃ c > 0, ∀ β > C * (Real.log (p : ℝ) / (p : ℝ)),
        ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
          (g : ∀ N, Ω N → (Fin p → Fin N) → ℝ),
          (∀ N, IsStandardNormalDisorder (μ N) (g N)) →
          Tendsto (fun N ↦ (μ N).real {ω |
            Real.exp ((N : ℝ) * c) ≤
              ((standardGlauberMatrix (pSpinHamiltonian (g N ω)) β).mixingTime
                (gibbsDist (pSpinHamiltonian (g N ω)) β) (1 / 4) : ℝ)})
            atTop (𝓝 1) := by
  obtain ⟨C, hC_pos, p₀, hp₀, hmain⟩ := exists_mixingTime_ge_exp_of_gt
  refine ⟨C, hC_pos, p₀, hp₀, fun p hp ↦ ?_⟩
  obtain ⟨c, hc_pos, hc⟩ := hmain p hp
  refine ⟨c, hc_pos, fun β hβ Ω _ μ g hg ↦ hc β hβ Ω μ g
    (fun N ω ↦ standardGlauberMatrix (pSpinHamiltonian (g N ω)) β) hg
    (fun N ω ↦ isStochasticMatrix_standardGlauberMatrix _ _)
    (fun N ω ↦ isIrreducible_standardGlauberMatrix _ _)
    (fun N ω ↦ isAperiodic_standardGlauberMatrix _ _)
    (fun N ω ↦ isStationaryMeasure_standardGlauberMatrix _ _)
    (fun N ω ↦ isSingleSpinFlipWalk_standardGlauberMatrix _ _)⟩

end MainTheorem

end Papers.arxiv_2605_14681
