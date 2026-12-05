module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2609_18312.GaussianComparison
public import Papers.arxiv_2609_18312.PlainCalculus

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Proportional-Regime Plain Random Dual Limit and Gaussian Concentration

Asymptotic evaluation of the plain Random Duality Theory (RDT) upper bound in the proportional
high-dimensional regime, deterministic subset-averaging and law-of-large-numbers bounds for the
top-$k$ Gaussian sum, primal asymptotic upper bounds, and sub-Gaussian concentration of both the
largest average submatrix $\xi$ and the plain random dual $L$.

## Main declarations

- **Proportional-regime index bounds (`Papers.arxiv_2609_18312`)**:
  `eventually_submatrix_bounds_of_tendsto`.
- **One-channel top-$k$ Gaussian expectation bounds and limits (`Papers.arxiv_2609_18312`)**:
  `integral_submatrixMaxLinear_le`,
  `tendsto_inv_sqrt_card_mul_integral_submatrixMaxLinear`,
  `tendsto_one_div_sqrt_mul_integral_submatrixMaxLinear`.
- **Proportional-regime plain random dual limit and primal upper bounds
  (`Papers.arxiv_2609_18312`)**:
  `expectedPlainRandomDual_le`, `tendsto_sqrt_mul_expectedPlainRandomDual`,
  `tendsto_sqrt_mul_expectedPlainRandomDual_sInf`, `tendsto_sqrt_mul_integral_plainRandomDual`,
  `isBoundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix`,
  `isCoboundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix`,
  `limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound`,
  `tendsto_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound`,
  `tendsto_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound`,
  `limsup_sqrt_mul_expectedMaxAvgSubmatrix_square_le`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_square_le`.
- **Euclidean Lipschitz continuity and Gaussian concentration (`Papers.arxiv_2609_18312`)**:
  `lipschitzWith_submatrixMaxLinear`, `lipschitzWith_maxAvgSubmatrix`,
  `lipschitzWith_plainRandomDual`, `measureReal_sub_expectedMaxAvgSubmatrix_ge_le`,
  `measureReal_abs_sub_expectedMaxAvgSubmatrix_ge_le`,
  `measureReal_abs_sub_expectedPlainRandomDual_ge_le`,
  `tendsto_measureReal_abs_sqrt_mul_plainRandomDual_sub_plainRdtBound`,
  `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_plainRdtBound_add`.

## Source correspondence

Mihailo Stojnic, *RDT based upper bounds on the largest average submatrix values*,
`arXiv:2609.18312v1`:
- `\label{eq:amat0a0}`: `eventually_submatrix_bounds_of_tendsto`.
- `\label{eq:hrd8}`, `\label{eq:hrd10}`: `integral_submatrixMaxLinear_le`,
  `tendsto_inv_sqrt_card_mul_integral_submatrixMaxLinear`,
  `tendsto_one_div_sqrt_mul_integral_submatrixMaxLinear`, `expectedPlainRandomDual_le`,
  `tendsto_sqrt_mul_expectedPlainRandomDual`, `tendsto_sqrt_mul_expectedPlainRandomDual_sInf`,
  `tendsto_sqrt_mul_integral_plainRandomDual`.
- `\label{thm:thm1}`, `\label{cor:cor1}`:
  `isBoundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix`,
  `isCoboundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix`,
  `limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound`,
  `tendsto_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound`,
  `tendsto_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound`,
  `limsup_sqrt_mul_expectedMaxAvgSubmatrix_square_le`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_square_le`.
- `\label{rem:rem0}`: `lipschitzWith_submatrixMaxLinear`, `lipschitzWith_maxAvgSubmatrix`,
  `lipschitzWith_plainRandomDual`, `measureReal_sub_expectedMaxAvgSubmatrix_ge_le`,
  `measureReal_abs_sub_expectedMaxAvgSubmatrix_ge_le`,
  `measureReal_abs_sub_expectedPlainRandomDual_ge_le`,
  `tendsto_measureReal_abs_sqrt_mul_plainRandomDual_sub_plainRdtBound`,
  `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_plainRdtBound_add`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_18312

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Eventual Index Bounds from Proportional Scaling -/

private lemma tendsto_natCast_div_self :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (Nat.cast_pos.mpr hn).ne').symm)

private lemma eventually_channel_bounds_of_tendsto {d k : ℕ → ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ k n ∧ k n < d n ∧ 1 ≤ d n := by
  filter_upwards [eventually_ge_atTop 1, hk.eventually (eventually_gt_nhds hβ),
    (hd.sub hk).eventually (eventually_gt_nhds (sub_pos.mpr hβα))] with n hn hk_pos hdiff
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkn_pos : (0 : ℝ) < (k n : ℝ) := by
    have hmul := mul_pos hk_pos hn_pos; rwa [div_mul_cancel₀ _ hn_pos.ne'] at hmul
  have hkd_real : (k n : ℝ) < (d n : ℝ) := by
    have hmul := mul_pos hdiff hn_pos
    rw [← sub_div, div_mul_cancel₀ _ hn_pos.ne'] at hmul; linarith
  have hk_ge : 1 ≤ k n := Nat.succ_le_of_lt (Nat.cast_pos.mp hkn_pos)
  have hkd : k n < d n := Nat.cast_lt.mp hkd_real
  exact ⟨hn, hk_ge, hkd, by omega⟩

/-- Under proportional scaling $m(n) / n \to \alpha$, $k_1(n) / n \to \beta_1$, and
$k_2(n) / n \to \beta_2$ with $0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$, eventually
$1 \le n$, $1 \le k_1(n) < m(n)$, and $1 \le k_2(n) < n$ hold simultaneously. -/
theorem eventually_submatrix_bounds_of_tendsto {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ k₁ n ∧ k₁ n < m n ∧ 1 ≤ k₂ n ∧ k₂ n < n := by
  filter_upwards [eventually_channel_bounds_of_tendsto hβ₁ hβ₁α hm hk₁,
    eventually_channel_bounds_of_tendsto hβ₂ hβ₂1 tendsto_natCast_div_self hk₂] with n h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1⟩

/-! ### 2. One-Channel Top-$k$ Gaussian Sum Bounds and Law of Large Numbers -/

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hinner (i : ι) : (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

private lemma integrable_posPart_sub_gaussianReal (ν : ℝ) :
    Integrable (fun z : ℝ ↦ max (z - ν) 0) (gaussianReal 0 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).add (integrable_const |ν|)).mono'
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases max_cases (z - ν) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact abs_sub z ν
  · rw [abs_zero]; positivity

private lemma integral_posPart_sub_gaussianReal (ν : ℝ) :
    ∫ z : ℝ, max (z - ν) 0 ∂(gaussianReal 0 1) = -plainDualIntegral ν := by
  have hpt : (fun z : ℝ ↦ max (z - ν) 0) = fun z : ℝ ↦ -min ((-z) + ν) 0 := by
    ext z; rcases le_total z ν with hle | hge
    · rw [max_eq_right (by linarith), min_eq_right (by linarith), neg_zero]
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have him := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ ↦ -x)
    (f := fun y : ℝ ↦ -min (y + ν) 0) measurable_neg.aemeasurable
    (((continuous_id.add continuous_const).min continuous_const).neg).aestronglyMeasurable
  rw [hmap, integral_neg_min_add_zero_gaussianReal] at him
  rw [hpt]; exact him.symm

private lemma integral_eval_pi_gaussianReal_eq {ι : Type*} [Fintype ι] {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal 0 1)) (i : ι) :
    ∫ x : ι → ℝ, g (x i) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ z : ℝ, g z ∂(gaussianReal 0 1) := by
  have him := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    (φ := Function.eval i) (f := g) (measurable_pi_apply i).aemeasurable
    (by rwa [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq])
  rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq] at him
  exact him.symm

/-- Finite-dimensional Lagrangian expectation upper bound on `submatrixMaxLinear k` under the
$d$-dimensional standard Gaussian product measure for $1 \le k \le d$ and $\nu \in \mathbb{R}$. -/
theorem integral_submatrixMaxLinear_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (ν : ℝ) :
    (∫ h : Fin d → ℝ, submatrixMaxLinear k h ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
      ((d : ℝ) / √(k : ℝ)) * (-plainDualIntegral ν) + ν * √(k : ℝ) := by
  have hint_c (i : Fin d) : Integrable (fun h : Fin d → ℝ ↦ max (h i - ν) 0)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_posPart_sub_gaussianReal ν)
  have hsum_int : Integrable (fun h : Fin d → ℝ ↦ ∑ i : Fin d, max (h i - ν) 0)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := integrable_finsetSum Finset.univ fun i _ ↦ hint_c i
  have hint_rhs : Integrable (fun h : Fin d → ℝ ↦
      (1 / √(k : ℝ)) * (∑ i : Fin d, max (h i - ν) 0) + ν * √(k : ℝ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (hsum_int.const_mul _).add (integrable_const _)
  have hle := integral_mono (integrable_submatrixMaxLinear_pi_gaussianReal d k) hint_rhs
    (fun h ↦ submatrixMaxLinear_le_posPart hk hkd h ν)
  have heval (i : Fin d) :
      ∫ h : Fin d → ℝ, max (h i - ν) 0 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
        -plainDualIntegral ν :=
    (integral_eval_pi_gaussianReal_eq
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable i).trans
      (integral_posPart_sub_gaussianReal ν)
  rw [integral_add (f := fun h : Fin d → ℝ ↦ (1 / √(k : ℝ)) * ∑ i : Fin d, max (h i - ν) 0)
      (g := fun _ ↦ ν * √(k : ℝ)) (hsum_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_c i] at hle
  simp_rw [heval] at hle
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, integral_const] at hle
  simp only [probReal_univ, one_smul] at hle
  exact hle.trans_eq (by ring)

private lemma card_powersetCard_filter_mem {d : ℕ} {S : Finset (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    {i : Fin d} (hi : i ∈ S) :
    ((S.powersetCard k).filter (fun I ↦ i ∈ I)).card = (S.card - 1).choose (k - 1) := by
  rw [Finset.card_bij (s := (S.powersetCard k).filter (fun I ↦ i ∈ I))
    (t := (S.erase i).powersetCard (k - 1)) (fun I _ ↦ I.erase i)
    (fun I hI ↦ by
      rcases Finset.mem_filter.mp hI with ⟨hIS, hiI⟩
      rcases Finset.mem_powersetCard.mp hIS with ⟨hsub, hcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hsub,
        by rw [Finset.card_erase_of_mem hiI, hcard]⟩)
    (fun I₁ hI₁ I₂ hI₂ heq ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hI₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hI₂).2, heq])
    (fun J hJ ↦ by
      rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
      have hiJ : i ∉ J := fun hm ↦ Finset.notMem_erase i S (hJsub hm)
      refine ⟨insert i J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hi (hJsub.trans (Finset.erase_subset i S)), ?_⟩,
        Finset.mem_insert_self i J⟩, Finset.erase_insert hiJ⟩
      rw [Finset.card_insert_of_notMem hiJ, hJcard]; omega),
    Finset.card_powersetCard, Finset.card_erase_of_mem hi]

private lemma sum_powersetCard_sum_eq {d : ℕ} (S : Finset (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    (g : Fin d → ℝ) :
    (∑ I ∈ S.powersetCard k, ∑ i ∈ I, g i) =
      (((S.card - 1).choose (k - 1) : ℕ) : ℝ) * ∑ i ∈ S, g i := by
  have hinner : ∀ I ∈ S.powersetCard k,
      (∑ i ∈ I, g i) = ∑ i ∈ S, if i ∈ I then g i else 0 := fun I hI ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hI).1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_filter_mem hk hi]

private lemma mul_card_le_sup'_powersetCard {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (S : Finset (Fin d)) (hkS : k ≤ S.card) (f : Fin d → ℝ) :
    (k : ℝ) * (∑ i ∈ S, f i) ≤
      (S.card : ℝ) * ((Finset.univ : Finset (Fin d)).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hkd)) (fun I ↦ ∑ i ∈ I, f i) := by
  let P := (Finset.univ : Finset (Fin d)).powersetCard k
  have hne : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hkd)
  let M : ℝ := P.sup' hne (fun I ↦ ∑ i ∈ I, f i)
  let c : ℝ := (((S.card - 1).choose (k - 1) : ℕ) : ℝ)
  let A : ℝ := ((S.card.choose k : ℕ) : ℝ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr (Nat.choose_pos hkS)
  have hones : A * (k : ℝ) = c * (S.card : ℝ) := by
    have h1 := sum_powersetCard_sum_eq S hk (fun _ ↦ (1 : ℝ))
    have hlhs : (∑ I ∈ S.powersetCard k, ∑ _i ∈ I, (1 : ℝ)) = A * (k : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (k : ℝ)) fun I hI ↦ by
          simp [(Finset.mem_powersetCard.mp hI).2],
        Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hlhs, show (∑ _i ∈ S, (1 : ℝ)) = (S.card : ℝ) by simp] at h1
    exact h1
  have hsum_le : c * (∑ i ∈ S, f i) ≤ A * M := by
    rw [← sum_powersetCard_sum_eq S hk f]
    refine (Finset.sum_le_sum (g := fun _ ↦ M) fun I hI ↦
      Finset.le_sup' (fun J : Finset (Fin d) ↦ ∑ i ∈ J, f i)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I,
          (Finset.mem_powersetCard.mp hI).2⟩)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hmul : A * ((k : ℝ) * ∑ i ∈ S, f i) ≤ A * ((S.card : ℝ) * M) :=
    calc A * ((k : ℝ) * ∑ i ∈ S, f i)
        = (A * (k : ℝ)) * ∑ i ∈ S, f i := (mul_assoc _ _ _).symm
      _ = (S.card : ℝ) * (c * ∑ i ∈ S, f i) := by rw [hones]; ring
      _ ≤ (S.card : ℝ) * (A * M) := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg S.card)
      _ = A * ((S.card : ℝ) * M) := by ring
  exact le_of_mul_le_mul_left hmul hA_pos

private lemma subset_avg_lower_bound_submatrixMaxLinear {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (ν : ℝ) (h : Fin d → ℝ)
    (hcard : k ≤ (Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card) :
    let r := (Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card
    (k : ℝ) * ν + ((k : ℝ) / (r : ℝ)) * (∑ i : Fin d, max (h i - ν) 0) ≤
      √(k : ℝ) * submatrixMaxLinear k h := by
  intro r
  let S := Finset.univ.filter (fun i : Fin d ↦ ν < h i)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (hk.trans hcard)
  have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hne : ((Finset.univ : Finset (Fin d)).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hkd)
  have hsup_shift : ((Finset.univ : Finset (Fin d)).powersetCard k).sup' hne
      (fun I ↦ ∑ i ∈ I, (h i - ν)) ≤ √(k : ℝ) * submatrixMaxLinear k h - (k : ℝ) * ν := by
    rw [submatrixMaxLinear_eq_sup'_powersetCard hk hkd h, ← mul_assoc,
      mul_one_div_cancel hsqrt_ne, one_mul]
    refine Finset.sup'_le _ _ fun I hI ↦ ?_
    have heq : (∑ i ∈ I, (h i - ν)) = (∑ i ∈ I, h i) - (k : ℝ) * ν := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, (Finset.mem_powersetCard.mp hI).2,
        nsmul_eq_mul]
    linarith [Finset.le_sup' (fun J : Finset (Fin d) ↦ ∑ i ∈ J, h i) hI]
  have hS_sum : (∑ i ∈ S, (h i - ν)) = ∑ i : Fin d, max (h i - ν) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ν < h i
    · simp only [hi, ↓reduceIte]; exact (max_eq_left (by linarith)).symm
    · simp only [hi, ↓reduceIte]; exact (max_eq_right (by linarith)).symm
  have havg := mul_card_le_sup'_powersetCard hk hkd S hcard (fun i ↦ h i - ν)
  rw [hS_sum] at havg
  have hcomb := havg.trans (mul_le_mul_of_nonneg_left hsup_shift hr_pos.le)
  have hdiv : ((k : ℝ) / (r : ℝ)) * (∑ i : Fin d, max (h i - ν) 0) ≤
      √(k : ℝ) * submatrixMaxLinear k h - (k : ℝ) * ν := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]; linarith
  linarith

private lemma integral_sq_tail_count_sub_le (d : ℕ) (ν : ℝ) :
    ∫ h : Fin d → ℝ,
      (((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) - (d : ℝ) * gaussianQ ν) ^ 2
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ (d : ℝ) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let ψ : ℝ → ℝ := fun z ↦ (Set.Ioi ν).indicator (1 : ℝ → ℝ) z - gaussianQ ν
  have hψ_meas : Measurable ψ :=
    (measurable_const.indicator measurableSet_Ioi).sub measurable_const
  have hψ_abs : ∀ z : ℝ, |ψ z| ≤ 1 := fun z ↦ by
    have hq0 := gaussianQ_pos ν; have hq1 := gaussianQ_lt_one ν; dsimp [ψ]
    by_cases hz : ν < z
    · rw [Set.indicator_of_mem hz, Pi.one_apply, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hz, abs_le]; constructor <;> linarith
  have hψ_int_1d : ∫ z : ℝ, ψ z ∂(gaussianReal 0 1) = 0 := by
    dsimp [ψ]
    have h1 : Integrable ((Set.Ioi ν).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    rw [integral_sub (f := (Set.Ioi ν).indicator 1) (g := fun _ ↦ gaussianQ ν) h1
      (integrable_const _), integral_indicator_one measurableSet_Ioi, integral_const,
      probReal_univ, one_smul, ← gaussianQ_eq_measureReal_Ioi ν, sub_self]
  have hmem (i : Fin d) : MemLp (fun h : Fin d → ℝ ↦ ψ (h i)) 2 μ :=
    MemLp.of_bound (hψ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact hψ_abs (h i))
  have hmean (i : Fin d) : ∫ h : Fin d → ℝ, ψ (h i) ∂μ = 0 :=
    (integral_eval_pi_gaussianReal_eq hψ_meas.aestronglyMeasurable i).trans hψ_int_1d
  have hpair (i j : Fin d) : ∫ h : Fin d → ℝ, ψ (h i) * ψ (h j) ∂μ ≤ if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]
      refine (integral_mono (hmem i).integrable_sq (integrable_const 1) fun h ↦ ?_).trans_eq
        (by simp)
      nlinarith [hψ_abs (h i), abs_nonneg (ψ (h i)), sq_abs (ψ (h i))]
    · simp only [hij, ↓reduceIte]
      have hpi := iIndepFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
        (X := fun _ : Fin d ↦ ψ) (fun _ ↦ hψ_meas.aemeasurable)
      have hcov := (hpi.indepFun hij).covariance_eq_zero (hmem i) (hmem j)
      rw [covariance_eq_sub (hmem i) (hmem j), hmean i, hmean j, zero_mul, sub_zero] at hcov
      exact hcov.le
  have hsum_eq : ∀ h : Fin d → ℝ,
      (((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) - (d : ℝ) * gaussianQ ν) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, ψ (h i) * ψ (h j) := fun h ↦ by
    have hcard_eq :
        ((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) - (d : ℝ) * gaussianQ ν =
          ∑ i : Fin d, ψ (h i) := by
      dsimp [ψ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      congr 1; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ν < h i <;> simp [hi]
    rw [hcard_eq, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsum_eq]
  have hij (i j : Fin d) : Integrable (fun h : Fin d → ℝ ↦ ψ (h i) * ψ (h j)) μ :=
    (hmem i).integrable_mul (hmem j)
  change (∫ h : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, ψ (h i) * ψ (h j) ∂μ) ≤ (d : ℝ)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hij i j]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hij i j]
  exact (Finset.sum_le_sum (g := fun j ↦ if i = j then (1 : ℝ) else 0) fun j _ ↦
    hpair i j).trans_eq (by simp)

private lemma integrable_and_integral_sq_avg_abs_le_one {d : ℕ} (hd : 1 ≤ d) :
    let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    Integrable (fun h : Fin d → ℝ ↦ ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2) μ ∧
      ∫ h : Fin d → ℝ, ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2 ∂μ ≤ 1 := by
  intro μ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmem (i : Fin d) : MemLp (fun h : Fin d → ℝ ↦ h i) 2 μ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i)
  have hint_rhs : Integrable (fun h : Fin d → ℝ ↦ (1 / (d : ℝ)) * ∑ i : Fin d, (h i) ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq).const_mul (1 / (d : ℝ))
  have hpt : ∀ h : Fin d → ℝ,
      ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2 ≤ (1 / (d : ℝ)) * ∑ i : Fin d, (h i) ^ 2 :=
    fun h ↦ by
      rw [mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq Finset.univ (fun i : Fin d ↦ |h i|)
      simp only [Finset.card_fin, sq_abs] at hcs
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hd_pos.ne'])
  have hcont : Continuous (fun h : Fin d → ℝ ↦ ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2) :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_abs.comp (continuous_apply i))).pow 2
  have hint_lhs : Integrable (fun h : Fin d → ℝ ↦ ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2) μ :=
    hint_rhs.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt h)
  refine ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq]
  have hsq_coord (i : Fin d) : ∫ h : Fin d → ℝ, (h i) ^ 2 ∂μ = 1 := by
    simpa using (integral_eval_pi_gaussianReal_eq (continuous_pow 2).aestronglyMeasurable i).trans
      (TauCeti.Probability.integral_sq_gaussianReal 0 1)
  simp_rw [hsq_coord]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd_pos.ne']

private lemma gaussianQ_plainOptNu₁ {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    gaussianQ (plainOptNu₁ α β) = β / α := by
  have hα : 0 < α := hβ.trans hβα
  rw [show plainOptNu₁ α β = plainOptNu₂ (β / α) by rw [plainOptNu₁_def, plainOptNu₂_def,
    mul_div_assoc]]
  exact gaussianQ_plainOptNu₂ ⟨div_pos hβ hα, (div_lt_one hα).mpr hβα⟩

private lemma pointwise_lower_bound_top_k {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (ν q' η : ℝ) (hq' : 0 < q') (hη : 0 < η) (h : Fin d → ℝ) :
    let E : Set (Fin d → ℝ) :=
      {x | (k : ℝ) ≤ ((Finset.univ.filter (fun i : Fin d ↦ ν < x i)).card : ℝ) ∧
        ((Finset.univ.filter (fun i : Fin d ↦ ν < x i)).card : ℝ) ≤ q' * (d : ℝ)}
    let C₁ : ℝ := 1 + 1 / q'
    let C₀ : ℝ := |ν| * C₁
    (((k : ℝ) / (d : ℝ)) * ν +
      ((k : ℝ) / (q' * (d : ℝ))) * ((1 / (d : ℝ)) * ∑ i : Fin d, max (h i - ν) 0)) -
      (C₀ + C₁ / (2 * η)) * Eᶜ.indicator 1 h -
      (C₁ * (η / 2)) * ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2 ≤
      (1 / (d : ℝ)) * √(k : ℝ) * submatrixMaxLinear k h := by
  intro E C₁ C₀
  let R : ℝ := ((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hk.trans hkd)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hh : h ∈ E
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hh), mul_zero, sub_zero]
    have hsub := subset_avg_lower_bound_submatrixMaxLinear hk hkd ν h (Nat.cast_le.mp hh.1)
    have hfrac : (k : ℝ) / (q' * (d : ℝ)) ≤ (k : ℝ) / R :=
      div_le_div_of_nonneg_left hk_pos.le (hk_pos.trans_le hh.1) hh.2
    have h1 := (add_le_add_right (mul_le_mul_of_nonneg_right hfrac
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)) ((k : ℝ) * ν)).trans hsub
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hd_pos.le)
    have hU_le : ((k : ℝ) / (d : ℝ)) * ν +
        ((k : ℝ) / (q' * (d : ℝ))) * ((1 / (d : ℝ)) * ∑ i : Fin d, max (h i - ν) 0) ≤
        (1 / (d : ℝ)) * √(k : ℝ) * submatrixMaxLinear k h :=
      calc ((k : ℝ) / (d : ℝ)) * ν +
            ((k : ℝ) / (q' * (d : ℝ))) * ((1 / (d : ℝ)) * ∑ i : Fin d, max (h i - ν) 0)
          = (1 / (d : ℝ)) * ((k : ℝ) * ν + ((k : ℝ) / (q' * (d : ℝ))) *
              (∑ i : Fin d, max (h i - ν) 0)) := by ring
        _ ≤ (1 / (d : ℝ)) * (√(k : ℝ) * submatrixMaxLinear k h) := h2
        _ = (1 / (d : ℝ)) * √(k : ℝ) * submatrixMaxLinear k h := by ring
    have hnn : 0 ≤ (C₁ * (η / 2)) * ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2 := by positivity
    linarith
  · rw [Set.indicator_of_mem hh, Pi.one_apply, mul_one]
    let W : ℝ := (1 / (d : ℝ)) * ∑ i : Fin d, |h i|
    have habs_Y : -W ≤ (1 / (d : ℝ)) * √(k : ℝ) * submatrixMaxLinear k h := by
      have hm := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_submatrixMaxLinear_le k h))
        (mul_nonneg (one_div_nonneg.mpr hd_pos.le) (Real.sqrt_nonneg (k : ℝ)))
      have hsk_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      exact (show -W = (1 / (d : ℝ) * √(k : ℝ)) * -((1 / √(k : ℝ)) * ∑ i : Fin d, |h i|) by
        dsimp [W]; field_simp [hsk_ne]).trans_le hm
    have hk_le_d : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr hkd)
    have hpos_le : (1 / (d : ℝ)) * (∑ i : Fin d, max (h i - ν) 0) ≤ W + |ν| := by
      have hterm : ∀ i : Fin d, max (h i - ν) 0 ≤ |h i| + |ν| := fun i ↦ by
        rcases max_cases (h i - ν) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · exact (le_abs_self _).trans (abs_sub _ _)
        · positivity
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add]
      dsimp [W]; field_simp [hd_pos.ne']
    have h1 : ((k : ℝ) / (d : ℝ)) * ν ≤ |ν| :=
      (mul_le_mul_of_nonneg_left (le_abs_self ν) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hk_le_d (abs_nonneg ν)).trans_eq (one_mul |ν|))
    have hkd_q : (k : ℝ) / (q' * (d : ℝ)) ≤ 1 / q' := by
      rw [show (k : ℝ) / (q' * (d : ℝ)) = (1 / q') * ((k : ℝ) / (d : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hk_le_d (by positivity : (0 : ℝ) ≤ 1 / q')).trans_eq
        (mul_one _)
    have h2 : ((k : ℝ) / (q' * (d : ℝ))) *
        ((1 / (d : ℝ)) * ∑ i : Fin d, max (h i - ν) 0) ≤ (1 / q') * (W + |ν|) :=
      mul_le_mul hkd_q hpos_le (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)) (by positivity)
    have hamgm : C₁ * W ≤ C₁ / (2 * η) + (C₁ * (η / 2)) * W ^ 2 := by
      have hsq : 0 ≤ C₁ * ((1 - η * W) ^ 2 / (2 * η)) := by positivity
      have heq : C₁ / (2 * η) + (C₁ * (η / 2)) * W ^ 2 - C₁ * W =
          C₁ * ((1 - η * W) ^ 2 / (2 * η)) := by field_simp [hη.ne']; ring
      linarith
    change _ - _ - (C₁ * (η / 2)) * W ^ 2 ≤ _
    dsimp [C₀, C₁] at h1 h2 hamgm ⊢; linarith

private lemma integral_scaled_submatrixMaxLinear_ge {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {ν q' δ η : ℝ} (hq' : 0 < q') (hδ : 0 < δ) (hη : 0 < η)
    (hkd_le : (k : ℝ) / (d : ℝ) ≤ gaussianQ ν - δ)
    (hqd'_le : gaussianQ ν + δ ≤ q') :
    ((k : ℝ) / (d : ℝ)) * ν + ((k : ℝ) / (q' * (d : ℝ))) * (-plainDualIntegral ν) -
      (|ν| * (1 + 1 / q') + (1 + 1 / q') / (2 * η)) * (1 / (δ ^ 2 * (d : ℝ))) -
      (1 + 1 / q') * (η / 2) ≤
      (1 / (d : ℝ)) * √(k : ℝ) *
        ∫ h : Fin d → ℝ, submatrixMaxLinear k h ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hd_ge : 1 ≤ d := hk.trans hkd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_ge
  have hR_meas : Measurable (fun h : Fin d → ℝ ↦
      ((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ)) := by
    have hR_eq : (fun h : Fin d → ℝ ↦
        ((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ)) =
        fun h ↦ ∑ i : Fin d, (Set.Ioi ν).indicator (1 : ℝ → ℝ) (h i) := by
      ext h; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : ν < h i <;> simp [hi]
    rw [hR_eq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i)
  let E : Set (Fin d → ℝ) :=
    {x | (k : ℝ) ≤ ((Finset.univ.filter (fun i : Fin d ↦ ν < x i)).card : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin d ↦ ν < x i)).card : ℝ) ≤ q' * (d : ℝ)}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const hR_meas).inter (measurableSet_le hR_meas measurable_const)
  have hint_ind : Integrable (Eᶜ.indicator (1 : (Fin d → ℝ) → ℝ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator hE_meas.compl
  have hp_le : (∫ h : Fin d → ℝ, Eᶜ.indicator 1 h ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
      1 / (δ ^ 2 * (d : ℝ)) := by
    have hcheb : ∀ h : Fin d → ℝ,
        (δ * (d : ℝ)) ^ 2 * Eᶜ.indicator (1 : (Fin d → ℝ) → ℝ) h ≤
          (((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) -
            (d : ℝ) * gaussianQ ν) ^ 2 := fun h ↦ by
      by_cases hh : h ∈ E
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hh), mul_zero]; positivity
      · rw [Set.indicator_of_mem hh, Pi.one_apply, mul_one]
        have hbig : δ * (d : ℝ) ≤
            |((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) -
              (d : ℝ) * gaussianQ ν| := by
          by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; apply hh
          exact ⟨by linarith [(div_le_iff₀ hd_pos).mp hkd_le],
            by linarith [mul_le_mul_of_nonneg_right hqd'_le hd_pos.le]⟩
        nlinarith [sq_abs (((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) -
          (d : ℝ) * gaussianQ ν), mul_pos hδ hd_pos]
    have hint_sq : Integrable (fun h : Fin d → ℝ ↦
        (((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) -
          (d : ℝ) * gaussianQ ν) ^ 2) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
      refine MemLp.integrable_sq (MemLp.of_bound
        (hR_meas.sub measurable_const).aestronglyMeasurable
        ((d : ℝ) + (d : ℝ) * |gaussianQ ν|) (ae_of_all _ fun h ↦ ?_))
      rw [Real.norm_eq_abs]
      have hRd : ((Finset.univ.filter (fun i : Fin d ↦ ν < h i)).card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
      exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
        (by rw [abs_mul, abs_of_pos hd_pos]))
    have hmono := (integral_mono (hint_ind.const_mul _) hint_sq hcheb).trans
      (integral_sq_tail_count_sub_le d ν)
    rw [integral_const_mul] at hmono
    rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hδ) hd_pos)]
    have hmul := mul_le_mul_of_nonneg_right hmono hd_pos.le
    nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hd_pos)]
  obtain ⟨hint_Wsq, hW_le⟩ := integrable_and_integral_sq_avg_abs_le_one hd_ge
  have hint_pos (i : Fin d) : Integrable (fun h : Fin d → ℝ ↦ max (h i - ν) 0)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_posPart_sub_gaussianReal ν)
  have hint_sum_pos : Integrable (fun h : Fin d → ℝ ↦ ∑ i : Fin d, max (h i - ν) 0)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_pos i
  let cU : ℝ := ((k : ℝ) / (q' * (d : ℝ))) * (1 / (d : ℝ))
  let cE : ℝ := |ν| * (1 + 1 / q') + (1 + 1 / q') / (2 * η)
  let cW : ℝ := (1 + 1 / q') * (η / 2)
  have hint_U : Integrable (fun h : Fin d → ℝ ↦
      ((k : ℝ) / (d : ℝ)) * ν + cU * ∑ i : Fin d, max (h i - ν) 0)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (integrable_const _).add (hint_sum_pos.const_mul cU)
  have hint_U_sub : Integrable (fun h : Fin d → ℝ ↦
      (((k : ℝ) / (d : ℝ)) * ν + cU * ∑ i : Fin d, max (h i - ν) 0) - cE * Eᶜ.indicator 1 h)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    hint_U.sub (hint_ind.const_mul cE)
  have hint_lhs : Integrable (fun h : Fin d → ℝ ↦
      (((k : ℝ) / (d : ℝ)) * ν + cU * ∑ i : Fin d, max (h i - ν) 0) - cE * Eᶜ.indicator 1 h -
        cW * ((1 / (d : ℝ)) * ∑ i : Fin d, |h i|) ^ 2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    hint_U_sub.sub (hint_Wsq.const_mul cW)
  have hmono := integral_mono hint_lhs
    ((integrable_submatrixMaxLinear_pi_gaussianReal d k).const_mul ((1 / (d : ℝ)) * √(k : ℝ)))
    (fun h ↦ by
      have hp := pointwise_lower_bound_top_k hk hkd ν q' η hq' hη h
      dsimp only [cU, cE, cW]
      simpa only [mul_assoc] using hp)
  rw [integral_const_mul,
    integral_sub hint_U_sub (hint_Wsq.const_mul cW),
    integral_sub hint_U (hint_ind.const_mul cE),
    integral_add (integrable_const _) (hint_sum_pos.const_mul cU),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_pos i] at hmono
  have heval (i : Fin d) :
      ∫ h : Fin d → ℝ, max (h i - ν) 0 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
        -plainDualIntegral ν :=
    (integral_eval_pi_gaussianReal_eq
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable i).trans
      (integral_posPart_sub_gaussianReal ν)
  simp_rw [heval] at hmono
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hmono
  have hcU_eq : cU * ((d : ℝ) * -plainDualIntegral ν) =
      ((k : ℝ) / (q' * (d : ℝ))) * (-plainDualIntegral ν) := by
    dsimp [cU]; field_simp [hd_pos.ne']
  rw [hcU_eq] at hmono
  have h1 := mul_le_mul_of_nonneg_left hp_le (show 0 ≤ cE by dsimp [cE]; positivity)
  have h2 := mul_le_mul_of_nonneg_left hW_le (show 0 ≤ cW by dsimp [cW]; positivity)
  dsimp [cE, cW] at hmono h1 h2; linarith

private lemma tendsto_scaled_top_k_gaussian_sum {d k : ℕ → ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ (1 / (d n : ℝ)) * √(k n : ℝ) *
      ∫ h : Fin (d n) → ℝ, submatrixMaxLinear (k n) h
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
      atTop (𝓝 (Real.exp (-(plainOptNu₁ α β) ^ 2 / 2) / √(2 * Real.pi))) := by
  have hα : 0 < α := hβ.trans hβα
  let L : ℝ := Real.exp (-(plainOptNu₁ α β) ^ 2 / 2) / √(2 * Real.pi)
  have hkd_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (d n : ℝ)) atTop (𝓝 (β / α)) :=
    (hk.div hd hα.ne').congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr hn).ne' (k n : ℝ) (d n : ℝ))
  have hd_top : Tendsto (fun n : ℕ ↦ (d n : ℝ)) atTop atTop :=
    (Tendsto.pos_mul_atTop hα hd tendsto_natCast_atTop_atTop).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne')
  have hbounds := eventually_channel_bounds_of_tendsto hβ hβα hd hk
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let ν₀ := plainOptNu₁ α β
    let g : ℝ → ℝ := fun ν ↦
      (β / α) * ν + ((β / α) / (2 * gaussianQ ν - β / α)) * (-plainDualIntegral ν)
    have hq₀ : gaussianQ ν₀ = β / α := gaussianQ_plainOptNu₁ hβ hβα
    have hden₀ : 2 * gaussianQ ν₀ - β / α ≠ 0 := by rw [hq₀]; linarith [div_pos hβ hα]
    have hg₀ : g ν₀ = L := by
      dsimp [g]; rw [hq₀, show 2 * (β / α) - β / α = β / α by ring,
        div_self (div_pos hβ hα).ne', one_mul, plainDualIntegral_plainOptNu₁ hβ hβα]
      dsimp [L, ν₀]; ring
    have hc_int : Continuous plainDualIntegral :=
      Differentiable.continuous fun x ↦ (hasDerivAt_plainDualIntegral x).differentiableAt
    have hg_cont : ContinuousAt g ν₀ :=
      ((continuous_const.mul continuous_id).continuousAt).add
        ((continuousAt_const.div ((continuous_const.mul continuous_gaussianQ).sub
          continuous_const).continuousAt hden₀).mul hc_int.neg.continuousAt)
    have hgap : 0 < L - a := sub_pos.mpr ha
    rcases Metric.eventually_nhds_iff.mp
        (hg_cont.eventually (eventually_gt_nhds (by linarith : a + 2 * (L - a) / 3 < g ν₀)))
      with ⟨r, hr_pos, hr_spec⟩
    let ν : ℝ := ν₀ - r / 2
    have hg_ν : a + 2 * (L - a) / 3 < g ν :=
      hr_spec (by rw [Real.dist_eq]; dsimp [ν]; rw [abs_of_neg (by linarith)]; linarith)
    let q : ℝ := gaussianQ ν
    have hq_gt : β / α < q := hq₀ ▸ strictAnti_gaussianQ (by dsimp [ν]; linarith)
    let q' : ℝ := 2 * q - β / α
    have hq'_pos : 0 < q' := by dsimp [q']; linarith [div_pos hβ hα]
    let δ : ℝ := (q - β / α) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let C₁ : ℝ := 1 + 1 / q'
    let η : ℝ := (L - a) / (3 * (C₁ + 1))
    have hη_pos : 0 < η := by positivity
    have hη_small : C₁ * (η / 2) < (L - a) / 3 := by
      have hdiv : C₁ / (C₁ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have heq : C₁ * (η / 2) = ((L - a) / 6) * (C₁ / (C₁ + 1)) := by
        dsimp [η]; field_simp [show C₁ + 1 ≠ 0 by positivity]; ring
      rw [heq]; nlinarith
    have hp_lim : Tendsto (fun n : ℕ ↦ 1 / (δ ^ 2 * (d n : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (hd_top.const_mul_atTop (sq_pos_of_pos hδ_pos))
    let lb_seq : ℕ → ℝ := fun n ↦
      ((k n : ℝ) / (d n : ℝ)) * ν + ((k n : ℝ) / (q' * (d n : ℝ))) * (-plainDualIntegral ν) -
        (|ν| * C₁ + C₁ / (2 * η)) * (1 / (δ ^ 2 * (d n : ℝ))) - C₁ * (η / 2)
    have hlb_lim : Tendsto lb_seq atTop (𝓝 (g ν - C₁ * (η / 2))) := by
      have h2 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (q' * (d n : ℝ))) atTop (𝓝 ((β / α) / q')) := by
        simpa [div_div, mul_comm q'] using hkd_lim.div_const q'
      simpa [lb_seq, g, q', q] using
        (((hkd_lim.mul_const ν).add (h2.mul_const (-plainDualIntegral ν))).sub
          (hp_lim.const_mul (|ν| * C₁ + C₁ / (2 * η)))).sub_const (C₁ * (η / 2))
    filter_upwards [hbounds, hkd_lim.eventually (eventually_le_nhds (by dsimp [δ]; linarith :
      β / α < q - δ)), hlb_lim.eventually (eventually_gt_nhds (by linarith :
        a < g ν - C₁ * (η / 2)))] with n ⟨_, hk_ge, hkd_lt, _⟩ hkd_le hlb_gt
    exact hlb_gt.trans_le (integral_scaled_submatrixMaxLinear_ge hk_ge hkd_lt.le hq'_pos hδ_pos
      hη_pos hkd_le (by dsimp [q, δ, q']; linarith))
  · let ν₀ := plainOptNu₁ α β
    have hub_lim : Tendsto (fun n : ℕ ↦ -plainDualIntegral ν₀ + ((k n : ℝ) / (d n : ℝ)) * ν₀)
        atTop (𝓝 L) := by
      have h := (hkd_lim.mul_const ν₀).const_add (-plainDualIntegral ν₀)
      rwa [show -plainDualIntegral ν₀ + (β / α) * ν₀ = L by
        rw [plainDualIntegral_plainOptNu₁ hβ hβα]; dsimp [L, ν₀]; ring] at h
    filter_upwards [hbounds, hub_lim.eventually (eventually_lt_nhds hb)] with n
      ⟨_, hk_ge, hkd_lt, hd_ge⟩ hub_lt
    have hd_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr hd_ge
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_ge
    have hsqrt_ne : √(k n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hle := mul_le_mul_of_nonneg_left (integral_submatrixMaxLinear_le hk_ge hkd_lt.le ν₀)
      (mul_nonneg (one_div_nonneg.mpr hd_pos.le) (Real.sqrt_nonneg (k n : ℝ)))
    have hrhs : (1 / (d n : ℝ)) * √(k n : ℝ) *
        (((d n : ℝ) / √(k n : ℝ)) * (-plainDualIntegral ν₀) + ν₀ * √(k n : ℝ)) =
        -plainDualIntegral ν₀ + ((k n : ℝ) / (d n : ℝ)) * ν₀ := by
      calc (1 / (d n : ℝ)) * √(k n : ℝ) *
            (((d n : ℝ) / √(k n : ℝ)) * (-plainDualIntegral ν₀) + ν₀ * √(k n : ℝ))
          = (1 / (d n : ℝ)) * ((d n : ℝ) * (-plainDualIntegral ν₀) + ν₀ * (√(k n : ℝ) ^ 2)) := by
            field_simp [hsqrt_ne]
        _ = -plainDualIntegral ν₀ + ((k n : ℝ) / (d n : ℝ)) * ν₀ := by
            rw [Real.sq_sqrt hk_pos.le]; field_simp [hd_pos.ne']
    exact (hle.trans_eq hrhs).trans_lt hub_lt

/-- Proportional-regime limit of the normalized top-$k$ standard Gaussian linear functional
$k(n)^{-1/2}\,\mathbb{E}[\mathrm{submatrixMaxLinear}\,k(n)\,h]$ when $d(n) / n \to \alpha$ and
$k(n) / n \to \beta$ with $0 < \beta < \alpha$. -/
theorem tendsto_inv_sqrt_card_mul_integral_submatrixMaxLinear {d k : ℕ → ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ (1 / √(k n : ℝ)) *
      ∫ h : Fin (d n) → ℝ, submatrixMaxLinear (k n) h
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
      atTop (𝓝 ((α / β) * (Real.exp (-(plainOptNu₁ α β) ^ 2 / 2) / √(2 * Real.pi)))) := by
  have hdk : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (k n : ℝ)) atTop (𝓝 (α / β)) :=
    (hd.div hk hβ.ne').congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr hn).ne' (d n : ℝ) (k n : ℝ))
  refine (hdk.mul (tendsto_scaled_top_k_gaussian_sum hβ hβα hd hk)).congr' ?_
  filter_upwards [eventually_channel_bounds_of_tendsto hβ hβα hd hk] with n ⟨_, hk_ge, _, hd_ge⟩
  have hd_ne : (d n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_ge).ne'
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_ge
  have hsqrt_ne : √(k n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hscale : ((d n : ℝ) / (k n : ℝ)) * ((1 / (d n : ℝ)) * √(k n : ℝ)) = 1 / √(k n : ℝ) := by
    field_simp [hd_ne, hk_pos.ne', hsqrt_ne]; exact Real.sq_sqrt hk_pos.le
  simp only [← mul_assoc, hscale]

/-- Proportional-regime limit of $n^{-1/2}\,\mathbb{E}[\mathrm{submatrixMaxLinear}\,k(n)\,h]$ when
$d(n) / n \to \alpha$ and $k(n) / n \to \beta$ with $0 < \beta < \alpha$. -/
theorem tendsto_one_div_sqrt_mul_integral_submatrixMaxLinear {d k : ℕ → ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ (1 / √(n : ℝ)) *
      ∫ h : Fin (d n) → ℝ, submatrixMaxLinear (k n) h
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
      atTop (𝓝 ((α / √β) *
        (Real.exp (-(Real.erfInv (1 - 2 * β / α)) ^ 2) / √(2 * Real.pi)))) := by
  have hlim := hk.sqrt.mul (tendsto_inv_sqrt_card_mul_integral_submatrixMaxLinear hβ hβα hd hk)
  have hval : √β * ((α / β) * (Real.exp (-(plainOptNu₁ α β) ^ 2 / 2) / √(2 * Real.pi))) =
      (α / √β) * (Real.exp (-(Real.erfInv (1 - 2 * β / α)) ^ 2) / √(2 * Real.pi)) := by
    rw [show -(plainOptNu₁ α β) ^ 2 / 2 = -(Real.erfInv (1 - 2 * β / α)) ^ 2 by
      rw [plainOptNu₁_def, mul_pow, Real.sq_sqrt zero_le_two]; ring, ← mul_assoc]
    congr 1; have hsb_ne : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    field_simp [hβ.ne', hsb_ne]; rw [Real.sq_sqrt hβ.le]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_channel_bounds_of_tendsto hβ hβα hd hk] with n ⟨hn, hk_ge, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_ge
  have hsk_ne : √(k n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [Real.sqrt_div hk_pos.le, ← mul_assoc]; congr 1; field_simp [hsk_ne, hsn_ne]

/-! ### 3. Proportional-Regime Plain Random Dual Limit and Primal Upper Bounds -/

/-- Finite-dimensional Lagrangian upper bound on `expectedPlainRandomDual m n k₁ k₂` for
$1 \le k_1 \le m$, $1 \le k_2 \le n$, and any scalar thresholds $\nu_1, \nu_2 \in \mathbb{R}$. -/
theorem expectedPlainRandomDual_le {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) (ν₁ ν₂ : ℝ) :
    expectedPlainRandomDual m n k₁ k₂ ≤
      (1 / √((k₁ : ℝ) * (k₂ : ℝ))) *
        ((((m : ℝ) / √(k₁ : ℝ)) * (-plainDualIntegral ν₁) + ν₁ * √(k₁ : ℝ)) +
          (((n : ℝ) / √(k₂ : ℝ)) * (-plainDualIntegral ν₂) + ν₂ * √(k₂ : ℝ))) := by
  rw [expectedPlainRandomDual_eq_add hk₁ hk₁m hk₂ hk₂n]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (integral_submatrixMaxLinear_le hk₁ hk₁m ν₁)
      (integral_submatrixMaxLinear_le hk₂ hk₂n ν₂)) (by positivity)

/-- Exact high-dimensional limit of the scaled expected plain random dual
$\sqrt{n}\,\mathbb{E}[L] \to \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$ in the proportional
regime $m(n) / n \to \alpha$, $k_1(n) / n \to \beta_1$, $k_2(n) / n \to \beta_2$ with
$0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$. -/
theorem tendsto_sqrt_mul_expectedPlainRandomDual {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 (plainRdtBound α β₁ β₂)) := by
  have h1 := tendsto_one_div_sqrt_mul_integral_submatrixMaxLinear hβ₁ hβ₁α hm hk₁
  have h2 := tendsto_one_div_sqrt_mul_integral_submatrixMaxLinear hβ₂ hβ₂1
    tendsto_natCast_div_self hk₂
  rw [div_one] at h2
  have hpref : Tendsto (fun n : ℕ ↦ 1 / √(((k₁ n : ℝ) / (n : ℝ)) * ((k₂ n : ℝ) / (n : ℝ))))
      atTop (𝓝 (1 / √(β₁ * β₂))) :=
    tendsto_const_nhds.div (hk₁.mul hk₂).sqrt (Real.sqrt_pos.mpr (mul_pos hβ₁ hβ₂)).ne'
  rw [plainRdtBound_def]
  refine (hpref.mul (h1.add h2)).congr' ?_
  filter_upwards [eventually_submatrix_bounds_of_tendsto hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂]
    with n ⟨hn, hk₁_ge, hk₁m, hk₂_ge, hk₂n⟩
  rw [expectedPlainRandomDual_eq_add hk₁_ge hk₁m.le hk₂_ge hk₂n.le]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k₁ n : ℝ) * (k₂ n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hk₁_ge) (Nat.cast_pos.mpr hk₂_ge)
  have hsn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsk_ne : √((k₁ n : ℝ) * (k₂ n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsq : √(((k₁ n : ℝ) / (n : ℝ)) * ((k₂ n : ℝ) / (n : ℝ))) =
      √((k₁ n : ℝ) * (k₂ n : ℝ)) / (n : ℝ) := by
    rw [show ((k₁ n : ℝ) / (n : ℝ)) * ((k₂ n : ℝ) / (n : ℝ)) =
      ((k₁ n : ℝ) * (k₂ n : ℝ)) / (n : ℝ) ^ 2 by ring, Real.sqrt_div hk_pos.le,
      Real.sqrt_sq hn_pos.le]
  rw [hsq, ← mul_add]
  change (1 / (√((k₁ n : ℝ) * (k₂ n : ℝ)) / (n : ℝ))) * ((1 / √(n : ℝ)) * _) =
    √(n : ℝ) * ((1 / √((k₁ n : ℝ) * (k₂ n : ℝ))) * _)
  field_simp [hn_pos.ne', hsn_ne, hsk_ne]; rw [Real.sq_sqrt hn_pos.le]

/-- Variational scalar-infimum limit formula for the scaled expected plain random dual:
$\sqrt{n}\,\mathbb{E}[L] \to (\beta_1 \beta_2)^{-1/2} \inf_{\nu_1, \nu_2} \omega(\nu_1, \nu_2)$.
-/
theorem tendsto_sqrt_mul_expectedPlainRandomDual_sInf {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 ((1 / √(β₁ * β₂)) *
        sInf (Set.range fun p : ℝ × ℝ ↦ plainDualOmega α β₁ β₂ p.1 p.2))) := by
  rw [mul_sInf_range_plainDualOmega hβ₁ hβ₁α hβ₂ hβ₂1]
  exact tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂

/-- General probability-space limit of the scaled expected plain random dual for any sequence of
probability spaces $(\Omega'_n, P'_n)$ carrying mutually independent standard normal vectors
$h_n \in \mathbb{R}^{m(n)}$ and $g_n \in \mathbb{R}^n$. -/
theorem tendsto_sqrt_mul_integral_plainRandomDual
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)] {P' : ∀ n, Measure (Ω' n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    {h : ∀ n, Ω' n → Fin (m n) → ℝ} {g : ∀ n, Ω' n → Fin n → ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hhg_indep : ∀ n, iIndepFun (Sum.elim (fun i ω' ↦ h n ω' i) (fun j ω' ↦ g n ω' j)) (P' n))
    (hh_std : ∀ n (i : Fin (m n)), (P' n).map (fun ω' ↦ h n ω' i) = gaussianReal 0 1)
    (hg_std : ∀ n (j : Fin n), (P' n).map (fun ω' ↦ g n ω' j) = gaussianReal 0 1) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω', plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') ∂(P' n))
      atTop (𝓝 (plainRdtBound α β₁ β₂)) := by
  simp_rw [fun n ↦ integral_plainRandomDual_eq_expectedPlainRandomDual (k₁ n) (k₂ n)
    (hhg_indep n) (hh_std n) (hg_std n)]
  exact tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂

/-- Eventual upper boundedness of $\sqrt{n}\,\mathbb{E}[\xi_n]$ in the proportional regime. -/
theorem isBoundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n)) := by
  refine ⟨plainRdtBound α β₁ β₂ + 1, eventually_map.mpr ?_⟩
  have hlim := tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
  filter_upwards [hlim.eventually (eventually_le_nhds (lt_add_one _))] with n hn
  exact (mul_le_mul_of_nonneg_left
    (expectedMaxAvgSubmatrix_le_expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
    (Real.sqrt_nonneg (n : ℝ))).trans hn

/-- Coboundedness under `(· ≤ ·)` of $\sqrt{n}\,\mathbb{E}[\xi_n]$ from nonnegativity. -/
theorem isCoboundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix (m k₁ k₂ : ℕ → ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun n ↦
    mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (expectedMaxAvgSubmatrix_nonneg (m n) n (k₁ n) (k₂ n)))

/-- Asymptotic plain RDT upper bound on the limit superior of the scaled expected largest average
submatrix: $\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le
\mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$. -/
theorem limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n)) atTop ≤
      plainRdtBound α β₁ β₂ := by
  have hlim := tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup
    (Filter.Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (expectedMaxAvgSubmatrix_le_expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
      (Real.sqrt_nonneg (n : ℝ)))
    (isCoboundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix m k₁ k₂) hlim.isBoundedUnder_le

/-- Whenever $\sqrt{n}\,\mathbb{E}[\xi_n]$ converges to $L$ in the proportional regime,
$L \le \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$. -/
theorem tendsto_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound {m k₁ k₂ : ℕ → ℕ}
    {α β₁ β₂ L : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hL : Tendsto (fun n : ℕ ↦ √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 L)) :
    L ≤ plainRdtBound α β₁ β₂ :=
  le_of_tendsto_of_tendsto hL
    (tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂)
    (Filter.Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (expectedMaxAvgSubmatrix_le_expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
      (Real.sqrt_nonneg (n : ℝ)))

/-- General probability-space plain RDT `limsup` upper bound on $\sqrt{n}\,\int \xi_n\,dP_n$ for
sequences of standard Gaussian random matrices. -/
theorem limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
      plainRdtBound α β₁ β₂ := by
  simp_rw [fun n ↦ integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix (k₁ n) (k₂ n)
    (hA_indep n) (hA_std n)]
  exact limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂

/-- General probability-space plain RDT limit upper bound whenever $\sqrt{n}\,\int \xi_n\,dP_n$
converges to $L$. -/
theorem tendsto_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ L : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    (hL : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n))
      atTop (𝓝 L)) :
    L ≤ plainRdtBound α β₁ β₂ := by
  simp_rw [fun n ↦ integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix (k₁ n) (k₂ n)
    (hA_indep n) (hA_std n)] at hL
  exact tendsto_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂ hL

/-- Square-matrix plain RDT asymptotic upper bound ($\alpha = 1$, $\beta_1 = \beta_2 = \beta \in
(0, 1)$): $\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le
\mathrm{plainRdtSquareBound}\,\beta$. -/
theorem limsup_sqrt_mul_expectedMaxAvgSubmatrix_square_le {k : ℕ → ℕ} {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * expectedMaxAvgSubmatrix n n (k n) (k n)) atTop ≤
      plainRdtSquareBound β := by
  rw [← plainRdtBound_one_self hβ]
  exact limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_plainRdtBound hβ hβ1 hβ hβ1
    tendsto_natCast_div_self hk hk

/-- General probability-space square-matrix plain RDT `limsup` upper bound. -/
theorem limsup_sqrt_mul_integral_maxAvgSubmatrix_square_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {k : ℕ → ℕ} {β : ℝ} {A : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k n) (k n) (A n ω) ∂(P n)) atTop ≤
      plainRdtSquareBound β := by
  simp_rw [fun n ↦ integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix (k n) (k n)
    (hA_indep n) (hA_std n)]
  exact limsup_sqrt_mul_expectedMaxAvgSubmatrix_square_le hβ hβ1 hk

/-! ### 4. Euclidean Lipschitz Continuity and Gaussian Concentration of $\xi$ and $L$ -/

private lemma abs_sup'_sub_sup'_le {α : Type*} (S : Finset α) (hne : S.Nonempty)
    (f g : α → ℝ) {C : ℝ} (hC : ∀ a ∈ S, |f a - g a| ≤ C) :
    |S.sup' hne f - S.sup' hne g| ≤ C :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (Finset.sup'_le _ _ fun a ha ↦ by
      linarith [(abs_sub_le_iff.mp (hC a ha)).1, Finset.le_sup' g ha]),
     sub_le_iff_le_add'.mpr (Finset.sup'_le _ _ fun a ha ↦ by
      linarith [(abs_sub_le_iff.mp (hC a ha)).2, Finset.le_sup' f ha])⟩

/-- `submatrixMaxLinear k` is $1$-Lipschitz with respect to the Euclidean $\ell_2$ norm on
$\mathbb{R}^d$ for all $d, k \in \mathbb{N}$. -/
theorem lipschitzWith_submatrixMaxLinear (d k : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ submatrixMaxLinear k x.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  by_cases hk : 1 ≤ k ∧ k ≤ d
  · rw [submatrixMaxLinear_eq_sup'_powersetCard hk.1 hk.2 x.ofLp,
      submatrixMaxLinear_eq_sup'_powersetCard hk.1 hk.2 y.ofLp, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ))]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
    have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsup : |((Finset.univ : Finset (Fin d)).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hk.2)) (fun S ↦ ∑ i ∈ S, x.ofLp i) -
      ((Finset.univ : Finset (Fin d)).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hk.2)) (fun S ↦ ∑ i ∈ S, y.ofLp i)| ≤
        √(k : ℝ) * ‖x - y‖ := by
      refine abs_sup'_sub_sup'_le _ _ _ _ fun S hS ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      calc (∑ i ∈ S, (x.ofLp i - y.ofLp i)) ^ 2
          ≤ (S.card : ℝ) * ∑ i ∈ S, (x.ofLp i - y.ofLp i) ^ 2 := sq_sum_le_card_mul_sum_sq S _
        _ ≤ (k : ℝ) * ∑ i : Fin d, ((x - y) i) ^ 2 := by
            rw [(Finset.mem_powersetCard.mp hS).2]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hk_pos.le
        _ = (√(k : ℝ) * ‖x - y‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hk_pos.le, EuclideanSpace.real_norm_sq_eq]
    exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (by field_simp [hsqrt_ne])
  · have hempty : submatrixUnitSphere d k = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
      by_cases hk0 : k = 0
      · subst hk0; have hz' := mem_submatrixUnitSphere_iff.mp hz
        have hz0 : z = 0 := by ext i; rcases hz'.2 i with hi | hi <;> simp [hi]
        have hn := hz'.1; simp [hz0] at hn
      · have hc := card_filter_ne_zero_of_mem_submatrixUnitSphere (by omega) hz
        have hle : (Finset.univ.filter fun i : Fin d ↦ z i ≠ 0).card ≤ d := by
          simpa using (Finset.univ.filter fun i : Fin d ↦ z i ≠ 0).card_le_univ
        omega
    simp [submatrixMaxLinear_def, hempty]

/-- Euclidean Lipschitz continuity of `maxAvgSubmatrix k₁ k₂` with Lipschitz constant
$(k_1 k_2)^{-1/2}$ on $\mathbb{R}^{m \times n}$ when $1 \le k_1 \le m$ and $1 \le k_2 \le n$. -/
theorem lipschitzWith_maxAvgSubmatrix {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    LipschitzWith (Real.toNNReal (1 / √((k₁ : ℝ) * (k₂ : ℝ))))
      (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
        maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ x.ofLp (i, j))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hprod_pos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  have hsqrt_ne : √((k₁ : ℝ) * (k₂ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
    maxAvgSubmatrix_eq_sup' hk₁m hk₂n, maxAvgSubmatrix_eq_sup' hk₁m hk₂n, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k₁ : ℝ) * (k₂ : ℝ))⁻¹)]
  simp only [Matrix.of_apply]
  have hsup : |((Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂).sup'
        (powersetCard_product_nonempty hk₁m hk₂n) (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, x.ofLp (i, j)) -
    ((Finset.univ : Finset (Fin m)).powersetCard k₁ ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard k₂).sup'
        (powersetCard_product_nonempty hk₁m hk₂n) (fun p ↦ ∑ i ∈ p.1, ∑ j ∈ p.2, y.ofLp (i, j))| ≤
      √((k₁ : ℝ) * (k₂ : ℝ)) * ‖x - y‖ := by
    refine abs_sup'_sub_sup'_le _ _ _ _ fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    have hsum_eq : (∑ i ∈ p.1, ∑ j ∈ p.2, x.ofLp (i, j)) -
        (∑ i ∈ p.1, ∑ j ∈ p.2, y.ofLp (i, j)) = ∑ q ∈ p.1 ×ˢ p.2, (x.ofLp q - y.ofLp q) := by
      rw [Finset.sum_product, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [hsum_eq]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (∑ q ∈ p.1 ×ˢ p.2, (x.ofLp q - y.ofLp q)) ^ 2
        ≤ ((p.1 ×ˢ p.2).card : ℝ) * ∑ q ∈ p.1 ×ˢ p.2, (x.ofLp q - y.ofLp q) ^ 2 :=
          sq_sum_le_card_mul_sum_sq _ _
      _ ≤ ((k₁ : ℝ) * (k₂ : ℝ)) * ∑ q : Fin m × Fin n, ((x - y) q) ^ 2 := by
          rw [Finset.card_product, Nat.cast_mul, (Finset.mem_powersetCard.mp hp₁).2,
            (Finset.mem_powersetCard.mp hp₂).2]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hprod_pos.le
      _ = (√((k₁ : ℝ) * (k₂ : ℝ)) * ‖x - y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hprod_pos.le, EuclideanSpace.real_norm_sq_eq]
  refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq ?_
  field_simp [hprod_pos.ne', hsqrt_ne]; rw [Real.sq_sqrt hprod_pos.le]

/-- Euclidean Lipschitz continuity of `plainRandomDual k₁ k₂` with Lipschitz constant
$\sqrt{2 / (k_1 k_2)}$ on $\mathbb{R}^m \oplus \mathbb{R}^n$ when $1 \le k_1 \le m$ and
$1 \le k_2 \le n$. -/
theorem lipschitzWith_plainRandomDual {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n) :
    LipschitzWith (Real.toNNReal (√2 / √((k₁ : ℝ) * (k₂ : ℝ))))
      (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        plainRandomDual k₁ k₂ (fun i ↦ z.ofLp (Sum.inl i)) (fun j ↦ z.ofLp (Sum.inr j))) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
    plainRandomDual_eq_add hk₁ hk₁m hk₂ hk₂n, plainRandomDual_eq_add hk₁ hk₁m hk₂ hk₂n,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √((k₁ : ℝ) * (k₂ : ℝ)))]
  let h₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ z₁.ofLp (Sum.inl i))
  let h₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ z₂.ofLp (Sum.inl i))
  let g₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ z₁.ofLp (Sum.inr j))
  let g₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ z₂.ofLp (Sum.inr j))
  have hl₁ : |submatrixMaxLinear k₁ h₁.ofLp - submatrixMaxLinear k₁ h₂.ofLp| ≤ ‖h₁ - h₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_submatrixMaxLinear m k₁).dist_le_mul h₁ h₂
  have hl₂ : |submatrixMaxLinear k₂ g₁.ofLp - submatrixMaxLinear k₂ g₂.ofLp| ≤ ‖g₁ - g₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_submatrixMaxLinear n k₂).dist_le_mul g₁ g₂
  have hnorm_sum : ‖h₁ - h₂‖ + ‖g₁ - g₂‖ ≤ √2 * ‖z₁ - z₂‖ := by
    have hpyth : ‖h₁ - h₂‖ ^ 2 + ‖g₁ - g₂‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
    have h2ab : (‖h₁ - h₂‖ + ‖g₁ - g₂‖) ^ 2 ≤ (√2 * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, ← hpyth]
      nlinarith [sq_nonneg (‖h₁ - h₂‖ - ‖g₁ - g₂‖)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2ab (by positivity))
  have hsub : |(submatrixMaxLinear k₁ h₁.ofLp + submatrixMaxLinear k₂ g₁.ofLp) -
      (submatrixMaxLinear k₁ h₂.ofLp + submatrixMaxLinear k₂ g₂.ofLp)| ≤ √2 * ‖z₁ - z₂‖ := by
    rw [show (submatrixMaxLinear k₁ h₁.ofLp + submatrixMaxLinear k₂ g₁.ofLp) -
      (submatrixMaxLinear k₁ h₂.ofLp + submatrixMaxLinear k₂ g₂.ofLp) =
      (submatrixMaxLinear k₁ h₁.ofLp - submatrixMaxLinear k₁ h₂.ofLp) +
        (submatrixMaxLinear k₂ g₁.ofLp - submatrixMaxLinear k₂ g₂.ofLp) by ring]
    exact ((abs_add_le _ _).trans (add_le_add hl₁ hl₂)).trans hnorm_sum
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)

private lemma isProb_and_measureReal_comp_pi_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {f : ι → Ω → ℝ}
    (hf_indep : iIndepFun f P) (hf_std : ∀ i : ι, P.map (f i) = gaussianReal 0 1)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) {S : Set ℝ} (hS : MeasurableSet S) :
    IsProbabilityMeasure P ∧
      P.real {ω | F (fun i ↦ f i ω) ∈ S} =
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {x | F x ∈ S} := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hm := hf_std (Classical.arbitrary ι)
    rw [h0, Measure.map_zero] at hm
    have hu := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) hm; simp at hu
  have hf_ae (i : ι) : AEMeasurable (f i) P := by
    by_contra hnot
    have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP_ne
    rw [hf_std i] at hdir
    let x₀ : ℝ := Classical.ofNonempty
    have hs := congr_arg (fun μ : Measure ℝ ↦ μ {x₀}) hdir
    have hatom : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [measure_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton x₀)] at hs
    exact one_ne_zero hs.symm
  have hP : IsProbabilityMeasure P := ⟨by
    let i₀ : ι := Classical.arbitrary ι
    have hu := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) (hf_std i₀)
    rwa [Measure.map_apply_of_aemeasurable (hf_ae i₀) MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := gaussianReal 0 1)] at hu⟩
  have hmap : P.map (fun ω i ↦ f i ω) = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
    rw [hf_indep.map_fun_eq_pi_map hf_ae]; simp_rw [hf_std]
  refine ⟨hP, ?_⟩
  change P.real ((fun ω i ↦ f i ω) ⁻¹' (F ⁻¹' S)) =
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real (F ⁻¹' S)
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hf_ae) (hF hS),
    hmap, ← Measure.real]

/-- Finite-dimensional one-sided Gaussian concentration for `maxAvgSubmatrix k₁ k₂`: when
$1 \le k_1 \le m$, $1 \le k_2 \le n$, and $A$ has mutually independent standard normal entries
under $P$, $P(\xi - \mathbb{E}[\xi] \ge \varepsilon) \le \exp(-k_1 k_2 \varepsilon^2 / 2)$ for all
$\varepsilon \ge 0$. -/
theorem measureReal_sub_expectedMaxAvgSubmatrix_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA_indep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_std : ∀ (i : Fin m) (j : Fin n), P.map (fun ω ↦ A ω i j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ maxAvgSubmatrix k₁ k₂ (A ω) - expectedMaxAvgSubmatrix m n k₁ k₂} ≤
      Real.exp (-((k₁ : ℝ) * (k₂ : ℝ)) * ε ^ 2 / 2) := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let F : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ x (i, j))
  have hlip := lipschitzWith_maxAvgSubmatrix hk₁ hk₁m hk₂ hk₂n
  have hF : Measurable F := hlip.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  obtain ⟨_, hm_eq⟩ := isProb_and_measureReal_comp_pi_gaussianReal hA_indep
    (fun p ↦ hA_std p.1 p.2)
    (F := fun x ↦ F x - expectedMaxAvgSubmatrix m n k₁ k₂)
    (show Measurable fun x ↦ F x - expectedMaxAvgSubmatrix m n k₁ k₂ from
      hF.sub measurable_const)
    (measurableSet_Ici (a := ε))
  have hset_eq : {ω | ε ≤ maxAvgSubmatrix k₁ k₂ (A ω) - expectedMaxAvgSubmatrix m n k₁ k₂} =
      {ω | F (fun p ↦ A ω p.1 p.2) - expectedMaxAvgSubmatrix m n k₁ k₂ ∈ Set.Ici ε} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ici, F]
    rw [show (Matrix.of fun i j ↦ A ω i j) = A ω from Matrix.ext fun _ _ ↦ rfl]
  rw [hset_eq, hm_eq]
  change (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1).real
      {x | ε ≤ F x - expectedMaxAvgSubmatrix m n k₁ k₂} ≤ _
  rw [expectedMaxAvgSubmatrix_def]
  refine (measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith hlip hε).trans_eq ?_
  congr 1
  have hprod_pos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  rw [Real.coe_toNNReal _ (by positivity), div_pow, one_pow, Real.sq_sqrt hprod_pos.le]
  field_simp [hprod_pos.ne']

/-- Finite-dimensional two-sided Gaussian concentration for `maxAvgSubmatrix k₁ k₂`: when
$1 \le k_1 \le m$, $1 \le k_2 \le n$, and $A$ has mutually independent standard normal entries
under $P$, $P(|\xi - \mathbb{E}[\xi]| \ge \varepsilon) \le 2 \exp(-k_1 k_2 \varepsilon^2 / 2)$
for all $\varepsilon \ge 0$. -/
theorem measureReal_abs_sub_expectedMaxAvgSubmatrix_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA_indep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ A ω p.1 p.2) P)
    (hA_std : ∀ (i : Fin m) (j : Fin n), P.map (fun ω ↦ A ω i j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |maxAvgSubmatrix k₁ k₂ (A ω) - expectedMaxAvgSubmatrix m n k₁ k₂|} ≤
      2 * Real.exp (-((k₁ : ℝ) * (k₂ : ℝ)) * ε ^ 2 / 2) := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let F : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ maxAvgSubmatrix k₁ k₂ (Matrix.of fun i j ↦ x (i, j))
  have hlip := lipschitzWith_maxAvgSubmatrix hk₁ hk₁m hk₂ hk₂n
  have hF : Measurable F := hlip.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  obtain ⟨_, hm_eq⟩ := isProb_and_measureReal_comp_pi_gaussianReal hA_indep
    (fun p ↦ hA_std p.1 p.2)
    (F := fun x ↦ |F x - expectedMaxAvgSubmatrix m n k₁ k₂|)
    (show Measurable fun x ↦ |F x - expectedMaxAvgSubmatrix m n k₁ k₂| from
      continuous_abs.measurable.comp (hF.sub measurable_const))
    (measurableSet_Ici (a := ε))
  have hset_eq : {ω | ε ≤ |maxAvgSubmatrix k₁ k₂ (A ω) - expectedMaxAvgSubmatrix m n k₁ k₂|} =
      {ω | |F (fun p ↦ A ω p.1 p.2) - expectedMaxAvgSubmatrix m n k₁ k₂| ∈ Set.Ici ε} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ici, F]
    rw [show (Matrix.of fun i j ↦ A ω i j) = A ω from Matrix.ext fun _ _ ↦ rfl]
  rw [hset_eq, hm_eq]
  change (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1).real
      {x | ε ≤ |F x - expectedMaxAvgSubmatrix m n k₁ k₂|} ≤ _
  rw [expectedMaxAvgSubmatrix_def]
  refine (measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith hlip hε).trans_eq ?_
  congr 2
  have hprod_pos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  rw [Real.coe_toNNReal _ (by positivity), div_pow, one_pow, Real.sq_sqrt hprod_pos.le]
  field_simp [hprod_pos.ne']

/-- Finite-dimensional two-sided Gaussian concentration for `plainRandomDual k₁ k₂`: when
$1 \le k_1 \le m$, $1 \le k_2 \le n$, and $(h, g)$ has mutually independent standard normal
coordinates under $P'$, $P'(|L - \mathbb{E}[L]| \ge \varepsilon) \le
2 \exp(-k_1 k_2 \varepsilon^2 / 4)$ for all $\varepsilon \ge 0$. -/
theorem measureReal_abs_sub_expectedPlainRandomDual_ge_le
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {m n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁m : k₁ ≤ m) (hk₂ : 1 ≤ k₂) (hk₂n : k₂ ≤ n)
    {h : Ω' → Fin m → ℝ} {g : Ω' → Fin n → ℝ}
    (hhg_indep : iIndepFun (Sum.elim (fun i ω' ↦ h ω' i) (fun j ω' ↦ g ω' j)) P')
    (hh_std : ∀ i : Fin m, P'.map (fun ω' ↦ h ω' i) = gaussianReal 0 1)
    (hg_std : ∀ j : Fin n, P'.map (fun ω' ↦ g ω' j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P'.real {ω' | ε ≤ |plainRandomDual k₁ k₂ (h ω') (g ω') - expectedPlainRandomDual m n k₁ k₂|} ≤
      2 * Real.exp (-((k₁ : ℝ) * (k₂ : ℝ)) * ε ^ 2 / 4) := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let F : (Fin m ⊕ Fin n → ℝ) → ℝ := fun z ↦
    plainRandomDual k₁ k₂ (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j))
  have hlip := lipschitzWith_plainRandomDual hk₁ hk₁m hk₂ hk₂n
  have hF : Measurable F := hlip.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  obtain ⟨_, hm_eq⟩ := isProb_and_measureReal_comp_pi_gaussianReal hhg_indep
    (fun s ↦ Sum.casesOn s hh_std hg_std)
    (F := fun z ↦ |F z - expectedPlainRandomDual m n k₁ k₂|)
    (show Measurable fun z ↦ |F z - expectedPlainRandomDual m n k₁ k₂| from
      continuous_abs.measurable.comp (hF.sub measurable_const))
    (measurableSet_Ici (a := ε))
  have hmean : ∫ z, F z ∂(Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) =
      expectedPlainRandomDual m n k₁ k₂ := by
    let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)
    have hmp := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)).symm e.symm
    rw [expectedPlainRandomDual_def,
      ← hmp.integral_comp' (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ plainRandomDual k₁ k₂ p.1 p.2)]
    rfl
  have hset_eq : {ω' | ε ≤ |plainRandomDual k₁ k₂ (h ω') (g ω') -
      expectedPlainRandomDual m n k₁ k₂|} =
      {ω' | |F (fun s ↦ Sum.elim (fun i ω'' ↦ h ω'' i) (fun j ω'' ↦ g ω'' j) s ω') -
        expectedPlainRandomDual m n k₁ k₂| ∈ Set.Ici ε} := by
    ext ω'; simp [Set.mem_ofPred_eq, F]
  rw [hset_eq, hm_eq]
  change (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1).real
      {z | ε ≤ |F z - expectedPlainRandomDual m n k₁ k₂|} ≤ _
  rw [← hmean]
  refine (measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith hlip hε).trans_eq ?_
  congr 2
  have hprod_pos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  rw [Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt hprod_pos.le]
  field_simp [hprod_pos.ne']; ring

/-- Convergence in probability of the scaled plain random dual $\sqrt{n}\,L_n$ to
`plainRdtBound α β₁ β₂` in the proportional regime: for every $\varepsilon > 0$,
$P'_n(|\sqrt{n}\,L_n - \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2| \ge \varepsilon) \to 0$.
-/
theorem tendsto_measureReal_abs_sqrt_mul_plainRandomDual_sub_plainRdtBound
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)] {P' : ∀ n, Measure (Ω' n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    {h : ∀ n, Ω' n → Fin (m n) → ℝ} {g : ∀ n, Ω' n → Fin n → ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hhg_indep : ∀ n, iIndepFun (Sum.elim (fun i ω' ↦ h n ω' i) (fun j ω' ↦ g n ω' j)) (P' n))
    (hh_std : ∀ n (i : Fin (m n)), (P' n).map (fun ω' ↦ h n ω' i) = gaussianReal 0 1)
    (hg_std : ∀ n (j : Fin n), (P' n).map (fun ω' ↦ g n ω' j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P' n).real {ω' | ε ≤
      |√(n : ℝ) * plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') - plainRdtBound α β₁ β₂|})
      atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun n : ℕ ↦
      2 * Real.exp (-((β₁ * β₂ / 32) * ε ^ 2) * (n : ℝ))) atTop (𝓝 0) := by
    have hc : 0 < (β₁ * β₂ / 32) * ε ^ 2 := by positivity
    have hbot : Tendsto (fun n : ℕ ↦ -((β₁ * β₂ / 32) * ε ^ 2) * (n : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).congr
        fun n ↦ by simp [neg_mul]
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hmean := tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
  filter_upwards [eventually_submatrix_bounds_of_tendsto hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂,
    Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε),
    (hk₁.mul hk₂).eventually (eventually_ge_nhds (half_lt_self (mul_pos hβ₁ hβ₂)))]
    with n ⟨hn, hk₁_ge, hk₁m, hk₂_ge, hk₂n⟩ hdist hk_prod_ge
  have : Nonempty (Fin (m n) ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  obtain ⟨hprob, _⟩ := isProb_and_measureReal_comp_pi_gaussianReal (hhg_indep n)
    (fun s ↦ Sum.casesOn s (hh_std n) (hg_std n)) measurable_const MeasurableSet.univ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.dist_eq] at hdist
  have hset : {ω' | ε ≤ |√(n : ℝ) * plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
      plainRdtBound α β₁ β₂|} ⊆
      {ω' | ε / (2 * √(n : ℝ)) ≤ |plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
        expectedPlainRandomDual (m n) n (k₁ n) (k₂ n)|} := fun ω' hω' ↦ by
    simp only [Set.mem_ofPred_eq] at hω' ⊢
    have htri : |√(n : ℝ) * plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
        plainRdtBound α β₁ β₂| ≤
        √(n : ℝ) * |plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
          expectedPlainRandomDual (m n) n (k₁ n) (k₂ n)| +
        |√(n : ℝ) * expectedPlainRandomDual (m n) n (k₁ n) (k₂ n) -
          plainRdtBound α β₁ β₂| := by
      rw [show √(n : ℝ) * plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
        plainRdtBound α β₁ β₂ = √(n : ℝ) * (plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
          expectedPlainRandomDual (m n) n (k₁ n) (k₂ n)) +
        (√(n : ℝ) * expectedPlainRandomDual (m n) n (k₁ n) (k₂ n) -
          plainRdtBound α β₁ β₂) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hsn_pos])
    rw [div_le_iff₀ (mul_pos two_pos hsn_pos)]; linarith
  refine (measureReal_mono hset).trans ((measureReal_abs_sub_expectedPlainRandomDual_ge_le
    hk₁_ge hk₁m.le hk₂_ge hk₂n.le (hhg_indep n) (hh_std n) (hg_std n) (by positivity)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [show -((k₁ n : ℝ) * (k₂ n : ℝ)) * (ε / (2 * √(n : ℝ))) ^ 2 / 4 =
      -((((k₁ n : ℝ) / (n : ℝ)) * ((k₂ n : ℝ) / (n : ℝ))) * (ε ^ 2 / 16) * (n : ℝ)) by
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; ring]
  have h1 := mul_le_mul_of_nonneg_right hk_prod_ge
    (mul_nonneg (by positivity : 0 ≤ ε ^ 2 / 16) hn_pos.le)
  linarith

/-- High-probability plain RDT upper bound on the scaled largest average submatrix
$\sqrt{n}\,\xi_n$ in the proportional regime: for every $\varepsilon > 0$,
$P_n(\sqrt{n}\,\xi_n \ge \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2 + \varepsilon) \to 0$.
-/
theorem tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_plainRdtBound_add
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | plainRdtBound α β₁ β₂ + ε ≤ √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)})
      atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-((β₁ * β₂ / 16) * ε ^ 2) * (n : ℝ))) atTop (𝓝 0) := by
    have hc : 0 < (β₁ * β₂ / 16) * ε ^ 2 := by positivity
    have hbot : Tendsto (fun n : ℕ ↦ -((β₁ * β₂ / 16) * ε ^ 2) * (n : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).congr
        fun n ↦ by simp [neg_mul]
    exact Real.tendsto_exp_atBot.comp hbot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hdual := tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
  filter_upwards [eventually_submatrix_bounds_of_tendsto hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂,
    hdual.eventually (eventually_le_nhds (by linarith :
      plainRdtBound α β₁ β₂ < plainRdtBound α β₁ β₂ + ε / 2)),
    (hk₁.mul hk₂).eventually (eventually_ge_nhds (half_lt_self (mul_pos hβ₁ hβ₂)))]
    with n ⟨hn, hk₁_ge, hk₁m, hk₂_ge, hk₂n⟩ hdual_le hk_prod_ge
  have : Nonempty (Fin (m n) × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨hprob, _⟩ := isProb_and_measureReal_comp_pi_gaussianReal (hA_indep n)
    (fun p ↦ hA_std n p.1 p.2) measurable_const MeasurableSet.univ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hprimal_le : √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n) ≤
      plainRdtBound α β₁ β₂ + ε / 2 :=
    (mul_le_mul_of_nonneg_left
      (expectedMaxAvgSubmatrix_le_expectedPlainRandomDual (m n) n (k₁ n) (k₂ n))
      hsn_pos.le).trans hdual_le
  have hset : {ω | plainRdtBound α β₁ β₂ + ε ≤
      √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)} ⊆
      {ω | ε / (2 * √(n : ℝ)) ≤ maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) -
        expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_le_iff₀ (mul_pos two_pos hsn_pos)]; nlinarith
  refine (measureReal_mono hset).trans ((measureReal_sub_expectedMaxAvgSubmatrix_ge_le
    hk₁_ge hk₁m.le hk₂_ge hk₂n.le (hA_indep n) (hA_std n) (by positivity)).trans ?_)
  refine Real.exp_le_exp.mpr ?_
  rw [show -((k₁ n : ℝ) * (k₂ n : ℝ)) * (ε / (2 * √(n : ℝ))) ^ 2 / 2 =
      -((((k₁ n : ℝ) / (n : ℝ)) * ((k₂ n : ℝ) / (n : ℝ))) * (ε ^ 2 / 8) * (n : ℝ)) by
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; ring]
  have h1 := mul_le_mul_of_nonneg_right hk_prod_ge
    (mul_nonneg (by positivity : 0 ≤ ε ^ 2 / 8) hn_pos.le)
  linarith

end Papers.arxiv_2609_18312

end
