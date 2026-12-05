module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_04600.AoPriRun
public import Papers.arxiv_2610_04600.Divergence

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Challenger Objective, Empirical Challenger Exponents, and Lemmas I.8.1–I.8.2

This module formalizes the challenger divergence objective $F_t(\theta)$, the empirical challenger
exponent $\tilde{G}_t(\lambda)$, the maximization and minimization regrets $R_T^{\max}$ and
$R_T^{\min}$ appearing in Lemma I.7, Lemma I.8.1
(`\label{sublem:GE6control1}`, AdaHedge bound $R_T^{\max} \in o(1)$), and Lemma I.8.2
(`\label{sublem:GE6control2}`, Gibbs sampling bias bound and almost sure convergence
$R_T^{\min} \to 0$) from `arXiv:2610.04600v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04600.challengerObj`,
  `Papers.arxiv_2610_04600.empChallengerExponent`,
  `Papers.arxiv_2610_04600.empChallengerExponent_eq_sInf_closedAltForArm`,
  `Papers.arxiv_2610_04600.exists_mem_closedAltForArm_challengerObj_eq`:
  challenger divergence objective $F_t(\theta)$, empirical challenger exponent
  $\tilde{G}_t(\lambda)$, Lipschitz/continuity properties, and compact minimizer attainment on
  `closedAltForArm`.
- `Papers.arxiv_2610_04600.maxRegret`, `Papers.arxiv_2610_04600.minRegret`,
  `Papers.arxiv_2610_04600.measurable_maxRegret`,
  `Papers.arxiv_2610_04600.measurable_minRegret`:
  empirical challenger maximization and minimization regrets $R_T^{\max}, R_T^{\min}$ and their
  measurability.
- `Papers.arxiv_2610_04600.maxRegret_eq_mul_externalRegret`,
  `Papers.arxiv_2610_04600.maxRegret_le`,
  `Papers.arxiv_2610_04600.tendsto_maxRegret_zero`:
  Lemma I.8.1.
- `Papers.arxiv_2610_04600.challengerGibbs_expectation_sub_le`,
  `Papers.arxiv_2610_04600.ae_tendsto_minRegret_zero`,
  `Papers.arxiv_2610_04600.ae_infinitePi_tendsto_minRegret_zero`:
  Lemma I.8.2.

## Source correspondence

From `arXiv:2610.04600v1`, `Appendix/good_events_proof.tex` (Appendix I):
- Lemma I.7 (`\label{lem:GE6}`, lines 1202–1212, 1240–1347):
  `challengerObj`, `empChallengerExponent`, `maxRegret`, `minRegret`,
  `abs_empChallengerExponent_sub_le`, `abs_empChallengerExponent_bestArm_sub_empExponent_le`.
- Lemma I.8.1 (`\label{sublem:GE6control1}`, lines 1408–1439):
  `sSup_linear_isProbDist`, `sInf_linear_isProbDist`, `maxRegret_eq_mul_externalRegret`,
  `maxRegret_le`, `tendsto_maxRegret_zero`.
- Lemma I.8.2 (`\label{sublem:GE6control2}`, lines 1441–1644):
  `empChallengerExponent_eq_sInf_closedAltForArm`, `exists_mem_closedAltForArm_challengerObj_eq`,
  `challengerGibbs_expectation_sub_le`, `ae_tendsto_minRegret_zero`,
  `ae_infinitePi_tendsto_minRegret_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Challenger Objective $F_t(\theta)$ and Empirical Challenger Exponent $\tilde{G}_t(w)$ -/

/-- Weighted challenger divergence objective
$F(\theta) = \sum_{a \in [K]} w_a d_\varepsilon^{\mathrm{Ber}}(\theta_a, m_a)$. -/
noncomputable def challengerObj {K : ℕ} (ε : ℝ) (w m θ : Fin K → ℝ) : ℝ :=
  ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)

lemma challengerObj_def {K : ℕ} (ε : ℝ) (w m θ : Fin K → ℝ) :
    challengerObj ε w m θ = ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a) := rfl

/-- Empirical challenger exponent
$\tilde{G}(w) = \inf_{\theta \in \mathrm{Alt}(\hat{a})} F(\theta)$. -/
noncomputable def empChallengerExponent {K : ℕ} (ε : ℝ) (a_hat : Fin K) (w m : Fin K → ℝ) : ℝ :=
  sInf (challengerObj ε w m '' altForArm K a_hat)

lemma empChallengerExponent_def {K : ℕ} (ε : ℝ) (a_hat : Fin K) (w m : Fin K → ℝ) :
    empChallengerExponent ε a_hat w m = sInf (challengerObj ε w m '' altForArm K a_hat) := rfl

/-- Continuity of $\theta \mapsto F(\theta)$ for $\varepsilon \ge 0$ and $m \in \Theta$. -/
theorem continuous_challengerObj {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (w : Fin K → ℝ) {m : Fin K → ℝ}
    (hm : m ∈ paramSpace K) : Continuous (challengerObj ε w m) := by
  have heq : challengerObj ε w m = fun θ ↦ ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a) :=
    funext fun θ ↦ challengerObj_def ε w m θ
  rw [heq]
  have : ∀ a : Fin K, Continuous fun θ : Fin K → ℝ ↦ bernoulliDiv ε (θ a) (m a) := fun a ↦
    (continuous_bernoulliDiv_fst hε (mem_paramSpace_iff.mp hm a)).comp (continuous_apply a)
  fun_prop

/-- Weighted $\ell_1$-Lipschitz bound in $\theta$ for `challengerObj` when $\varepsilon \ge 0$,
$w \ge 0$, and $m \in \Theta$. -/
theorem abs_challengerObj_sub_le_theta {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w m : Fin K → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) (θ₁ θ₂ : Fin K → ℝ) :
    |challengerObj ε w m θ₁ - challengerObj ε w m θ₂| ≤
      ε * ∑ a : Fin K, w a * |θ₁ a - θ₂ a| := by
  rw [challengerObj_def, challengerObj_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw a)]
  have hlip := abs_bernoulliDiv_sub_le_fst hε (mem_paramSpace_iff.mp hm a) (θ₁ a) (θ₂ a)
  linarith [mul_le_mul_of_nonneg_left hlip (hw a)]

/-- Unweighted $\ell_1$-Lipschitz bound in $\theta$ for `challengerObj` when $\varepsilon \ge 0$,
$w_a \in [0, 1]$, and $m \in \Theta$. -/
theorem abs_challengerObj_sub_le_l1 {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w m : Fin K → ℝ}
    (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∀ a, w a ≤ 1) (hm : m ∈ paramSpace K) (θ₁ θ₂ : Fin K → ℝ) :
    |challengerObj ε w m θ₁ - challengerObj ε w m θ₂| ≤
      ε * ∑ a : Fin K, |θ₁ a - θ₂ a| := by
  refine (abs_challengerObj_sub_le_theta hε hw₀ hm θ₁ θ₂).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hε)
  exact mul_le_of_le_one_left (abs_nonneg _) (hw₁ a)

/-- Nonnegativity of `challengerObj ε w m θ` when $\varepsilon \ge 0$, $w \ge 0$, and
$m \in \Theta$. -/
theorem challengerObj_nonneg {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w m : Fin K → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) (θ : Fin K → ℝ) :
    0 ≤ challengerObj ε w m θ := by
  rw [challengerObj_def]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hw a) (bernoulliDiv_nonneg hε (mem_paramSpace_iff.mp hm a) (θ a))

/-- Range bound `challengerObj ε w m θ ∈ [0, ε]` for $\varepsilon \ge 0$, $w \in \Delta_{[K]}$,
$m \in \Theta$, and $\theta \in [0, 1]^K$. -/
theorem challengerObj_mem_Icc_of_mem_Icc {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w m θ : Fin K → ℝ}
    (hw : IsProbDist w) (hm : m ∈ paramSpace K) (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) :
    challengerObj ε w m θ ∈ Set.Icc 0 ε := by
  refine ⟨challengerObj_nonneg hε hw.nonneg hm θ, ?_⟩
  rw [challengerObj_def]
  calc ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)
      ≤ ∑ a : Fin K, w a * ε := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left
          (bernoulliDiv_le_eps hε (hθ a) (mem_paramSpace_iff.mp hm a)) (hw.nonneg a)
    _ = ε := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Range bound `challengerObj ε w m θ ∈ [0, ε]` for $\varepsilon \ge 0$, $w \in \Delta_{[K]}$,
$m \in \Theta$, and $\theta \in \Theta$. -/
theorem challengerObj_mem_Icc {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w m θ : Fin K → ℝ}
    (hw : IsProbDist w) (hm : m ∈ paramSpace K) (hθ : θ ∈ paramSpace K) :
    challengerObj ε w m θ ∈ Set.Icc 0 ε :=
  challengerObj_mem_Icc_of_mem_Icc hε hw hm (mem_Icc_of_mem_paramSpace hθ)

private lemma bddBelow_challengerObj_image {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w m : Fin K → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) (S : Set (Fin K → ℝ)) :
    BddBelow (challengerObj ε w m '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨θ, -, rfl⟩
  exact challengerObj_nonneg hε hw hm θ

/-- Pointwise bound $\tilde{G}(w) \le F(\theta)$ for every $\theta \in \mathrm{Alt}(\hat{a})$. -/
theorem empChallengerExponent_le_challengerObj {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {a_hat : Fin K}
    {w m θ : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K)
    (hθ : θ ∈ altForArm K a_hat) :
    empChallengerExponent ε a_hat w m ≤ challengerObj ε w m θ := by
  rw [empChallengerExponent_def]
  exact csInf_le (bddBelow_challengerObj_image hε hw hm _) ⟨θ, hθ, rfl⟩

/-- Nonnegativity of `empChallengerExponent ε a_hat w m` for $\varepsilon \ge 0$, $w \ge 0$, and
$m \in \Theta$. -/
theorem empChallengerExponent_nonneg {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (a_hat : Fin K)
    {w m : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) :
    0 ≤ empChallengerExponent ε a_hat w m := by
  rw [empChallengerExponent_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨θ, -, rfl⟩
  exact challengerObj_nonneg hε hw hm θ

/-- Range bound `empChallengerExponent ε a_hat w m ∈ [0, ε]` when $K \ge 2$, $\varepsilon \ge 0$,
$w \in \Delta_{[K]}$, and $m \in \Theta$. -/
theorem empChallengerExponent_mem_Icc {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (a_hat : Fin K) {w m : Fin K → ℝ} (hw : IsProbDist w) (hm : m ∈ paramSpace K) :
    empChallengerExponent ε a_hat w m ∈ Set.Icc 0 ε := by
  obtain ⟨θ₀, hθ₀⟩ := altForArm_nonempty hK a_hat
  exact ⟨empChallengerExponent_nonneg hε a_hat hw.nonneg hm,
    (empChallengerExponent_le_challengerObj hε hw.nonneg hm hθ₀).trans
      (challengerObj_mem_Icc hε hw hm (mem_altForArm_iff.mp hθ₀).1).2⟩

/-- $\ell_1$-Lipschitz continuity of `empChallengerExponent` in the allocation $w \in \Delta_{[K]}$.
-/
theorem abs_empChallengerExponent_sub_le {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (a_hat : Fin K) {w₁ w₂ m : Fin K → ℝ} (hw₁ : IsProbDist w₁) (hw₂ : IsProbDist w₂)
    (hm : m ∈ paramSpace K) :
    |empChallengerExponent ε a_hat w₁ m - empChallengerExponent ε a_hat w₂ m| ≤
      ε * ∑ a : Fin K, |w₁ a - w₂ a| := by
  have hone : ∀ u v : Fin K → ℝ, IsProbDist u → IsProbDist v →
      empChallengerExponent ε a_hat u m - ε * ∑ a : Fin K, |u a - v a| ≤
        empChallengerExponent ε a_hat v m := fun u v hu hv ↦ by
    conv_rhs => rw [empChallengerExponent_def]
    refine le_csInf ((altForArm_nonempty hK a_hat).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ_Icc := mem_Icc_of_mem_paramSpace (mem_altForArm_iff.mp hθ).1
    have hle := empChallengerExponent_le_challengerObj hε hu.nonneg hm hθ
    have hdiff : challengerObj ε u m θ - challengerObj ε v m θ ≤
        ε * ∑ a : Fin K, |u a - v a| := by
      have habs := abs_privDiv_sub_le hε hθ_Icc hm hu hv
      rw [privDiv_eq_sum_bernoulliDiv hε θ hm hu.nonneg,
        privDiv_eq_sum_bernoulliDiv hε θ hm hv.nonneg, ← challengerObj_def,
        ← challengerObj_def] at habs
      exact (le_abs_self _).trans habs
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hone w₁ w₂ hw₁ hw₂],
    by simp_rw [abs_sub_comm (w₁ _)]; linarith [hone w₂ w₁ hw₂ hw₁]⟩

/-- At the true leader `bestArm θ_star` and true mean `θ_star`, `empChallengerExponent` coincides
with `empExponent`. -/
theorem empChallengerExponent_eq_empExponent {K : ℕ} [NeZero K] (ε : ℝ) (θ_star w : Fin K → ℝ) :
    empChallengerExponent ε (bestArm θ_star) w θ_star = empExponent ε θ_star w := by
  rw [empChallengerExponent_def, empExponent_def, altSet_def]
  rfl

/-- Second-argument $C_{\theta^*}$-Lipschitz bound for `empChallengerExponent` on
$[3 \xi_{\theta^*}, 1 - 3 \xi_{\theta^*}]^K$. -/
theorem abs_empChallengerExponent_sub_le_lipschitzConst {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) {θ_star w m₁ m₂ : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (hw : IsProbDist w)
    (a_hat : Fin K)
    (hm₁ : ∀ a, m₁ a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star))
    (hm₂ : ∀ a, m₂ a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star)) :
    |empChallengerExponent ε a_hat w m₁ - empChallengerExponent ε a_hat w m₂| ≤
      lipschitzConst θ_star * ∑ a : Fin K, w a * |m₁ a - m₂ a| := by
  have hm_param : ∀ {u : Fin K → ℝ},
      (∀ a, u a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star)) →
      u ∈ paramSpace K := fun {u} hu ↦ mem_paramSpace_iff.mpr fun a ↦
    ⟨by linarith [marginXi_pos hθ, (hu a).1], by linarith [marginXi_pos hθ, (hu a).2]⟩
  have hone : ∀ u v : Fin K → ℝ,
      (∀ a, u a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star)) →
      (∀ a, v a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star)) →
      empChallengerExponent ε a_hat w u -
        lipschitzConst θ_star * ∑ a : Fin K, w a * |u a - v a| ≤
        empChallengerExponent ε a_hat w v := fun u v hu hv ↦ by
    conv_rhs => rw [empChallengerExponent_def]
    refine le_csInf ((altForArm_nonempty hK a_hat).image _) ?_
    rintro _ ⟨θ, hθ_alt, rfl⟩
    have hle := empChallengerExponent_le_challengerObj hε hw.nonneg (hm_param hu) hθ_alt
    have hdiff : challengerObj ε w u θ - challengerObj ε w v θ ≤
        lipschitzConst θ_star * ∑ a : Fin K, w a * |u a - v a| := by
      rw [challengerObj_def, challengerObj_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ ↦ ?_))
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw.nonneg a)]
      linarith [mul_le_mul_of_nonneg_left
        (abs_bernoulliDiv_sub_le_lipschitzConst hε hθ (θ a) (hu a) (hv a)) (hw.nonneg a)]
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hone m₁ m₂ hm₁ hm₂],
    by simp_rw [abs_sub_comm (m₁ _)]; linarith [hone m₂ m₁ hm₂ hm₁]⟩

/-- $C_{\theta^*}$-Lipschitz bound between `empChallengerExponent ε (bestArm θ_star) w m` and
`empExponent ε θ_star w` when $m \in [3 \xi_{\theta^*}, 1 - 3 \xi_{\theta^*}]^K$. -/
theorem abs_empChallengerExponent_bestArm_sub_empExponent_le {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) {θ_star w m : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    (hw : IsProbDist w)
    (hm : ∀ a, m a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star)) :
    |empChallengerExponent ε (bestArm θ_star) w m - empExponent ε θ_star w| ≤
      lipschitzConst θ_star * ∑ a : Fin K, w a * |m a - θ_star a| := by
  rw [← empChallengerExponent_eq_empExponent]
  refine abs_empChallengerExponent_sub_le_lipschitzConst hK hε hθ hw (bestArm θ_star) hm fun a ↦ ?_
  exact ⟨by linarith [four_mul_marginXi_le θ_star a, marginXi_pos hθ],
    by linarith [le_one_sub_four_mul_marginXi θ_star a, marginXi_pos hθ]⟩

/-- The infimum of `challengerObj ε w m` over the open set `altForArm K a_hat` coincides with its
infimum over the compact set `closedAltForArm K a_hat`. -/
theorem empChallengerExponent_eq_sInf_closedAltForArm {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (a_hat : Fin K) {w m : Fin K → ℝ} (hw : IsProbDist w) (hm : m ∈ paramSpace K) :
    empChallengerExponent ε a_hat w m =
      sInf (challengerObj ε w m '' closedAltForArm K a_hat) := by
  rw [empChallengerExponent_def]
  refine le_antisymm ?_
    (csInf_le_csInf (bddBelow_challengerObj_image hε hw.nonneg hm _)
      ((altForArm_nonempty hK a_hat).image _)
      (Set.image_mono (altForArm_subset_closedAltForArm K a_hat)))
  refine le_csInf ((closedAltForArm_nonempty hK a_hat).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨hθ_Icc, b, hb_ne, hb_ge⟩ := mem_closedAltForArm_iff.mp hθ
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let η : ℝ := min (1 / 2) (δ / (ε + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let θ₀ : Fin K → ℝ := fun a ↦ if a = a_hat then 1 / 4 else 3 / 4
  let θ_η : Fin K → ℝ := fun a ↦ (1 - η) * θ a + η * θ₀ a
  have hθ₀_Ioo : ∀ a, θ₀ a ∈ Set.Ioo (0 : ℝ) 1 := fun a ↦ by
    dsimp only [θ₀]; split_ifs <;> norm_num
  have hθ_η_alt : θ_η ∈ altForArm K a_hat := by
    refine mem_altForArm_iff.mpr ⟨mem_paramSpace_iff.mpr fun a ↦ ?_, b, ?_⟩
    · exact ⟨by nlinarith [(hθ_Icc a).1, (hθ₀_Ioo a).1],
        by nlinarith [(hθ_Icc a).2, (hθ₀_Ioo a).2]⟩
    · have h₀_hat : θ₀ a_hat = 1 / 4 := by simp [θ₀]
      have h₀_b : θ₀ b = 3 / 4 := by simp [θ₀, hb_ne]
      dsimp only [θ_η]
      rw [h₀_hat, h₀_b]
      nlinarith
  have hcs : sInf (challengerObj ε w m '' altForArm K a_hat) ≤ challengerObj ε w m θ_η :=
    csInf_le (bddBelow_challengerObj_image hε hw.nonneg hm _) ⟨θ_η, hθ_η_alt, rfl⟩
  have hlip := abs_challengerObj_sub_le_theta hε hw.nonneg hm θ_η θ
  have hcoord : ∀ a, |θ_η a - θ a| ≤ η := fun a ↦ by
    rw [show θ_η a - θ a = η * (θ₀ a - θ a) by dsimp only [θ_η]; ring,
      abs_mul, abs_of_pos hη_pos]
    have habs : |θ₀ a - θ a| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [(hθ₀_Ioo a).2, (hθ_Icc a).1], by linarith [(hθ₀_Ioo a).1, (hθ_Icc a).2]⟩
    exact mul_le_of_le_one_right hη_pos.le habs
  have hsum_le : ε * ∑ a : Fin K, w a * |θ_η a - θ a| < δ := by
    calc ε * ∑ a : Fin K, w a * |θ_η a - θ a|
        ≤ ε * ∑ a : Fin K, w a * η := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hcoord a) (hw.nonneg a)) hε
      _ = ε * η := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
      _ < (ε + 1) * η := mul_lt_mul_of_pos_right (lt_add_one ε) hη_pos
      _ ≤ (ε + 1) * (δ / (ε + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = δ := mul_div_cancel₀ δ (by linarith)
  linarith [le_abs_self (challengerObj ε w m θ_η - challengerObj ε w m θ)]

/-- Attainment of `empChallengerExponent ε a_hat w m` by a minimizer
`θ_min ∈ closedAltForArm K a_hat`. -/
theorem exists_mem_closedAltForArm_challengerObj_eq {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (a_hat : Fin K) {w m : Fin K → ℝ} (hw : IsProbDist w) (hm : m ∈ paramSpace K) :
    ∃ θ_min ∈ closedAltForArm K a_hat,
      challengerObj ε w m θ_min = empChallengerExponent ε a_hat w m := by
  obtain ⟨θ_min, hθ_mem, hmin⟩ := (isCompact_closedAltForArm K a_hat).exists_isMinOn
    (closedAltForArm_nonempty hK a_hat) (continuous_challengerObj hε w hm).continuousOn
  refine ⟨θ_min, hθ_mem, ?_⟩
  rw [empChallengerExponent_eq_sInf_closedAltForArm hK hε a_hat hw hm]
  exact le_antisymm
    (le_csInf ((closedAltForArm_nonempty hK a_hat).image _)
      (by rintro _ ⟨θ, hθ, rfl⟩; exact hmin hθ))
    (csInf_le (bddBelow_challengerObj_image hε hw.nonneg hm _) ⟨θ_min, hθ_mem, rfl⟩)

/-! ### 2. Regret Definitions $R_T^{\max}$ and $R_T^{\min}$, Simplex LP, and Measurability -/

/-- Empirical challenger maximization regret $R_T^{\max}$ over horizon $T$. -/
noncomputable def maxRegret {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) : ℝ :=
  sSup ((fun w : Fin K → ℝ ↦
      (1 / (T : ℝ)) * ∑ s : Fin T,
        challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s)) '' {w | IsProbDist w}) -
    (1 / (T : ℝ)) * ∑ s : Fin T,
      challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s)

lemma maxRegret_def {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) :
    maxRegret ε ω =
      sSup ((fun w : Fin K → ℝ ↦
          (1 / (T : ℝ)) * ∑ s : Fin T,
            challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s)) '' {w | IsProbDist w}) -
        (1 / (T : ℝ)) * ∑ s : Fin T,
          challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s) := rfl

/-- Empirical challenger minimization regret $R_T^{\min}$ over horizon $T$. -/
noncomputable def minRegret {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) : ℝ :=
  (1 / (T : ℝ)) * ∑ s : Fin T,
      challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s) -
    (1 / (T : ℝ)) * ∑ s : Fin T,
      empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
        (runPrivMean ω s.val)

lemma minRegret_def {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) :
    minRegret ε ω =
      (1 / (T : ℝ)) * ∑ s : Fin T,
          challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s) -
        (1 / (T : ℝ)) * ∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
            (runPrivMean ω s.val) := rfl

/-- Simplex linear-program maximization identity: $\sup_{w \in \Delta_{[K]}} \sum_a w_a c_a =
\max_{a \in [K]} c_a$. -/
theorem sSup_linear_isProbDist {K : ℕ} [NeZero K] (c : Fin K → ℝ) :
    sSup ((fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w}) =
      Finset.univ.sup' Finset.univ_nonempty c := by
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  have hmem : Finset.univ.sup' Finset.univ_nonempty c ∈
      (fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w} :=
    ⟨fun a ↦ if a = a₀ then 1 else 0, isProbDist_ite_eq a₀, by simp [ha₀]⟩
  have hup : ∀ y ∈ (fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w},
      y ≤ Finset.univ.sup' Finset.univ_nonempty c := by
    rintro _ ⟨w, hw, rfl⟩
    calc ∑ a : Fin K, w a * c a
        ≤ ∑ a : Fin K, w a * Finset.univ.sup' Finset.univ_nonempty c :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ a)) (hw.nonneg a)
      _ = Finset.univ.sup' Finset.univ_nonempty c := by
          rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  have hbdd : BddAbove ((fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w}) :=
    ⟨_, hup⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup hbdd hmem)

/-- Simplex linear-program minimization identity: $\inf_{w \in \Delta_{[K]}} \sum_a w_a c_a =
\min_{a \in [K]} c_a$. -/
theorem sInf_linear_isProbDist {K : ℕ} [NeZero K] (c : Fin K → ℝ) :
    sInf ((fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w}) =
      Finset.univ.inf' Finset.univ_nonempty c := by
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  have hmem : Finset.univ.inf' Finset.univ_nonempty c ∈
      (fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w} :=
    ⟨fun a ↦ if a = a₀ then 1 else 0, isProbDist_ite_eq a₀, by simp [ha₀]⟩
  have hlo : ∀ y ∈ (fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w},
      Finset.univ.inf' Finset.univ_nonempty c ≤ y := by
    rintro _ ⟨w, hw, rfl⟩
    calc Finset.univ.inf' Finset.univ_nonempty c
        = ∑ a : Fin K, w a * Finset.univ.inf' Finset.univ_nonempty c := by
          rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
      _ ≤ ∑ a : Fin K, w a * c a := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le c (Finset.mem_univ a)) (hw.nonneg a)
  have hbdd : BddBelow ((fun w : Fin K → ℝ ↦ ∑ a : Fin K, w a * c a) '' {w | IsProbDist w}) :=
    ⟨_, hlo⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ hlo)

private abbrev RatIoo01' := {r : ℚ // (0 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1}
private instance instNonemptyRatIoo01' : Nonempty RatIoo01' := ⟨⟨1 / 2, by norm_num⟩⟩

private lemma bernoulliDiv_eq_rat_iInf (ε p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliDiv ε p q =
      (⨅ r : RatIoo01', ENNReal.ofReal
        ((ε * |p - (r : ℝ)| + binaryKLDiv (r : ℝ) q) + |ε| * (|p| + 1))).toReal -
        |ε| * (|p| + 1) := by
  set B : ℝ := |ε| * (|p| + 1)
  let g : ℝ → ℝ := fun u ↦ ε * |p - u| + binaryKLDiv u q
  have hg_nn : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ g u + B := fun {u} hu ↦ by
    have hpu : |p - u| ≤ |p| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le p, hu.2], by linarith [le_abs_self p, hu.1]⟩
    have h1 : -|ε| * (|p| + 1) ≤ ε * |p - u| := calc
      -|ε| * (|p| + 1) ≤ -|ε| * |p - u| :=
        mul_le_mul_of_nonpos_left hpu (neg_nonpos.mpr (abs_nonneg ε))
      _ ≤ ε * |p - u| := mul_le_mul_of_nonneg_right (neg_abs_le ε) (abs_nonneg _)
    have hkl : 0 ≤ binaryKLDiv u q := binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq
    dsimp only [g, B]; linarith
  have hbdd : BddBelow (g '' Set.Ioo 0 1) :=
    ⟨-B, by rintro _ ⟨u, hu, rfl⟩; linarith [hg_nn hu]⟩
  set I : ℝ≥0∞ := ⨅ r : RatIoo01', ENNReal.ofReal (g (r : ℝ) + B)
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le (fun r : RatIoo01' ↦ ENNReal.ofReal (g (r : ℝ) + B)) ⟨1 / 2, by norm_num⟩)
  rw [bernoulliDiv_def, eq_sub_iff_add_eq]
  refine le_antisymm ?_ ?_
  · have hle : ENNReal.ofReal (sInf (g '' Set.Ioo 0 1) + B) ≤ I := le_iInf fun r ↦
      ENNReal.ofReal_le_ofReal (add_le_add_left (csInf_le hbdd ⟨(r : ℝ), r.2, rfl⟩) B)
    have hnn_inf : 0 ≤ sInf (g '' Set.Ioo 0 1) + B := by
      have h : -B ≤ sInf (g '' Set.Ioo 0 1) :=
        le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩)
          (by rintro _ ⟨u, hu, rfl⟩; linarith [hg_nn hu])
      linarith
    simpa [ENNReal.toReal_ofReal hnn_inf] using ENNReal.toReal_mono hI_top hle
  · rw [← sub_le_iff_le_add]
    refine le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hq0 : q ≠ 0 := hq.1.ne'; have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    have huq : u / q ≠ 0 := (div_pos hu.1 hq.1).ne'
    have huq1 : (1 - u) / (1 - q) ≠ 0 := (div_pos (sub_pos.mpr hu.2) (sub_pos.mpr hq.2)).ne'
    have hcont : ContinuousAt g u := by
      dsimp only [g]; simp_rw [binaryKLDiv_def]; fun_prop (disch := assumption)
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    have hab : max 0 (u - η) < min 1 (u + η) :=
      lt_min (max_lt zero_lt_one (by linarith [hu.2])) (max_lt (by linarith [hu.1]) (by linarith))
    obtain ⟨r, hra, hrb⟩ := exists_rat_btwn hab
    have hr01 : (0 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1 :=
      ⟨lt_of_le_of_lt (le_max_left 0 _) hra, lt_of_lt_of_le hrb (min_le_left 1 _)⟩
    have hd := hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right 0 (u - η)],
      by linarith [min_le_right 1 (u + η)]⟩)
    rw [Real.dist_eq, abs_lt] at hd
    have hIr : I.toReal ≤ g (r : ℝ) + B := by
      simpa [ENNReal.toReal_ofReal (hg_nn hr01)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (iInf_le (fun r' : RatIoo01' ↦ ENNReal.ofReal (g (r' : ℝ) + B)) ⟨r, hr01⟩)
    linarith

private lemma measurable_bernoulliDiv_any {X : Type*} [MeasurableSpace X] (ε : ℝ)
    {p q : X → ℝ} (hp : Measurable p) (hq : Measurable q) (hq_mem : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable fun x ↦ bernoulliDiv ε (p x) (q x) := by
  have heq : (fun x ↦ bernoulliDiv ε (p x) (q x)) = fun x ↦
      (⨅ r : RatIoo01', ENNReal.ofReal
        ((ε * |p x - (r : ℝ)| + binaryKLDiv (r : ℝ) (q x)) + |ε| * (|p x| + 1))).toReal -
        |ε| * (|p x| + 1) := funext fun x ↦ bernoulliDiv_eq_rat_iInf ε (p x) (hq_mem x)
  rw [heq]
  refine (Measurable.iInf fun r : RatIoo01' ↦ Measurable.ennreal_ofReal ?_).ennreal_toReal.sub
    (measurable_const.mul (hp.norm.add measurable_const))
  simp_rw [binaryKLDiv_def]
  fun_prop

private lemma measurable_challengerObj_any {X : Type*} [MeasurableSpace X] {K : ℕ} (ε : ℝ)
    (w m θ : X → Fin K → ℝ) (hw : ∀ a, Measurable fun x ↦ w x a)
    (hm : ∀ a, Measurable fun x ↦ m x a) (hm_mem : ∀ x, m x ∈ paramSpace K)
    (hθ : ∀ a, Measurable fun x ↦ θ x a) :
    Measurable fun x ↦ challengerObj ε (w x) (m x) (θ x) := by
  have heq : (fun x ↦ challengerObj ε (w x) (m x) (θ x)) =
      fun x ↦ ∑ a : Fin K, w x a * bernoulliDiv ε (θ x a) (m x a) :=
    funext fun x ↦ challengerObj_def ε (w x) (m x) (θ x)
  rw [heq]
  exact Finset.measurable_sum _ fun a _ ↦
    (hw a).mul (measurable_bernoulliDiv_any ε (hθ a) (hm a)
      fun x ↦ mem_paramSpace_iff.mp (hm_mem x) a)

private lemma measurable_finset_sup' {E : Type*} {X : Type*} [MeasurableSpace X]
    (s : Finset E) (hs : s.Nonempty) {f : X → E → ℝ} (hf : ∀ e, Measurable fun x ↦ f x e) :
    Measurable fun x ↦ s.sup' hs (f x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.sup'_singleton]; exact hf a
  | cons a t _ hne ih => simp_rw [Finset.sup'_cons hne]; exact (hf a).max ih

/-- Measurability of `maxRegret ε` on `AoPriRun K T`. -/
theorem measurable_maxRegret {K T : ℕ} [NeZero K] (ε : ℝ) :
    Measurable (maxRegret (K := K) (T := T) ε) := by
  have hlin : ∀ (ω : AoPriRun K T) (w : Fin K → ℝ),
      (1 / (T : ℝ)) * ∑ s : Fin T,
        challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s) =
      ∑ a : Fin K, w a * ((1 / (T : ℝ)) * ∑ s : Fin T,
        bernoulliDiv ε (runChallenger ω s a) (runPrivMean ω s.val a)) := fun ω w ↦ by
    simp_rw [challengerObj_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have heq : maxRegret (K := K) (T := T) ε = fun ω ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a : Fin K ↦
        (1 / (T : ℝ)) * ∑ s : Fin T,
          bernoulliDiv ε (runChallenger ω s a) (runPrivMean ω s.val a)) -
      (1 / (T : ℝ)) * ∑ s : Fin T,
        challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s) := by
    ext ω
    rw [maxRegret_def, Set.image_congr fun w _ ↦ hlin ω w, sSup_linear_isProbDist]
  rw [heq]
  refine (measurable_finset_sup' Finset.univ Finset.univ_nonempty fun a ↦
    measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
      measurable_bernoulliDiv_any ε ((measurable_pi_apply a).comp (measurable_runChallenger s))
        (measurable_runPrivMean s.val a)
        fun ω ↦ mem_paramSpace_iff.mp (runPrivMean_mem_paramSpace ω s.val) a)).sub ?_
  exact measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
    measurable_challengerObj_any ε (fun ω ↦ runAdaWeight ε ω s.val)
      (fun ω ↦ runPrivMean ω s.val) (fun ω ↦ runChallenger ω s)
      (measurable_runAdaWeight ε s.val) (measurable_runPrivMean s.val)
      (fun ω ↦ runPrivMean_mem_paramSpace ω s.val)
      fun a ↦ (measurable_pi_apply a).comp (measurable_runChallenger s))

private abbrev RatAlt (K : ℕ) (a_hat : Fin K) :=
  {q : Fin K → ℚ // (fun a ↦ (q a : ℝ)) ∈ altForArm K a_hat}

private lemma abs_bernoulliDiv_sub_le_fst_any {ε q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (p₁ p₂ : ℝ) :
    |bernoulliDiv ε p₁ q - bernoulliDiv ε p₂ q| ≤ |ε| * |p₁ - p₂| := by
  have hbdd : ∀ p : ℝ,
      BddBelow ((fun u : ℝ ↦ ε * |p - u| + binaryKLDiv u q) '' Set.Ioo 0 1) := fun p ↦ by
    refine ⟨-|ε| * (|p| + 1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hpu : |p - u| ≤ |p| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le p, hu.2], by linarith [le_abs_self p, hu.1]⟩
    have h1 : -|ε| * (|p| + 1) ≤ ε * |p - u| :=
      (mul_le_mul_of_nonpos_left hpu (neg_nonpos.mpr (abs_nonneg ε))).trans
        (mul_le_mul_of_nonneg_right (neg_abs_le ε) (abs_nonneg _))
    linarith [binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq]
  have hone : ∀ a b : ℝ, bernoulliDiv ε a q - |ε| * |a - b| ≤ bernoulliDiv ε b q := fun a b ↦ by
    conv_rhs => rw [bernoulliDiv_def]
    refine le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    have ha : bernoulliDiv ε a q ≤ ε * |a - u| + binaryKLDiv u q := by
      rw [bernoulliDiv_def]; exact csInf_le (hbdd a) ⟨u, hu, rfl⟩
    have hdiff : ε * |a - u| - ε * |b - u| ≤ |ε| * |a - b| := calc
      ε * |a - u| - ε * |b - u| = ε * (|a - u| - |b - u|) := by ring
      _ ≤ |ε * (|a - u| - |b - u|)| := le_abs_self _
      _ = |ε| * |(|a - u| - |b - u|)| := abs_mul _ _
      _ ≤ |ε| * |a - b| := mul_le_mul_of_nonneg_left
          (by rw [show a - b = (a - u) - (b - u) by ring]
              exact abs_abs_sub_abs_le_abs_sub (a - u) (b - u)) (abs_nonneg _)
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hone p₁ p₂], by rw [abs_sub_comm]; linarith [hone p₂ p₁]⟩

private lemma abs_bernoulliDiv_le_two_mul_abs {ε p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : |bernoulliDiv ε p q| ≤ 2 * |ε| := by
  have hlow : ∀ y ∈ (fun u : ℝ ↦ ε * |p - u| + binaryKLDiv u q) '' Set.Ioo 0 1,
      -2 * |ε| ≤ y := by
    rintro _ ⟨u, hu, rfl⟩
    have hpu : |p - u| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hp.1, hu.2], by linarith [hp.2, hu.1]⟩
    have h1 : -2 * |ε| ≤ -|ε| * |p - u| := by
      have := mul_le_mul_of_nonneg_left hpu (abs_nonneg ε)
      linarith
    have h2 : -|ε| * |p - u| ≤ ε * |p - u| :=
      mul_le_mul_of_nonneg_right (neg_abs_le ε) (abs_nonneg _)
    linarith [binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq]
  have hbdd : BddBelow ((fun u : ℝ ↦ ε * |p - u| + binaryKLDiv u q) '' Set.Ioo 0 1) :=
    ⟨-2 * |ε|, hlow⟩
  have hhi : bernoulliDiv ε p q ≤ 2 * |ε| := by
    have hle : bernoulliDiv ε p q ≤ ε * |p - q| + binaryKLDiv q q := by
      rw [bernoulliDiv_def]; exact csInf_le hbdd ⟨q, hq, rfl⟩
    rw [binaryKLDiv_self, add_zero] at hle
    have hpq : |p - q| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
    have hmul : |ε| * |p - q| ≤ 2 * |ε| := by
      have := mul_le_mul_of_nonneg_left hpq (abs_nonneg ε)
      linarith
    exact hle.trans ((le_abs_self _).trans (by rw [abs_mul, abs_abs]; exact hmul))
  have hlo : -2 * |ε| ≤ bernoulliDiv ε p q := by
    rw [bernoulliDiv_def]
    exact le_csInf (Set.Nonempty.image _ ⟨q, hq⟩) hlow
  exact abs_le.mpr ⟨by linarith, hhi⟩

private lemma nonempty_ratAlt {K : ℕ} (hK : 2 ≤ K) (a_hat : Fin K) :
    Nonempty (RatAlt K a_hat) := by
  obtain ⟨θ₀, hθ₀⟩ := altForArm_nonempty hK a_hat
  obtain ⟨-, b₀, hb₀⟩ := mem_altForArm_iff.mp hθ₀
  have hb_ne : b₀ ≠ a_hat := fun h ↦ lt_irrefl _ (h ▸ hb₀)
  refine ⟨⟨fun a ↦ if a = a_hat then 1 / 4 else 3 / 4, ?_⟩⟩
  refine mem_altForArm_iff.mpr ⟨mem_paramSpace_iff.mpr fun a ↦ ?_, b₀, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp [hb_ne]; norm_num

private lemma empChallengerExponent_eq_rat_iInf {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) (a_hat : Fin K)
    (w : Fin K → ℝ) {m : Fin K → ℝ} (hm : m ∈ paramSpace K) :
    empChallengerExponent ε a_hat w m =
      (⨅ q : RatAlt K a_hat, ENNReal.ofReal
        (challengerObj ε w m (fun a ↦ (q.1 a : ℝ)) +
          2 * |ε| * ∑ a : Fin K, |w a|)).toReal -
        2 * |ε| * ∑ a : Fin K, |w a| := by
  obtain ⟨q₀⟩ := nonempty_ratAlt hK a_hat
  have : Nonempty (RatAlt K a_hat) := ⟨q₀⟩
  set B : ℝ := 2 * |ε| * ∑ a : Fin K, |w a|
  let F : (Fin K → ℝ) → ℝ := challengerObj ε w m
  have hF_nn : ∀ {θ : Fin K → ℝ}, θ ∈ altForArm K a_hat → 0 ≤ F θ + B := fun {θ} hθ ↦ by
    have hθp := (mem_altForArm_iff.mp hθ).1
    have habs : |F θ| ≤ B := by
      dsimp only [F]; rw [challengerObj_def]
      calc |∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)|
          ≤ ∑ a : Fin K, |w a * bernoulliDiv ε (θ a) (m a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin K, |w a| * (2 * |ε|) := Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_bernoulliDiv_le_two_mul_abs (mem_paramSpace_iff.mp hθp a)
                (mem_paramSpace_iff.mp hm a)) (abs_nonneg _)
        _ = B := by rw [← Finset.sum_mul, mul_comm]
    linarith [neg_abs_le (F θ)]
  have hbdd : BddBelow (F '' altForArm K a_hat) :=
    ⟨-B, by rintro _ ⟨u, hu, rfl⟩; linarith [hF_nn hu]⟩
  set I : ℝ≥0∞ := ⨅ q : RatAlt K a_hat, ENNReal.ofReal (F (fun a ↦ (q.1 a : ℝ)) + B)
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le (fun q : RatAlt K a_hat ↦ ENNReal.ofReal (F (fun a ↦ (q.1 a : ℝ)) + B)) q₀)
  rw [empChallengerExponent_def, eq_sub_iff_add_eq]
  refine le_antisymm ?_ ?_
  · have hle : ENNReal.ofReal (sInf (F '' altForArm K a_hat) + B) ≤ I := le_iInf fun q ↦
      ENNReal.ofReal_le_ofReal (add_le_add_left (csInf_le hbdd ⟨_, q.2, rfl⟩) B)
    have hnn_inf : 0 ≤ sInf (F '' altForArm K a_hat) + B := by
      have h : -B ≤ sInf (F '' altForArm K a_hat) :=
        le_csInf ((altForArm_nonempty hK a_hat).image F)
          (by rintro _ ⟨u, hu, rfl⟩; linarith [hF_nn hu])
      linarith
    simpa [ENNReal.toReal_ofReal hnn_inf] using ENNReal.toReal_mono hI_top hle
  · rw [← sub_le_iff_le_add]
    refine le_csInf ((altForArm_nonempty hK a_hat).image F) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨r_open, hr_open, hball_alt⟩ := Metric.isOpen_iff.mp (isOpen_altForArm K a_hat) θ hθ
    let L : ℝ := (|ε| + 1) * ((∑ a : Fin K, |w a|) + 1)
    have hL_pos : 0 < L := mul_pos (by positivity) (by positivity)
    let η : ℝ := min r_open (δ / L)
    have hη_pos : 0 < η := lt_min hr_open (div_pos hδ hL_pos)
    have hrat_ex : ∀ a : Fin K, ∃ qa : ℚ, |(qa : ℝ) - θ a| < η := fun a ↦ by
      obtain ⟨qa, hlo, hhi⟩ := exists_rat_btwn (show θ a - η < θ a + η by linarith)
      exact ⟨qa, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose qv hqv using hrat_ex
    have hqv_alt : (fun a ↦ (qv a : ℝ)) ∈ altForArm K a_hat := by
      refine hball_alt (Metric.mem_ball.mpr ?_)
      rw [dist_pi_lt_iff hr_open]
      intro a; rw [Real.dist_eq]
      exact (hqv a).trans_le (min_le_left _ _)
    have hdiff : F (fun a ↦ (qv a : ℝ)) - F θ < δ := by
      dsimp only [F]; rw [challengerObj_def, challengerObj_def, ← Finset.sum_sub_distrib]
      calc ∑ a : Fin K, (w a * bernoulliDiv ε (qv a : ℝ) (m a) -
              w a * bernoulliDiv ε (θ a) (m a))
          ≤ ∑ a : Fin K, |w a| * (|ε| * |(qv a : ℝ) - θ a|) :=
            (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ ↦ by
                rw [← mul_sub, abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (abs_bernoulliDiv_sub_le_fst_any (mem_paramSpace_iff.mp hm a) _ _)
                  (abs_nonneg _)))
        _ ≤ ∑ a : Fin K, |w a| * (|ε| * η) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hqv a).le (abs_nonneg _))
              (abs_nonneg _)
        _ = (|ε| * ∑ a : Fin K, |w a|) * η := by rw [← Finset.sum_mul]; ring
        _ < L * η := mul_lt_mul_of_pos_right
            (by dsimp only [L]; nlinarith [abs_nonneg ε,
              Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (w a)]) hη_pos
        _ ≤ L * (δ / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
        _ = δ := mul_div_cancel₀ δ hL_pos.ne'
    have hIq : I.toReal ≤ F (fun a ↦ (qv a : ℝ)) + B := by
      simpa [ENNReal.toReal_ofReal (hF_nn hqv_alt)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (iInf_le (fun q' : RatAlt K a_hat ↦ ENNReal.ofReal (F (fun a ↦ (q'.1 a : ℝ)) + B))
          ⟨qv, hqv_alt⟩)
    linarith

private lemma measurable_empChallengerExponent_comp {X : Type*} [MeasurableSpace X] {K : ℕ}
    (ε : ℝ) (a_hat : Fin K) (w m : X → Fin K → ℝ)
    (hw : ∀ a, Measurable fun x ↦ w x a) (hm : ∀ a, Measurable fun x ↦ m x a)
    (hm_mem : ∀ x, m x ∈ paramSpace K) :
    Measurable fun x ↦ empChallengerExponent ε a_hat (w x) (m x) := by
  by_cases hK : 2 ≤ K
  · have := nonempty_ratAlt hK a_hat
    have heq : (fun x ↦ empChallengerExponent ε a_hat (w x) (m x)) = fun x ↦
        (⨅ q : RatAlt K a_hat, ENNReal.ofReal
          (challengerObj ε (w x) (m x) (fun a ↦ (q.1 a : ℝ)) +
            2 * |ε| * ∑ a : Fin K, |w x a|)).toReal -
          2 * |ε| * ∑ a : Fin K, |w x a| :=
      funext fun x ↦ empChallengerExponent_eq_rat_iInf hK ε a_hat (w x) (hm_mem x)
    rw [heq]
    have hB : Measurable fun x ↦ 2 * |ε| * ∑ a : Fin K, |w x a| :=
      measurable_const.mul (Finset.measurable_sum _ fun a _ ↦ (hw a).norm)
    refine (Measurable.iInf fun q : RatAlt K a_hat ↦
      Measurable.ennreal_ofReal ?_).ennreal_toReal.sub hB
    exact (measurable_challengerObj_any ε w m (fun _ a ↦ (q.1 a : ℝ))
      hw hm hm_mem fun _ ↦ measurable_const).add hB
  · have hsub : Subsingleton (Fin K) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin]; omega)
    have hemp : altForArm K a_hat = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ by
      obtain ⟨-, b, hlt⟩ := mem_altForArm_iff.mp hθ
      exact lt_irrefl _ (Subsingleton.elim b a_hat ▸ hlt)
    have hzero : (fun x ↦ empChallengerExponent ε a_hat (w x) (m x)) = fun _ ↦ 0 := by
      ext x; rw [empChallengerExponent_def, hemp, Set.image_empty, Real.sInf_empty]
    rw [hzero]; exact measurable_const

/-- Measurability of `minRegret ε` on `AoPriRun K T`. -/
theorem measurable_minRegret {K T : ℕ} [NeZero K] (ε : ℝ) :
    Measurable (minRegret (K := K) (T := T) ε) := by
  have heq : minRegret (K := K) (T := T) ε = fun ω ↦
      (1 / (T : ℝ)) * ∑ s : Fin T,
        challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s) -
      (1 / (T : ℝ)) * ∑ s : Fin T,
        empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
          (runPrivMean ω s.val) := funext fun ω ↦ minRegret_def ε ω
  rw [heq]
  refine (measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
    measurable_challengerObj_any ε (fun ω ↦ runAdaWeight ε ω s.val)
      (fun ω ↦ runPrivMean ω s.val) (fun ω ↦ runChallenger ω s)
      (measurable_runAdaWeight ε s.val) (measurable_runPrivMean s.val)
      (fun ω ↦ runPrivMean_mem_paramSpace ω s.val)
      fun a ↦ (measurable_pi_apply a).comp (measurable_runChallenger s))).sub ?_
  refine measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ ?_)
  exact measurable_from_fintype_addCommMonoid
    (g := fun ω : AoPriRun K T ↦ bestArm (runPrivMean ω s.val))
    (measurable_bestArm.comp (Measurable.of_eval fun a ↦ measurable_runPrivMean s.val a))
    (f := fun ω a_hat ↦ empChallengerExponent ε a_hat (runAdaWeight ε ω s.val)
      (runPrivMean ω s.val))
    fun a_hat ↦ measurable_empChallengerExponent_comp ε a_hat
      (fun ω ↦ runAdaWeight ε ω s.val) (fun ω ↦ runPrivMean ω s.val)
      (measurable_runAdaWeight ε s.val) (measurable_runPrivMean s.val)
      fun ω ↦ runPrivMean_mem_paramSpace ω s.val

/-! ### 3. Lemma I.8.1: AdaHedge Regret Bound for $R_T^{\max}$ -/

/-- Exact identity $R_T^{\max} = (\varepsilon / T) \, R_T^{\mathrm{ah}}$ relating `maxRegret` to
the external regret of `adaHedgeForecaster` on `runAdaLossSeq ε ω`. -/
theorem maxRegret_eq_mul_externalRegret {K T : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    (ω : AoPriRun K T) :
    maxRegret ε ω =
      (ε / (T : ℝ)) *
        ProbabilityTheory.externalRegret (runAdaLossSeq ε ω)
          (ProbabilityTheory.adaHedgeForecaster (runAdaLossSeq ε ω)) T := by
  have hdiv_loss : ∀ (s : Fin T) (a : Fin K),
      bernoulliDiv ε (runChallenger ω s a) (runPrivMean ω s.val a) =
        ε * (1 - runAdaLossSeq ε ω s.val a) := fun s a ↦ by
    rw [runAdaLossSeq_apply_lt ε ω s.isLt a, adaLoss_of_pos hε]
    field_simp [hε.ne']; ring
  have hsum_fin_eq_range : ∀ f : ℕ → ℝ, (∑ s : Fin T, f s.val) = ∑ s ∈ Finset.range T, f s :=
    fun f ↦ Finset.sum_bij (fun (s : Fin T) _ ↦ s.val)
      (fun s _ ↦ Finset.mem_range.mpr s.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hlin : ∀ w : Fin K → ℝ,
      (1 / (T : ℝ)) * ∑ s : Fin T,
        challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s) =
      ∑ a : Fin K, w a * ((1 / (T : ℝ)) * ∑ s : Fin T,
        bernoulliDiv ε (runChallenger ω s a) (runPrivMean ω s.val a)) := fun w ↦ by
    simp_rw [challengerObj_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have harm_sum : ∀ a : Fin K,
      (1 / (T : ℝ)) * (∑ s : Fin T,
        bernoulliDiv ε (runChallenger ω s a) (runPrivMean ω s.val a)) =
      (1 / (T : ℝ)) * ((T : ℝ) * ε) -
        (ε / (T : ℝ)) * ProbabilityTheory.cumExpertLoss (runAdaLossSeq ε ω) T a := fun a ↦ by
    simp_rw [hdiv_loss, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      hsum_fin_eq_range (fun s ↦ runAdaLossSeq ε ω s a), ← ProbabilityTheory.cumExpertLoss_def]
    ring
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun a : Fin K ↦
      (1 / (T : ℝ)) * ((T : ℝ) * ε) -
        (ε / (T : ℝ)) * ProbabilityTheory.cumExpertLoss (runAdaLossSeq ε ω) T a) =
      (1 / (T : ℝ)) * ((T : ℝ) * ε) -
        (ε / (T : ℝ)) * Finset.univ.inf' Finset.univ_nonempty
          (ProbabilityTheory.cumExpertLoss (runAdaLossSeq ε ω) T) := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · have hle := Finset.inf'_le (ProbabilityTheory.cumExpertLoss (runAdaLossSeq ε ω) T)
        (Finset.mem_univ a)
      linarith [mul_le_mul_of_nonneg_left hle (div_nonneg hε.le (Nat.cast_nonneg T))]
    · obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (ProbabilityTheory.cumExpertLoss (runAdaLossSeq ε ω) T)
      rw [ha₀]
      exact Finset.le_sup' (fun a : Fin K ↦ (1 / (T : ℝ)) * ((T : ℝ) * ε) -
        (ε / (T : ℝ)) * ProbabilityTheory.cumExpertLoss (runAdaLossSeq ε ω) T a)
        (Finset.mem_univ a₀)
  have hlearn_eq : (1 / (T : ℝ)) * (∑ s : Fin T,
        challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s)) =
      (1 / (T : ℝ)) * ((T : ℝ) * ε) -
        (ε / (T : ℝ)) * ProbabilityTheory.cumLearnerLoss (runAdaLossSeq ε ω)
          (ProbabilityTheory.adaHedgeForecaster (runAdaLossSeq ε ω)) T := by
    have hstep : ∀ s : Fin T,
        challengerObj ε (runAdaWeight ε ω s.val) (runPrivMean ω s.val) (runChallenger ω s) =
          ε - ε * ∑ a : Fin K,
            (ProbabilityTheory.adaHedgeForecaster (runAdaLossSeq ε ω) s.val a).toReal *
              runAdaLossSeq ε ω s.val a := fun s ↦ by
      rw [challengerObj_def]
      simp_rw [hdiv_loss s, show ∀ a : Fin K, runAdaWeight ε ω s.val a *
          (ε * (1 - runAdaLossSeq ε ω s.val a)) =
          ε * runAdaWeight ε ω s.val a -
            ε * (runAdaWeight ε ω s.val a * runAdaLossSeq ε ω s.val a) from fun _ ↦ by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, (isProbDist_runAdaWeight ε ω s.val).sum_eq_one,
        mul_one, runAdaWeight_def]
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum,
      hsum_fin_eq_range (fun s ↦ ∑ a : Fin K,
        (ProbabilityTheory.adaHedgeForecaster (runAdaLossSeq ε ω) s a).toReal *
          runAdaLossSeq ε ω s a),
      ← ProbabilityTheory.cumLearnerLoss_def]
    ring
  rw [maxRegret_def, Set.image_congr fun w _ ↦ hlin w, sSup_linear_isProbDist]
  simp_rw [harm_sum]
  rw [hsup_eq, hlearn_eq, ProbabilityTheory.externalRegret_def]
  ring

/-- Nonnegativity of `maxRegret ε ω` for every $\varepsilon \ge 0$ and trajectory $\omega$. -/
theorem maxRegret_nonneg {K T : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε) (ω : AoPriRun K T) :
    0 ≤ maxRegret ε ω := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · have hdiv0 : ∀ (p : ℝ) {q : ℝ}, q ∈ Set.Ioo (0 : ℝ) 1 → bernoulliDiv 0 p q = 0 :=
      fun p {q} hq ↦ le_antisymm (by
        rw [bernoulliDiv_def]
        have hbdd : BddBelow ((fun u : ℝ ↦ (0 : ℝ) * |p - u| + binaryKLDiv u q) '' Set.Ioo 0 1) :=
          ⟨0, by rintro _ ⟨u, hu, rfl⟩
                 simpa using binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq⟩
        exact (csInf_le hbdd ⟨q, hq, rfl⟩).trans_eq (by simp [binaryKLDiv_self]))
        (bernoulliDiv_nonneg le_rfl hq p)
    have hobj0 : ∀ (w : Fin K → ℝ) (s : Fin T),
        challengerObj 0 w (runPrivMean ω s.val) (runChallenger ω s) = 0 := fun w s ↦ by
      rw [challengerObj_def]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [hdiv0 _ (mem_paramSpace_iff.mp (runPrivMean_mem_paramSpace ω s.val) a), mul_zero]
    rw [maxRegret_def]
    simp_rw [hobj0, Finset.sum_const_zero, mul_zero, sub_zero]
    have hne : {w : Fin K → ℝ | IsProbDist w}.Nonempty := ⟨_, isProbDist_ite_eq 0⟩
    rw [hne.image_const, csSup_singleton]
  · rw [maxRegret_eq_mul_externalRegret hε_pos ω]
    exact mul_nonneg (div_nonneg hε_pos.le (Nat.cast_nonneg T))
      (ProbabilityTheory.externalRegret_adaHedge_nonneg _ T)

/-- On `goodEvent2 K T` for $\varepsilon > 0$ and $T \ge 1$,
$R_T^{\max} \le \varepsilon \bigl(\sqrt{(\log K)/T} + \frac{4 \log K}{3 T} + \frac{2}{T}\bigr)$. -/
theorem maxRegret_le {K T : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε) (hT : 1 ≤ T)
    {ω : AoPriRun K T} (hω : ω ∈ goodEvent2 K T) :
    maxRegret ε ω ≤
      ε * (Real.sqrt (Real.log K / (T : ℝ)) + 4 * Real.log K / (3 * (T : ℝ)) + 2 / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hloss_Icc : ∀ s < T, ∀ a : Fin K, runAdaLossSeq ε ω s a ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs a
    rw [runAdaLossSeq_apply_lt ε ω hs a]
    exact adaLoss_mem_Icc hε
      (mem_Icc_of_mem_paramSpace (runChallenger_mem_paramSpace_of_goodEvent2 hω ⟨s, hs⟩))
      (runPrivMean_mem_paramSpace ω s) a
  have hreg := ProbabilityTheory.externalRegret_adaHedge_le_rooij hloss_Icc
  rw [Fintype.card_fin] at hreg
  have hsqrt_eq : Real.sqrt ((T : ℝ) * Real.log K) / (T : ℝ) =
      Real.sqrt (Real.log K / (T : ℝ)) := by
    have hlog : 0 ≤ Real.log K :=
      Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K))
    rw [div_eq_mul_inv, ← Real.sqrt_sq (inv_nonneg.mpr hT_pos.le),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hT_pos.ne']
  rw [maxRegret_eq_mul_externalRegret hε ω,
    show (ε / (T : ℝ)) *
        ProbabilityTheory.externalRegret (runAdaLossSeq ε ω)
          (ProbabilityTheory.adaHedgeForecaster (runAdaLossSeq ε ω)) T =
      ε * (ProbabilityTheory.externalRegret (runAdaLossSeq ε ω)
        (ProbabilityTheory.adaHedgeForecaster (runAdaLossSeq ε ω)) T / (T : ℝ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  have hdiv := div_le_div_of_nonneg_right hreg hT_pos.le
  have hrhs : (Real.sqrt ((T : ℝ) * Real.log K) + 4 / 3 * Real.log K + 2) / (T : ℝ) =
      Real.sqrt (Real.log K / (T : ℝ)) + 4 * Real.log K / (3 * (T : ℝ)) + 2 / (T : ℝ) := by
    rw [add_div, add_div, hsqrt_eq]; ring
  exact hrhs ▸ hdiv

/-- Along any trajectory sequence eventually belonging to `goodEvent2 K T`,
`maxRegret ε (ω_seq T) → 0` as $T \to \infty$. -/
theorem tendsto_maxRegret_zero {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    (ω_seq : (T : ℕ) → AoPriRun K T) (hω : ∀ᶠ T in atTop, ω_seq T ∈ goodEvent2 K T) :
    Tendsto (fun T : ℕ ↦ maxRegret ε (ω_seq T)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv_log : Tendsto (fun T : ℕ ↦ Real.log K / (T : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul (Real.log K)
  have hsqrt : Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log K / (T : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_log
  have hlin1 : Tendsto (fun T : ℕ ↦ 4 * Real.log K / (3 * (T : ℝ))) atTop (𝓝 0) := by
    have : (fun T : ℕ ↦ 4 * Real.log K / (3 * (T : ℝ))) =
        fun T : ℕ ↦ (4 * Real.log K / 3) * (T : ℝ)⁻¹ := by ext T; ring
    rw [this]; simpa using hinv.const_mul (4 * Real.log K / 3)
  have hlin2 : Tendsto (fun T : ℕ ↦ 2 / (T : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  have hup : Tendsto (fun T : ℕ ↦
      ε * (Real.sqrt (Real.log K / (T : ℝ)) + 4 * Real.log K / (3 * (T : ℝ)) + 2 / (T : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((hsqrt.add hlin1).add hlin2).const_mul ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun T ↦ maxRegret_nonneg hε.le (ω_seq T)) ?_
  filter_upwards [eventually_ge_atTop 1, hω] with T hT hωT
  exact maxRegret_le hε hT hωT

/-! ### 4. Lemma I.8.2: Gibbs Bias & Martingale Concentration -/

private lemma challengerGibbsPartition_eq {K : ℕ} (ε β : ℝ) (a_hat : Fin K) (w m : Fin K → ℝ) :
    challengerGibbsPartition ε β a_hat w m =
      ∫ θ in altForArm K a_hat, Real.exp (-β * challengerObj ε w m θ) := rfl

/-- Deterministic Gibbs bias bound: for $K \ge 2$, $\varepsilon > 0$, $\beta_t > 2$,
$w \in \Delta_{[K]}$, and $m \in \Theta$,
$\mathbb{E}_{\theta \sim q_t}[F(\theta)] - \tilde{G}(w) \le
(\varepsilon K + K \log \beta_t + (K + 2) \log 2) / \beta_t$. -/
theorem challengerGibbs_expectation_sub_le {K : ℕ} (hK : 2 ≤ K) {ε β_t : ℝ} (hε : 0 < ε)
    (hβ : 2 < β_t) (a_hat : Fin K) {w m : Fin K → ℝ} (hw : IsProbDist w)
    (hm : m ∈ paramSpace K) :
    (∫ θ, challengerObj ε w m θ ∂challengerGibbsMeasure hK ε β_t a_hat w m) -
        empChallengerExponent ε a_hat w m ≤
      (ε * (K : ℝ) + (K : ℝ) * Real.log β_t + ((K : ℝ) + 2) * Real.log 2) / β_t := by
  have hβ_pos : 0 < β_t := by linarith
  obtain ⟨θ_min, hθ_min, hF_min⟩ :=
    exists_mem_closedAltForArm_challengerObj_eq hK hε.le a_hat hw hm
  obtain ⟨hθ_Icc, b, hb_ne, hb_ge⟩ := mem_closedAltForArm_iff.mp hθ_min
  let r : ℝ := 1 / β_t
  have hr_pos : 0 < r := one_div_pos.mpr hβ_pos
  have hr_half : r < 1 / 2 := by
    dsimp only [r]; rw [div_lt_div_iff₀ hβ_pos (by norm_num)]; linarith
  let p : Fin K → ℝ := fun j ↦ max 0 (θ_min j - r)
  let q : Fin K → ℝ := fun j ↦ min 1 (θ_min j + r)
  have hpq_len : ∀ j : Fin K, r ≤ q j - p j := fun j ↦ by
    dsimp only [p, q]
    rcases le_total 0 (θ_min j - r) with hpj | hpj <;>
      rcases le_total 1 (θ_min j + r) with hqj | hqj <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, *] <;>
      linarith [(hθ_Icc j).1, (hθ_Icc j).2]
  have hp_le : p a_hat ≤ p b := max_le_max_left 0 (by linarith)
  have hq_le : q a_hat ≤ q b := min_le_min_left 1 (by linarith)
  let lo : Fin K → ℝ := fun j ↦
    if j = a_hat then p j else if j = b then (p j + 3 * q j) / 4 else p j
  let hi : Fin K → ℝ := fun j ↦
    if j = a_hat then (3 * p j + q j) / 4 else if j = b then q j else (p j + q j) / 2
  have hlen_pos : ∀ j : Fin K, 0 < hi j - lo j := fun j ↦ by
    dsimp only [lo, hi]
    by_cases hja : j = a_hat
    · simp only [hja, ↓reduceIte]; linarith [hpq_len a_hat]
    · by_cases hjb : j = b
      · simp only [hjb, hb_ne, ↓reduceIte]; linarith [hpq_len b]
      · simp only [hja, hjb, ↓reduceIte]; linarith [hpq_len j]
  let B : Set (Fin K → ℝ) := Set.univ.pi fun j ↦ Set.Ioo (lo j) (hi j)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_sub_alt : B ⊆ altForArm K a_hat := fun θ hθ ↦ by
    refine mem_altForArm_iff.mpr ⟨mem_paramSpace_iff.mpr fun j ↦ ?_, b, ?_⟩
    · have hj := hθ j trivial
      have hplo : 0 ≤ lo j := by
        dsimp only [lo]; split_ifs <;>
          linarith [le_max_left 0 (θ_min j - r), hpq_len j]
      have hhiq : hi j ≤ 1 := by
        dsimp only [hi]; split_ifs <;>
          linarith [min_le_left 1 (θ_min j + r), hpq_len j]
      exact ⟨hplo.trans_lt hj.1, hj.2.trans_le hhiq⟩
    · have ha := hθ a_hat trivial; have hb_mem := hθ b trivial
      have hlo_b : lo b = (p b + 3 * q b) / 4 := by simp [lo, hb_ne]
      have hhi_a : hi a_hat = (3 * p a_hat + q a_hat) / 4 := by simp [hi]
      rw [Set.mem_Ioo, hhi_a] at ha
      rw [Set.mem_Ioo, hlo_b] at hb_mem
      linarith [hpq_len a_hat]
  have hB_F_le : ∀ θ ∈ B,
      challengerObj ε w m θ ≤ empChallengerExponent ε a_hat w m + ε * (K : ℝ) * r := by
    intro θ hθ
    have hcoord : ∀ j : Fin K, |θ j - θ_min j| ≤ r := fun j ↦ by
      have hj := hθ j trivial
      have hplo : p j ≤ lo j := by
        dsimp only [lo]; split_ifs <;> linarith [hpq_len j]
      have hhiq : hi j ≤ q j := by
        dsimp only [hi]; split_ifs <;> linarith [hpq_len j]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [hj.2, hhiq, min_le_right 1 (θ_min j + r)],
         by linarith [hj.1, hplo, le_max_right 0 (θ_min j - r)]⟩
    have hlip := abs_challengerObj_sub_le_l1 hε.le hw.nonneg (fun a ↦ (hw.mem_Icc a).2) hm θ θ_min
    have hsum : ε * ∑ j : Fin K, |θ j - θ_min j| ≤ ε * (K : ℝ) * r := by
      calc ε * ∑ j : Fin K, |θ j - θ_min j|
          ≤ ε * ∑ _ : Fin K, r := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ hcoord j) hε.le
        _ = ε * (K : ℝ) * r := by simp [mul_assoc]
    linarith [le_abs_self (challengerObj ε w m θ - challengerObj ε w m θ_min)]
  have hB_vol : r ^ K / (2 : ℝ) ^ (K + 2) ≤ volume.real B := by
    have hvol_eq : volume B = ENNReal.ofReal (∏ j : Fin K, (hi j - lo j)) := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi,
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hlen_pos j).le]
      exact Finset.prod_congr rfl fun j _ ↦ Real.volume_Ioo
    rw [measureReal_def, hvol_eq,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (hlen_pos j).le)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a_hat),
      ← Finset.mul_prod_erase (Finset.univ.erase a_hat) _
        (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b⟩)]
    have ha_len : r / 4 ≤ hi a_hat - lo a_hat := by
      simp only [lo, hi, ↓reduceIte]; linarith [hpq_len a_hat]
    have hb_len : r / 4 ≤ hi b - lo b := by
      simp only [lo, hi, hb_ne, ↓reduceIte]; linarith [hpq_len b]
    have hrest : (r / 2) ^ ((Finset.univ.erase a_hat).erase b).card ≤
        ∏ j ∈ (Finset.univ.erase a_hat).erase b, (hi j - lo j) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ le_of_lt (half_pos hr_pos)) fun j hj ↦ ?_
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      have hja : j ≠ a_hat := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp only [lo, hi, hja, hjb, ↓reduceIte]; linarith [hpq_len j]
    have hcard : ((Finset.univ.erase a_hat).erase b).card = K - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a_hat), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard] at hrest
    obtain ⟨d, hd⟩ : ∃ d, K = d + 2 := ⟨K - 2, by omega⟩
    have hprod_ge : (r / 4) * ((r / 4) * (r / 2) ^ (K - 2)) ≤
        (hi a_hat - lo a_hat) *
          ((hi b - lo b) * ∏ j ∈ (Finset.univ.erase a_hat).erase b, (hi j - lo j)) :=
      mul_le_mul ha_len (mul_le_mul hb_len hrest (by positivity) (hlen_pos b).le)
        (by positivity) (hlen_pos a_hat).le
    have halg : r ^ K / (2 : ℝ) ^ (K + 2) = (r / 4) * ((r / 4) * (r / 2) ^ (K - 2)) := by
      subst hd; simp only [Nat.add_sub_cancel, div_pow, pow_add]; ring
    exact halg.trans_le hprod_ge
  -- Partition function lower bound
  set Z := challengerGibbsPartition ε β_t a_hat w m
  have hZ_pos : 0 < Z := challengerGibbsPartition_pos hK hε.le hβ_pos.le a_hat hw.nonneg hm
  let g_exp : (Fin K → ℝ) → ℝ := fun θ ↦ Real.exp (-β_t * challengerObj ε w m θ)
  have hg_cont : Continuous g_exp :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_challengerObj hε.le w hm))
  have hfin_alt : IsFiniteMeasure (volume.restrict (altForArm K a_hat)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_altForArm_lt_top K a_hat⟩
  have hg_int_alt : IntegrableOn g_exp (altForArm K a_hat) volume :=
    Integrable.of_mem_Icc 0 1 hg_cont.aestronglyMeasurable.aemeasurable
      (ae_restrict_of_forall_mem (measurableSet_altForArm K a_hat) fun θ _ ↦
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (by nlinarith [challengerObj_nonneg hε.le hw.nonneg hm θ])⟩)
  have hB_fin : volume B < ⊤ :=
    (measure_mono hB_sub_alt).trans_lt (volume_altForArm_lt_top K a_hat)
  have hZ_ge : (r ^ K / (2 : ℝ) ^ (K + 2)) *
      Real.exp (-β_t * (empChallengerExponent ε a_hat w m + ε * (K : ℝ) * r)) ≤ Z := by
    let c_exp := Real.exp (-β_t * (empChallengerExponent ε a_hat w m + ε * (K : ℝ) * r))
    have h1 : volume.real B * c_exp ≤ ∫ θ in B, g_exp θ := by
      simpa [setIntegral_const, smul_eq_mul] using
        setIntegral_mono_on (integrableOn_const hB_fin.ne) (hg_int_alt.mono_set hB_sub_alt) hB_meas
          fun θ hθ ↦ Real.exp_le_exp.mpr (by nlinarith [hB_F_le θ hθ])
    have h2 : ∫ θ in B, g_exp θ ≤ Z := by
      rw [show Z = challengerGibbsPartition ε β_t a_hat w m from rfl, challengerGibbsPartition_eq]
      exact setIntegral_mono_set hg_int_alt
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hB_sub_alt.eventuallySubset
    exact (mul_le_mul_of_nonneg_right hB_vol (Real.exp_pos _).le).trans (h1.trans h2)
  -- Entropy / `1 + y ≤ exp y` inequality under `volume.restrict (altForArm K a_hat)`
  let ν := volume.restrict (altForArm K a_hat)
  let q_dens : (Fin K → ℝ) → ℝ := fun θ ↦ g_exp θ / Z
  have hq_int : Integrable q_dens ν := hg_int_alt.div_const Z
  have hq_int_eq_one : ∫ θ, q_dens θ ∂ν = 1 := by
    dsimp only [q_dens, ν]
    rw [integral_div, ← challengerGibbsPartition_eq, div_self hZ_pos.ne']
  have hF_int_q : Integrable (fun θ ↦ q_dens θ * challengerObj ε w m θ) ν := by
    have hcont_qF : Continuous fun θ ↦ q_dens θ * challengerObj ε w m θ :=
      (hg_cont.div_const Z).mul (continuous_challengerObj hε.le w hm)
    refine Integrable.of_mem_Icc 0 (ε / Z) hcont_qF.aestronglyMeasurable.aemeasurable
      (ae_restrict_of_forall_mem (measurableSet_altForArm K a_hat) fun θ hθ ↦ ?_)
    have hF_Icc := challengerObj_mem_Icc hε.le hw hm (mem_altForArm_iff.mp hθ).1
    have hq_le : q_dens θ ≤ 1 / Z := div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith [hF_Icc.1])) hZ_pos.le
    exact ⟨mul_nonneg (div_nonneg (Real.exp_pos _).le hZ_pos.le) hF_Icc.1,
      (mul_le_mul hq_le hF_Icc.2 hF_Icc.1 (by positivity)).trans_eq (by ring)⟩
  have hexp_F_eq : (∫ θ, challengerObj ε w m θ ∂challengerGibbsMeasure hK ε β_t a_hat w m) =
      ∫ θ, q_dens θ * challengerObj ε w m θ ∂ν := by
    rw [challengerGibbsMeasure_eq_withDensity hK hε.le hβ_pos.le a_hat hw.nonneg hm]
    have hd_meas : Measurable fun θ : Fin K → ℝ ↦ ENNReal.ofReal (q_dens θ) :=
      (hg_cont.div_const Z).measurable.ennreal_ofReal
    have hd_lt : ∀ᵐ θ ∂ν, ENNReal.ofReal (q_dens θ) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    change (∫ θ, challengerObj ε w m θ ∂ν.withDensity (fun θ ↦ ENNReal.ofReal (q_dens θ))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), smul_eq_mul]
  have hpointwise : ∀ θ : Fin K → ℝ,
      β_t * (q_dens θ * challengerObj ε w m θ) + Real.log Z * q_dens θ ≤ 1 - q_dens θ := fun θ ↦ by
    let y := β_t * challengerObj ε w m θ + Real.log Z
    have hq_exp : q_dens θ = Real.exp (-y) := by
      have hy_neg : -y = -β_t * challengerObj ε w m θ - Real.log Z := by dsimp only [y]; ring
      dsimp only [q_dens, g_exp]
      rw [hy_neg, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hZ_pos, div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) (Real.exp_pos (-y)).le
    have hprod1 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hprod1] at h1
    rw [hq_exp]; dsimp only [y] at h1 ⊢; linarith
  have hint_lhs : Integrable (fun θ ↦
      β_t * (q_dens θ * challengerObj ε w m θ) + Real.log Z * q_dens θ) ν :=
    (hF_int_q.const_mul β_t).add (hq_int.const_mul (Real.log Z))
  have hint_rhs : Integrable (fun θ ↦ 1 - q_dens θ) ν :=
    (integrable_const (1 : ℝ)).sub hq_int
  have hint_le := integral_mono hint_lhs hint_rhs hpointwise
  rw [integral_add (hF_int_q.const_mul β_t) (hq_int.const_mul (Real.log Z)),
    integral_const_mul, integral_const_mul, hq_int_eq_one, mul_one,
    integral_sub (integrable_const (1 : ℝ)) hq_int, integral_const, smul_eq_mul, mul_one,
    hq_int_eq_one, ← hexp_F_eq] at hint_le
  have hν_le_one : ν.real Set.univ ≤ 1 := (measureReal_restrict_altForArm_mem_Icc hK a_hat).2
  have hE_le_neg_logZ :
      β_t * (∫ θ, challengerObj ε w m θ ∂challengerGibbsMeasure hK ε β_t a_hat w m) ≤
        -Real.log Z := by linarith
  -- Take logarithm of `hZ_ge`
  have hlhs_pos : 0 < (r ^ K / (2 : ℝ) ^ (K + 2)) *
      Real.exp (-β_t * (empChallengerExponent ε a_hat w m + ε * (K : ℝ) * r)) :=
    mul_pos (div_pos (pow_pos hr_pos K) (by positivity)) (Real.exp_pos _)
  have hlog_Z := Real.log_le_log hlhs_pos hZ_ge
  have hr_mul : β_t * r = 1 := mul_one_div_cancel hβ_pos.ne'
  have hlog_lhs : Real.log ((r ^ K / (2 : ℝ) ^ (K + 2)) *
      Real.exp (-β_t * (empChallengerExponent ε a_hat w m + ε * (K : ℝ) * r))) =
      -(K : ℝ) * Real.log β_t - ((K : ℝ) + 2) * Real.log 2 -
        β_t * empChallengerExponent ε a_hat w m - ε * (K : ℝ) := by
    rw [Real.log_mul (div_pos (pow_pos hr_pos K) (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_div (pow_pos hr_pos K).ne' (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp]
    have hlog_r : Real.log r = -Real.log β_t := by dsimp only [r]; rw [one_div, Real.log_inv]
    rw [hlog_r, Nat.cast_add, Nat.cast_ofNat,
      show -β_t * (empChallengerExponent ε a_hat w m + ε * (K : ℝ) * r) =
        -β_t * empChallengerExponent ε a_hat w m - ε * (K : ℝ) * (β_t * r) by ring,
      hr_mul]
    ring
  rw [hlog_lhs] at hlog_Z
  rw [le_div_iff₀ hβ_pos]
  linarith

/-- Nonnegativity of `minRegret ε ω` on `goodEvent2 K T` when $\varepsilon \ge 0$. -/
theorem minRegret_nonneg {K T : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {ω : AoPriRun K T} (hω : ω ∈ goodEvent2 K T) :
    0 ≤ minRegret ε ω := by
  rw [minRegret_def, sub_nonneg]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
  exact empChallengerExponent_le_challengerObj hε (isProbDist_runAdaWeight ε ω s.val).nonneg
    (runPrivMean_mem_paramSpace ω s.val) ((mem_goodEvent2_iff.mp hω).2.1 s)

private lemma tendsto_cesaro_zero {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ n ∈ Finset.range T, v n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (δ / 2) (half_pos hδ)
  let S : ℝ := ∑ n ∈ Finset.range N, |v n|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max (N + 1) (Nat.ceil (2 * S / δ) + 1), fun T hT ↦ ?_⟩
  have hNT : N ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_gt : 2 * S / δ < (T : ℝ) :=
    (Nat.le_ceil _).trans_lt
      (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_max_le_right hT))
  have hST : S / (T : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hT_pos]; rw [div_lt_iff₀ hδ] at hT_gt; linarith
  have hpoint : ∀ n : ℕ, |v n| ≤ (if n < N then |v n| else 0) + δ / 2 := fun n ↦ by
    by_cases hn : n < N
    · rw [ite_eq_left hn]; linarith
    · rw [ite_eq_right hn]
      have hd := hN n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero] at hd; linarith
  have hfilt : (Finset.range T).filter (· < N) = Finset.range N := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
  calc (1 / (T : ℝ)) * |∑ n ∈ Finset.range T, v n|
      ≤ (1 / (T : ℝ)) * ∑ n ∈ Finset.range T, |v n| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (T : ℝ)) * ∑ n ∈ Finset.range T, ((if n < N then |v n| else 0) + δ / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpoint n) (by positivity)
    _ = S / (T : ℝ) + δ / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilt, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        change (1 / (T : ℝ)) * (S + (T : ℝ) * (δ / 2)) = S / (T : ℝ) + δ / 2
        field_simp [hT_pos.ne']
    _ < δ := by linarith

private noncomputable def gibbsBiasBound (K : ℕ) (ε : ℝ) (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  @ite _ (2 < β t) (Classical.dec _)
    ((ε * (K : ℝ) + (K : ℝ) * Real.log (β t) + ((K : ℝ) + 2) * Real.log 2) / β t) ε

private lemma tendsto_gibbsBiasBound_zero (K : ℕ) (ε : ℝ) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) :
    Tendsto (fun s : ℕ ↦ gibbsBiasBound K ε β (s + 1)) atTop (𝓝 0) := by
  have hβ1 : Tendsto (fun s : ℕ ↦ β (s + 1)) atTop atTop :=
    hβ.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun s : ℕ ↦ (β (s + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hβ1
  have hlog_div : Tendsto (fun s : ℕ ↦ Real.log (β (s + 1)) / β (s + 1)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hbase.comp hβ1
  have hmain : Tendsto (fun s : ℕ ↦
      (ε * (K : ℝ) + (K : ℝ) * Real.log (β (s + 1)) + ((K : ℝ) + 2) * Real.log 2) / β (s + 1))
      atTop (𝓝 0) := by
    have heq : (fun s : ℕ ↦
        (ε * (K : ℝ) + (K : ℝ) * Real.log (β (s + 1)) +
          ((K : ℝ) + 2) * Real.log 2) / β (s + 1)) =
        fun s : ℕ ↦ (ε * (K : ℝ)) * (β (s + 1))⁻¹ +
          (K : ℝ) * (Real.log (β (s + 1)) / β (s + 1)) +
          (((K : ℝ) + 2) * Real.log 2) * (β (s + 1))⁻¹ := by ext s; ring
    rw [heq]
    simpa using ((hinv.const_mul (ε * (K : ℝ))).add (hlog_div.const_mul (K : ℝ))).add
      (hinv.const_mul (((K : ℝ) + 2) * Real.log 2))
  refine hmain.congr' ?_
  filter_upwards [hβ1.eventually_gt_atTop 2] with s hs
  exact (ite_eq_left hs).symm

private lemma stepGibbsBias_le {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (β : ℕ → ℝ)
    (t : ℕ) (a_hat : Fin K) {w m : Fin K → ℝ} (hw : IsProbDist w) (hm : m ∈ paramSpace K) :
    (∫ θ, challengerObj ε w m θ ∂challengerGibbsMeasure hK ε (β t) a_hat w m) -
        empChallengerExponent ε a_hat w m ≤
      gibbsBiasBound K ε β t := by
  dsimp only [gibbsBiasBound]
  by_cases hβt : 2 < β t
  · rw [ite_eq_left hβt]
    exact challengerGibbs_expectation_sub_le hK hε hβt a_hat hw hm
  · rw [ite_eq_right hβt]
    have hG := empChallengerExponent_nonneg hε.le a_hat hw.nonneg hm
    have hae_param : ∀ᵐ θ ∂challengerGibbsMeasure hK ε (β t) a_hat w m, θ ∈ paramSpace K :=
      ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_paramSpace K)).mpr
        (challengerGibbsMeasure_paramSpace hK ε (β t) a_hat w m))
    have hae_Icc : ∀ᵐ θ ∂challengerGibbsMeasure hK ε (β t) a_hat w m,
        challengerObj ε w m θ ∈ Set.Icc (0 : ℝ) ε :=
      hae_param.mono fun θ hθ ↦ challengerObj_mem_Icc hε.le hw hm hθ
    have hint : Integrable (challengerObj ε w m)
        (challengerGibbsMeasure hK ε (β t) a_hat w m) :=
      Integrable.of_mem_Icc 0 ε
        (continuous_challengerObj hε.le w hm).aestronglyMeasurable.aemeasurable hae_Icc
    have hE_le :
        (∫ θ, challengerObj ε w m θ ∂challengerGibbsMeasure hK ε (β t) a_hat w m) ≤ ε := by
      have hle := integral_mono_ae hint (integrable_const ε) (hae_Icc.mono fun _ h ↦ h.2)
      simpa using hle
    linarith

private noncomputable def chalMartingaleSum {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ) (β : ℕ → ℝ)
    (T : ℕ) (u : AoPriRun K T) : ℝ :=
  ∑ s : Fin T,
    (challengerObj ε (runAdaWeight ε u s.val) (runPrivMean u s.val) (runChallenger u s) -
      ∫ θ, challengerObj ε (runAdaWeight ε u s.val) (runPrivMean u s.val) θ
        ∂challengerGibbsMeasure hK ε (β (s.val + 1)) (bestArm (runPrivMean u s.val))
          (runAdaWeight ε u s.val) (runPrivMean u s.val))

/-- On any probability space $(\Omega, P)$ equipped with measurable projections
`proj T : Ω → AoPriRun K T` having marginal law `aoPriMeasure hK ε α β θ_star T`, if $K \ge 2$,
$\varepsilon > 0$, and $\beta_t \to \infty$, then `minRegret ε (proj T ω) → 0` almost surely as
$T \to \infty$. -/
theorem ae_tendsto_minRegret_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} {β : ℕ → ℝ} {θ_star : Fin K → ℝ}
    (proj : (T : ℕ) → Ω → AoPriRun K T)
    (hproj_meas : ∀ T, Measurable (proj T))
    (hproj_map : ∀ T, P.map (proj T) = aoPriMeasure hK ε α β θ_star T)
    (hε : 0 < ε) (hβ : Tendsto β atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ minRegret ε (proj T ω)) atTop (𝓝 0) := by
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have h0 := congrArg (fun μ ↦ μ Set.univ) (hproj_map 0)
    rw [Measure.map_apply (hproj_meas 0) MeasurableSet.univ, Set.preimage_univ] at h0
    exact h0.trans (instIsProbabilityMeasureAoPriMeasure hK ε α β θ_star 0).measure_univ⟩
  -- 1. Almost surely, `proj T ω ∈ goodEvent2 K T` for every `T : ℕ`
  have hae_ge2 : ∀ᵐ ω ∂P, ∀ T : ℕ, proj T ω ∈ goodEvent2 K T := by
    rw [ae_all_iff]
    intro T
    have hae_T := ae_aoPriMeasure_goodEvent2 hK ε α β θ_star T
    rw [← hproj_map T, ae_iff] at hae_T
    rw [ae_iff]
    change (P.map (proj T)) (goodEvent2 K T)ᶜ = 0 at hae_T
    rwa [Measure.map_apply (hproj_meas T) (measurableSet_goodEvent2 K T).compl] at hae_T
  -- 2. Sub-Gaussian MGF of `chalMartingaleSum` pushed back to `P`
  have hsub_T : ∀ T : ℕ,
      HasSubgaussianMGF (fun ω : Ω ↦ chalMartingaleSum hK ε β T (proj T ω))
        ((T : ℝ≥0) * ((⟨ε, hε.le⟩ / 2) ^ 2)) P := fun T ↦ by
    let f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ) → ℝ :=
      fun _ m lam θ ↦ challengerObj ε lam m θ
    have hf : ∀ s : Fin T,
        Measurable fun x : ↑(paramSpace K) × (Fin K → ℝ) × (Fin K → ℝ) ↦ f s x.1.1 x.2.1 x.2.2 :=
      fun _ ↦ measurable_challengerObj_any
        (X := ↑(paramSpace K) × (Fin K → ℝ) × (Fin K → ℝ)) ε
        (fun x ↦ x.2.1) (fun x ↦ x.1.1) (fun x ↦ x.2.2)
        (fun a ↦ (measurable_pi_apply a).comp (measurable_fst.comp measurable_snd))
        (fun a ↦ (measurable_pi_apply a).comp (measurable_subtype_coe.comp measurable_fst))
        (fun x ↦ x.1.2)
        (fun a ↦ (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd))
    let C : Fin T → ℝ≥0 := fun _ ↦ ⟨ε, hε.le⟩
    have hbdd : ∀ (s : Fin T) (m : Fin K → ℝ), m ∈ paramSpace K → ∀ (lam : Fin K → ℝ),
        IsProbDist lam → ∀ θ ∈ altForArm K (bestArm m), f s m lam θ ∈ Set.Icc (0 : ℝ) (C s) :=
      fun _ _ hm _ hlam θ hθ ↦ challengerObj_mem_Icc hε.le hlam hm (mem_altForArm_iff.mp hθ).1
    have hmgf := hasSubgaussianMGF_challenger_fn hK ε α β θ_star T f hf C hbdd
    have hvar : (∑ s : Fin T, (C s / 2) ^ 2) = (T : ℝ≥0) * ((⟨ε, hε.le⟩ / 2) ^ 2) := by
      simp [C]
    rw [hvar, ← hproj_map T] at hmgf
    refine (hmgf.of_map (hproj_meas T).aemeasurable).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_apply, f, chalMartingaleSum]
  -- 3. Azuma-Hoeffding + Borel-Cantelli for each rational threshold `1 / (n + 1)`
  have hae_mart : ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * chalMartingaleSum hK ε β T (proj T ω))
        atTop (𝓝 0) := by
    have h_all_n : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᶠ T in atTop,
        |chalMartingaleSum hK ε β T (proj T ω)| < (1 / ((n : ℝ) + 1)) * (T : ℝ) := by
      rw [ae_all_iff]
      intro n
      set b : ℝ := 1 / ((n : ℝ) + 1)
      have hb_pos : 0 < b := by positivity
      set r_geom : ℝ := Real.exp (-(2 * b ^ 2 / ε ^ 2))
      have hr0 : 0 ≤ r_geom := (Real.exp_pos _).le
      have hr1 : r_geom < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      let E : ℕ → Set Ω := fun T ↦
        {ω : Ω | b * (T : ℝ) ≤ |chalMartingaleSum hK ε β T (proj T ω)|}
      have hPE : ∀ T : ℕ, P (E T) ≤ ENNReal.ofReal (2 * r_geom ^ T) := fun T ↦ by
        rcases Nat.eq_zero_or_pos T with rfl | hT_pos
        · simp only [pow_zero, mul_one]
          exact prob_le_one.trans (by norm_num)
        · have hTR_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
          have hsub_union : E T ⊆
              {ω | b * (T : ℝ) ≤ chalMartingaleSum hK ε β T (proj T ω)} ∪
                {ω | b * (T : ℝ) ≤ -chalMartingaleSum hK ε β T (proj T ω)} := fun ω hω ↦
            show _ ≤ _ ∨ _ ≤ _ from le_abs.mp hω
          have hexp_eq : Real.exp (-(b * (T : ℝ)) ^ 2 /
              (2 * (((T : ℝ≥0) * ((⟨ε, hε.le⟩ / 2) ^ 2) : ℝ≥0) : ℝ))) = r_geom ^ T := by
            have hcoe : (((⟨ε, hε.le⟩ / 2 : ℝ≥0) : ℝ)) = ε / 2 := rfl
            dsimp only [r_geom]
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            rw [hcoe]
            field_simp [hε.ne', hTR_pos.ne']
          have htail1 : P.real {ω | b * (T : ℝ) ≤ chalMartingaleSum hK ε β T (proj T ω)} ≤
              r_geom ^ T :=
            ((hsub_T T).measure_ge_le (by positivity)).trans_eq hexp_eq
          have htail2 : P.real {ω | b * (T : ℝ) ≤ -chalMartingaleSum hK ε β T (proj T ω)} ≤
              r_geom ^ T :=
            ((hsub_T T).neg.measure_ge_le (by positivity)).trans_eq hexp_eq
          calc P (E T)
              ≤ P ({ω | b * (T : ℝ) ≤ chalMartingaleSum hK ε β T (proj T ω)} ∪
                    {ω | b * (T : ℝ) ≤ -chalMartingaleSum hK ε β T (proj T ω)}) :=
                measure_mono hsub_union
            _ ≤ P {ω | b * (T : ℝ) ≤ chalMartingaleSum hK ε β T (proj T ω)} +
                  P {ω | b * (T : ℝ) ≤ -chalMartingaleSum hK ε β T (proj T ω)} :=
                measure_union_le _ _
            _ = ENNReal.ofReal
                  (P.real {ω | b * (T : ℝ) ≤ chalMartingaleSum hK ε β T (proj T ω)}) +
                  ENNReal.ofReal
                    (P.real {ω | b * (T : ℝ) ≤ -chalMartingaleSum hK ε β T (proj T ω)}) := by
                rw [measureReal_def, measureReal_def,
                  ENNReal.ofReal_toReal (measure_ne_top P _),
                  ENNReal.ofReal_toReal (measure_ne_top P _)]
            _ ≤ ENNReal.ofReal (r_geom ^ T) + ENNReal.ofReal (r_geom ^ T) :=
                add_le_add (ENNReal.ofReal_le_ofReal htail1) (ENNReal.ofReal_le_ofReal htail2)
            _ = ENNReal.ofReal (2 * r_geom ^ T) := by
                rw [← ENNReal.ofReal_add (pow_nonneg hr0 T) (pow_nonneg hr0 T), two_mul]
      have hsum_real : Summable (fun T : ℕ ↦ 2 * r_geom ^ T) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left 2
      have htsum_ne_top : (∑' T : ℕ, P (E T)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          ((tsum_le_tsum hPE).trans_eq
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm)
      filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
      filter_upwards [hω] with T hnotMem
      exact not_le.mp hnotMem
    filter_upwards [h_all_n] with ω hω
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω n)
    refine ⟨max 1 M, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlt := hM T (le_of_max_le_right hT)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
    calc (1 / (T : ℝ)) * |chalMartingaleSum hK ε β T (proj T ω)|
        < (1 / (T : ℝ)) * ((1 / ((n : ℝ) + 1)) * (T : ℝ)) :=
          mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hT_pos)
      _ = 1 / ((n : ℝ) + 1) := by field_simp [hT_pos.ne']
      _ < δ := hn
  -- 4. Combine nonnegativity on `goodEvent2`, Cesàro bias decay, and martingale concentration
  have hcesaro : Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, gibbsBiasBound K ε β (s + 1))
      atTop (𝓝 0) :=
    tendsto_cesaro_zero (tendsto_gibbsBiasBound_zero K ε hβ)
  filter_upwards [hae_ge2, hae_mart] with ω hge2 hmart
  have hup_tendsto : Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * chalMartingaleSum hK ε β T (proj T ω) +
        (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, gibbsBiasBound K ε β (s + 1))
      atTop (𝓝 0) := by
    simpa using hmart.add hcesaro
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto
    (Eventually.of_forall fun T ↦ minRegret_nonneg hε.le (hge2 T))
    (Eventually.of_forall fun T ↦ ?_)
  have hsum_range : (∑ s : Fin T, gibbsBiasBound K ε β (s.val + 1)) =
      ∑ s ∈ Finset.range T, gibbsBiasBound K ε β (s + 1) :=
    Finset.sum_bij (fun (s : Fin T) _ ↦ s.val)
      (fun s _ ↦ Finset.mem_range.mpr s.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hbias_sum :
      (∑ s : Fin T,
        ((∫ θ, challengerObj ε (runAdaWeight ε (proj T ω) s.val)
              (runPrivMean (proj T ω) s.val) θ
            ∂challengerGibbsMeasure hK ε (β (s.val + 1))
              (bestArm (runPrivMean (proj T ω) s.val))
              (runAdaWeight ε (proj T ω) s.val) (runPrivMean (proj T ω) s.val)) -
          empChallengerExponent ε (bestArm (runPrivMean (proj T ω) s.val))
            (runAdaWeight ε (proj T ω) s.val) (runPrivMean (proj T ω) s.val))) ≤
      ∑ s ∈ Finset.range T, gibbsBiasBound K ε β (s + 1) :=
    (Finset.sum_le_sum fun s _ ↦ stepGibbsBias_le hK hε β (s.val + 1)
      (bestArm (runPrivMean (proj T ω) s.val)) (isProbDist_runAdaWeight ε (proj T ω) s.val)
      (runPrivMean_mem_paramSpace (proj T ω) s.val)).trans_eq hsum_range
  have hdecomp : minRegret ε (proj T ω) =
      (1 / (T : ℝ)) * chalMartingaleSum hK ε β T (proj T ω) +
        (1 / (T : ℝ)) * ∑ s : Fin T,
          ((∫ θ, challengerObj ε (runAdaWeight ε (proj T ω) s.val)
                (runPrivMean (proj T ω) s.val) θ
              ∂challengerGibbsMeasure hK ε (β (s.val + 1))
                (bestArm (runPrivMean (proj T ω) s.val))
                (runAdaWeight ε (proj T ω) s.val) (runPrivMean (proj T ω) s.val)) -
            empChallengerExponent ε (bestArm (runPrivMean (proj T ω) s.val))
              (runAdaWeight ε (proj T ω) s.val) (runPrivMean (proj T ω) s.val)) := by
    rw [minRegret_def, ← mul_sub, ← Finset.sum_sub_distrib, chalMartingaleSum,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdecomp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hbias_sum (by positivity)) _

/-- Under `Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)`, for $K \ge 2$,
$\varepsilon > 0$, and $\beta_t \to \infty$, `minRegret ε (ω T) → 0` almost surely as
$T \to \infty$. -/
theorem ae_infinitePi_tendsto_minRegret_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 < ε) (α : ℝ) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (θ_star : Fin K → ℝ) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T),
      Tendsto (fun T : ℕ ↦ minRegret ε (ω T)) atTop (𝓝 0) :=
  ae_tendsto_minRegret_zero
    (Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)) hK
    (fun T ω ↦ ω T) (fun T ↦ measurable_pi_apply T)
    (fun T ↦ Measure.infinitePi_map_eval _ T) hε hβ

end Papers.arxiv_2610_04600
