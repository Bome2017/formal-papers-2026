module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28563.UCBCuSum

import PaperLib.Statistics.Sequential.ConfidenceSequence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Repaired Lemma 2 and First-Order Asymptotic Optimality of UCB-CuSum

This module formalizes the repaired finite-window expected detection delay upper bound and
first-order asymptotic $\mathrm{WADD}$ optimality of the $\mathrm{UCB\text{-}CuSum}$ procedure
from Section 3.1 and Appendix A of *Learning Where to Look: UCB-Driven Controlled Sensing for
Quickest Change Detection* (`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.repaired_lemma2_delay_zero_le_explicit`,
  `Papers.arxiv_2603_28563.repaired_lemma2_delay_zero_le`,
  `Papers.arxiv_2603_28563.repaired_lemma2_delay_zero_le_linear_sqrt`: repaired immediate-change
  expected detection delay upper bounds using exact post-change gaps and two-variance sub-Gaussian
  regret.
* `Papers.arxiv_2603_28563.ucbCuSum_asymptotic_optimality`,
  `Papers.arxiv_2603_28563.ucbCuSum_wadd_ratio_eventually`: first-order asymptotic optimality
  of $\mathrm{UCB\text{-}CuSum}$ as $\gamma, W \to \infty$ with $W = o(\log \gamma)$.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Appendix A, Lemma 2, Equations `(15)` and `(25)`:
  `repaired_lemma2_delay_zero_le_explicit`, `repaired_lemma2_delay_zero_le`, and
  `repaired_lemma2_delay_zero_le_linear_sqrt`.
* Section 3.1, Theorem 1, Equation `(12)`:
  `ucbCuSum_asymptotic_optimality` and `ucbCuSum_wadd_ratio_eventually`.

## Formalization Notes

* In `arXiv:2603.28563v1`, Appendix A defines $\Delta_a =
  I_{\mathcal{A}} - D(f_{a,1} \,\|\, f_{a,0})$ for all $a \in [K]$ rather than using the true
  post-change mean $\mu_a = -D(f_{a,0} \,\|\, f_{a,1})$ for unaffected arms $a \notin \mathcal{A}$,
  uses a single sub-Gaussian parameter $v$ on unaffected arms (whereas Assumption 1 only imposes
  $v$-sub-Gaussianity under $f_{a,1}$), and bounds
  $\mathbb{E}[(Y_i)^2] \le W v + W^2 I_{\mathcal{A}}^2$ with $c$ independent of $(M, W)$. Here
  `repaired_lemma2_delay_zero_le` uses the exact post-change gap
  `M.armGap A_set a = M.maxKL A_set - M.armMean A_set a`, the two-variance UCB regret bound via
  `HasSubgaussianLLR.exists_twoSidedSubgaussianLLR`, and the Cauchy–Schwarz window second-moment
  bound $W^2 C_2$.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2603_28563

/-! ### Repaired Lemma 2 and First-Order Asymptotic Optimality (Theorem 1) -/

section Lemma2AndTheorem1

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

private lemma sq_le_exp_two_add_exp_neg_two (u : ℝ) :
    u ^ 2 ≤ Real.exp (2 * u) + Real.exp (-2 * u) := by
  have h1 : |u| ≤ Real.exp |u| :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |u|)
  have h2 : u ^ 2 ≤ Real.exp (2 * |u|) := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (Real.exp |u|) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) h1 2
      _ = Real.exp (2 * |u|) := by rw [sq, ← Real.exp_add, two_mul]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h2; linarith [Real.exp_pos (-2 * u)]
  · rw [abs_of_nonpos hu] at h2
    have heq : 2 * -u = -2 * u := by ring
    rw [heq] at h2
    linarith [Real.exp_pos (2 * u)]

private lemma integrable_sq_preMeasure_of_twoSided {M : BanditQCDModel α K} {v' : ℝ}
    (h2 : HasTwoSidedSubgaussianLLR M v') (a : Fin K) :
    Integrable (fun x ↦ (M.llr a x) ^ 2) (M.preMeasure a) := by
  have hmem := (h2.hasSubgaussianMGF_preMeasure a).memLp 2
  have heq : (fun x ↦ M.llr a x - -M.revKlDiv a) + (fun _ ↦ -M.revKlDiv a) = M.llr a := by
    ext x; simp
  have hmem_llr : MemLp (M.llr a) 2 (M.preMeasure a) := heq ▸ hmem.add (memLp_const _)
  exact (memLp_two_iff_integrable_sq hmem_llr.aestronglyMeasurable).mp hmem_llr

private lemma integral_sq_preMeasure_le_of_twoSided {M : BanditQCDModel α K} {v' : ℝ}
    (h2 : HasTwoSidedSubgaussianLLR M v') (a : Fin K) :
    ∫ x, (M.llr a x) ^ 2 ∂(M.preMeasure a) ≤
      Real.exp (-2 * M.revKlDiv a + 2 * v') + Real.exp (2 * M.revKlDiv a + 2 * v') := by
  let P₀ := M.preMeasure a
  let μ₀ := -M.revKlDiv a
  have hint_pos : Integrable (fun x ↦ Real.exp (2 * (M.llr a x - μ₀))) P₀ :=
    (h2.hasSubgaussianMGF_preMeasure a).integrable_exp_mul 2
  have hint_neg : Integrable (fun x ↦ Real.exp ((-2) * (M.llr a x - μ₀))) P₀ :=
    (h2.hasSubgaussianMGF_preMeasure a).integrable_exp_mul (-2)
  have heq_pos : (fun x ↦ Real.exp (2 * M.llr a x)) =
      fun x ↦ Real.exp (2 * μ₀) * Real.exp (2 * (M.llr a x - μ₀)) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  have heq_neg : (fun x ↦ Real.exp (-2 * M.llr a x)) =
      fun x ↦ Real.exp (-2 * μ₀) * Real.exp ((-2) * (M.llr a x - μ₀)) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  have hint1 : Integrable (fun x ↦ Real.exp (2 * M.llr a x)) P₀ :=
    heq_pos ▸ hint_pos.const_mul (Real.exp (2 * μ₀))
  have hint2 : Integrable (fun x ↦ Real.exp (-2 * M.llr a x)) P₀ :=
    heq_neg ▸ hint_neg.const_mul (Real.exp (-2 * μ₀))
  have hle1 : ∫ x, Real.exp (2 * M.llr a x) ∂P₀ ≤ Real.exp (-2 * M.revKlDiv a + 2 * v') := by
    rw [heq_pos, integral_const_mul]
    calc Real.exp (2 * μ₀) * ∫ x, Real.exp (2 * (M.llr a x - μ₀)) ∂P₀
        ≤ Real.exp (2 * μ₀) * Real.exp (v' / 2 * (2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.exp_mgf_preMeasure_le a 2) (Real.exp_nonneg _)
      _ = Real.exp (-2 * M.revKlDiv a + 2 * v') := by
          rw [← Real.exp_add]; congr 1; dsimp only [μ₀]; ring
  have hle2 : ∫ x, Real.exp (-2 * M.llr a x) ∂P₀ ≤ Real.exp (2 * M.revKlDiv a + 2 * v') := by
    rw [heq_neg, integral_const_mul]
    calc Real.exp (-2 * μ₀) * ∫ x, Real.exp ((-2) * (M.llr a x - μ₀)) ∂P₀
        ≤ Real.exp (-2 * μ₀) * Real.exp (v' / 2 * (-2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.exp_mgf_preMeasure_le a (-2)) (Real.exp_nonneg _)
      _ = Real.exp (2 * M.revKlDiv a + 2 * v') := by
          rw [← Real.exp_add]; congr 1; dsimp only [μ₀]; ring
  calc ∫ x, (M.llr a x) ^ 2 ∂P₀
      ≤ ∫ x, (Real.exp (2 * M.llr a x) + Real.exp (-2 * M.llr a x)) ∂P₀ :=
        integral_mono (integrable_sq_preMeasure_of_twoSided h2 a) (hint1.add hint2)
          (fun x ↦ sq_le_exp_two_add_exp_neg_two (M.llr a x))
    _ = (∫ x, Real.exp (2 * M.llr a x) ∂P₀) + (∫ x, Real.exp (-2 * M.llr a x) ∂P₀) :=
        integral_add hint1 hint2
    _ ≤ Real.exp (-2 * M.revKlDiv a + 2 * v') + Real.exp (2 * M.revKlDiv a + 2 * v') :=
        add_le_add hle1 hle2

private lemma indepFun_of_indep_measurable {Ω β γ : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} (h : Indep m₁ m₂ μ)
    {f : Ω → β} {g : Ω → γ} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) :
    IndepFun f g μ :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
    simpa using h (f ⁻¹' s) (g ⁻¹' t) (hf hs) (hg ht)

private lemma memLp_and_integral_sq_action_obs {P : Measure (SampleSpace α K)}
    [IsProbabilityMeasure P] (A : ControlPolicy α K) (j : ℕ)
    (hind : ∀ a : Fin K, Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (j, a))
      inferInstance) (A.filtration j) P)
    (g : Fin K → α → ℝ) (hg_meas : ∀ a, Measurable (g a))
    (hg_L2 : ∀ a, MemLp (g a) 2 (P.map (fun ω : SampleSpace α K ↦ ω (j, a))))
    {C : ℝ} (_hC : 0 ≤ C)
    (hg_sq : ∀ a, ∫ x, (g a x) ^ 2 ∂(P.map (fun ω : SampleSpace α K ↦ ω (j, a))) ≤ C) :
    MemLp (fun ω : SampleSpace α K ↦ g (A.action j ω) (ω (j, A.action j ω))) 2 P ∧
      ∫ ω : SampleSpace α K, (g (A.action j ω) (ω (j, A.action j ω))) ^ 2 ∂P ≤ C := by
  classical
  let Y : Fin K → SampleSpace α K → α := fun a ω ↦ ω (j, a)
  let f : Fin K → SampleSpace α K → ℝ := fun a ω ↦ g a (Y a ω)
  let E : Fin K → Set (SampleSpace α K) := fun a ↦ {ω | A.action j ω = a}
  have hE_ft : ∀ a : Fin K, MeasurableSet[A.filtration j] (E a) := fun a ↦
    A.measurable_action_filtration j (measurableSet_singleton a)
  have hE_amb : ∀ a : Fin K, MeasurableSet (E a) := fun a ↦ A.filtration.le j _ (hE_ft a)
  have hf_L2 : ∀ a : Fin K, MemLp (f a) 2 P := fun a ↦
    (memLp_map_measure_iff (hg_L2 a).aestronglyMeasurable
      (measurable_pi_apply (j, a)).aemeasurable).mp (hg_L2 a)
  have hf_sq_int : ∀ a : Fin K, Integrable (fun ω ↦ (f a ω) ^ 2) P := fun a ↦
    (memLp_two_iff_integrable_sq (hf_L2 a).aestronglyMeasurable).mp (hf_L2 a)
  have hdecomp : (fun ω : SampleSpace α K ↦ g (A.action j ω) (ω (j, A.action j ω))) =
      fun ω ↦ ∑ a : Fin K, (E a).indicator (f a) ω := by
    ext ω
    rw [Finset.sum_eq_single (A.action j ω)]
    · simp [E, f, Y]
    · intro c _ hca; rw [Set.indicator_of_notMem (by simp [E, Ne.symm hca])]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hL2 : MemLp (fun ω ↦ g (A.action j ω) (ω (j, A.action j ω))) 2 P := by
    rw [hdecomp]
    exact memLp_finsetSum _ fun a _ ↦ (hf_L2 a).indicator (hE_amb a).nullMeasurableSet
  refine ⟨hL2, ?_⟩
  have hdecomp_sq : (fun ω : SampleSpace α K ↦ (g (A.action j ω) (ω (j, A.action j ω))) ^ 2) =
      fun ω ↦ ∑ a : Fin K, (E a).indicator (fun ω' ↦ (f a ω') ^ 2) ω := by
    ext ω
    rw [Finset.sum_eq_single (A.action j ω)]
    · simp [E, f, Y]
    · intro c _ hca; rw [Set.indicator_of_notMem (by simp [E, Ne.symm hca])]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hdecomp_sq, integral_finsetSum _ fun a _ ↦ (hf_sq_int a).indicator (hE_amb a)]
  have hterm : ∀ a : Fin K,
      ∫ ω, (E a).indicator (fun ω' ↦ (f a ω') ^ 2) ω ∂P ≤ P.real (E a) * C := by
    intro a
    let f_ind : SampleSpace α K → ℝ := (E a).indicator (fun _ ↦ (1 : ℝ))
    let f_sq : SampleSpace α K → ℝ := fun ω' ↦ (f a ω') ^ 2
    have hind_eq : (E a).indicator (fun ω' ↦ (f a ω') ^ 2) = fun ω ↦ f_ind ω * f_sq ω := by
      ext ω; dsimp only [f_ind, f_sq]; by_cases hω : ω ∈ E a <;> simp [hω]
    have hind_meas : Measurable[A.filtration j] f_ind :=
      measurable_const.indicator (hE_ft a)
    have hsq_meas : Measurable[MeasurableSpace.comap (Y a) inferInstance] f_sq :=
      ((hg_meas a).pow_const 2).comp (comap_measurable (Y a))
    have hindep_fun : IndepFun f_ind f_sq P :=
      indepFun_of_indep_measurable (hind a).symm hind_meas hsq_meas
    rw [hind_eq, hindep_fun.integral_fun_mul_eq_mul_integral
      ((integrable_const 1).indicator (hE_amb a)).aestronglyMeasurable
      (hf_sq_int a).aestronglyMeasurable]
    have h1_int : ∫ ω, f_ind ω ∂P = P.real (E a) := by
      dsimp only [f_ind]
      rw [integral_indicator (hE_amb a), setIntegral_const, smul_eq_mul, mul_one]
    have hmap_int : ∫ ω', f_sq ω' ∂P = ∫ x, (g a x) ^ 2 ∂(P.map (Y a)) := by
      have hg_sq_asm : AEStronglyMeasurable (fun x : α ↦ (g a x) ^ 2) (P.map (Y a)) :=
        ((hg_meas a).pow_const 2).aestronglyMeasurable
      exact (integral_map (φ := Y a) (f := fun x ↦ (g a x) ^ 2)
        (measurable_pi_apply (j, a)).aemeasurable hg_sq_asm).symm
    rw [h1_int, hmap_int]
    exact mul_le_mul_of_nonneg_left (hg_sq a) measureReal_nonneg
  have hsum_prob : ∑ a : Fin K, P.real (E a) = 1 := by
    have h1 : (fun ω : SampleSpace α K ↦ ∑ a : Fin K, (E a).indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun _ ↦ (1 : ℝ) := by
      ext ω
      rw [Finset.sum_eq_single (A.action j ω)]
      · simp [E]
      · intro c _ hca; rw [Set.indicator_of_notMem (by simp [E, Ne.symm hca])]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hint1 : ∀ a : Fin K, Integrable ((E a).indicator (fun _ ↦ (1 : ℝ))) P := fun a ↦
      (integrable_const 1).indicator (hE_amb a)
    have hsum_int := integral_finsetSum Finset.univ (fun a _ ↦ hint1 a)
    simp_rw [integral_indicator (hE_amb _), setIntegral_const, smul_eq_mul, mul_one] at hsum_int
    rw [← hsum_int, h1, integral_const, probReal_univ, one_smul]
  calc ∑ a : Fin K, ∫ ω, (E a).indicator (fun ω' ↦ (f a ω') ^ 2) ω ∂P
      ≤ ∑ a : Fin K, P.real (E a) * C := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : Fin K, P.real (E a)) * C := (Finset.sum_mul _ _ _).symm
    _ = C := by rw [hsum_prob, one_mul]

/-- **Repaired Lemma 2 (explicit two-variance form)**: given `hsg : HasSubgaussianLLR M v` and
`hA : A_set.Nonempty`, there exist `v' ≥ v` (with `HasTwoSidedSubgaussianLLR M v'`) and `C₂ ≥ 0`
such that with exact post-change gaps `Δ_a = M.armGap A_set a = M.maxKL A_set - M.armMean A_set a`,
regret offset `C₀ = ∑_{a : Δ_a > 0} (2 * Δ_a + 8 * v_arm a / Δ_a)`, and logarithmic coefficient
`C_reg = ∑_{a : Δ_a > 0} 16 * v / Δ_a` (where `v_arm a = v` for `a ∈ A_set` and `v'` otherwise),
for every `W ≥ 1` and `b > 0` with `η = W * M.maxKL A_set - (C₀ + C_reg * log W) > 0` and
`M₂ = W ^ 2 * C₂`, the immediate-change expected delay at `ν = 0` satisfies
`E_{0, A}[delayRV T_b 0] ≤ W * (b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2)`. -/
theorem repaired_lemma2_delay_zero_le_explicit (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    ∃ v' : ℝ, v ≤ v' ∧ HasTwoSidedSubgaussianLLR M v' ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      let v_arm : Fin K → ℝ := fun a ↦ if a ∈ A_set then v else v'
      let C₀ : ℝ := ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < M.armGap A_set b),
        (2 * M.armGap A_set a + 8 * v_arm a / M.armGap A_set a)
      let C_reg : ℝ := ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < M.armGap A_set b),
        16 * v / M.armGap A_set a
      0 ≤ C₀ ∧ 0 ≤ C_reg ∧
      ∀ W : ℕ, 1 ≤ W → ∀ b : ℝ, 0 < b →
        let η := (W : ℝ) * M.maxKL A_set - (C₀ + C_reg * Real.log (W : ℝ))
        let M₂ := (W : ℝ) ^ 2 * C₂
        0 < η →
        ∫ ω, delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) 0 ω ∂(M.postLaw 0 A_set) ≤
          (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
  classical
  obtain ⟨v', hv'_ge, h2⟩ := hsg.exists_twoSidedSubgaussianLLR
  have hv'_nn : 0 ≤ v' := hsg.nonneg_v.trans hv'_ge
  let bound_arm : Fin K → ℝ := fun a ↦ (v + (M.klDiv a) ^ 2) +
    (Real.exp (-2 * M.revKlDiv a + 2 * v') + Real.exp (2 * M.revKlDiv a + 2 * v'))
  let C₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty bound_arm
  have hC₂_nn : 0 ≤ C₂ := by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (Fin K))
    refine le_trans ?_ (Finset.le_sup' bound_arm (Finset.mem_univ a₀))
    have := hsg.nonneg_v; positivity
  let v_arm : Fin K → ℝ := fun a ↦ if a ∈ A_set then v else v'
  have hv_arm : ∀ a, 0 ≤ v_arm a := fun a ↦ by
    dsimp only [v_arm]; split_ifs; exacts [hsg.nonneg_v, hv'_nn]
  let C₀ : ℝ := ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < M.armGap A_set b),
    (2 * M.armGap A_set a + 8 * v_arm a / M.armGap A_set a)
  let C_reg : ℝ := ∑ a ∈ Finset.univ.filter (fun b ↦ 0 < M.armGap A_set b),
    16 * v / M.armGap A_set a
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun a ha ↦ by
    have hΔ := (Finset.mem_filter.mp ha).2; have := hv_arm a; positivity
  have hC_reg_nn : 0 ≤ C_reg := Finset.sum_nonneg fun a ha ↦ by
    have hΔ := (Finset.mem_filter.mp ha).2; have := hsg.nonneg_v; positivity
  refine ⟨v', hv'_ge, h2, C₂, hC₂_nn, hC₀_nn, hC_reg_nn, fun W hW b hb hη ↦ ?_⟩
  let η : ℝ := (W : ℝ) * M.maxKL A_set - (C₀ + C_reg * Real.log (W : ℝ))
  let M₂ : ℝ := (W : ℝ) ^ 2 * C₂
  have hW_pos : 0 < W := Nat.zero_lt_of_lt hW
  let A := ucbCuSumPolicy M v W
  let P := M.postLaw 0 A_set
  let τ := cuSumStoppingTime M A b
  let Z : ℕ → SampleSpace α K → ℝ := fun j ω ↦ M.llr (A.action j ω) (ω (j, A.action j ω))
  let Y : ℕ → SampleSpace α K → ℝ := fun i ω ↦ ∑ j ∈ Finset.Ico (i * W) ((i + 1) * W), Z j ω
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (SampleSpace α K)) :=
    { seq := fun i ↦ fullFiltration α K (i * W)
      mono' := fun i j hij ↦ (fullFiltration α K).mono (Nat.mul_le_mul_right W hij)
      le' := fun i ↦ (fullFiltration α K).le (i * W) }
  have hY_shift : ∀ i : ℕ, ∀ ω : SampleSpace α K, Y i ω = Y 0 (shiftSample (i * W) ω) := by
    intro i ω
    dsimp only [Y]
    rw [zero_mul, zero_add, one_mul, Nat.succ_mul i W]
    have hsum_eq : ∑ j ∈ Finset.Ico (i * W) (i * W + W), Z j ω =
        ∑ k ∈ Finset.Ico 0 W, Z (i * W + k) ω := by
      symm
      refine Finset.sum_bij (fun k _ ↦ i * W + k)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; exact ⟨j - i * W, Finset.mem_Ico.mpr
          ⟨Nat.zero_le _, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Z]
    rw [ucbCuSumPolicy_action_shift M v hW_pos i k ω, shiftSample_apply]
  have hY_meas : ∀ i : ℕ, StronglyMeasurable[𝒢 (i + 1)] (Y i) := by
    intro i
    change StronglyMeasurable[fullFiltration α K ((i + 1) * W)]
      (fun ω ↦ ∑ j ∈ Finset.Ico (i * W) ((i + 1) * W), Z j ω)
    have hZ_sm : ∀ j ∈ Finset.Ico (i * W) ((i + 1) * W),
        StronglyMeasurable[fullFiltration α K ((i + 1) * W)] (Z j) := by
      intro j hj
      have hj1 : j + 1 ≤ (i + 1) * W := Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
      exact (measurable_action_obs_llr M A j).stronglyMeasurable.mono
        ((A.filtration_le_fullFiltration (j + 1)).trans ((fullFiltration α K).mono hj1))
    let _ : MeasurableSpace (SampleSpace α K) := fullFiltration α K ((i + 1) * W)
    have hsum_fn : (fun ω ↦ ∑ j ∈ Finset.Ico (i * W) ((i + 1) * W), Z j ω) =
        ∑ j ∈ Finset.Ico (i * W) ((i + 1) * W), Z j := by ext ω; simp
    rw [hsum_fn]
    exact Finset.stronglyMeasurable_sum _ hZ_sm
  have hZ_props : ∀ j : ℕ, MemLp (Z j) 2 P ∧ ∫ ω, (Z j ω) ^ 2 ∂P ≤ C₂ := by
    intro j
    have hind : ∀ a : Fin K, Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (j, a))
        inferInstance) (A.filtration j) P :=
      indep_coord_filtration A (indep_coord_fullFiltration_postLaw M 0 A_set j)
    refine memLp_and_integral_sq_action_obs A j hind M.llr M.measurable_llr
      (fun a ↦ ?_) hC₂_nn (fun a ↦ ?_)
    · rw [M.postLaw_map_eval 0 A_set j a]
      split_ifs
      · exact (memLp_two_iff_integrable_sq
          (M.measurable_llr a).aestronglyMeasurable).mpr (hsg.integrable_sq_postMeasure a)
      · exact (memLp_two_iff_integrable_sq
          (M.measurable_llr a).aestronglyMeasurable).mpr (integrable_sq_preMeasure_of_twoSided h2 a)
    · rw [M.postLaw_map_eval 0 A_set j a]
      have ha := Finset.le_sup' bound_arm (Finset.mem_univ a)
      have h1 := hsg.integral_sq_postMeasure_le a
      have h2' := integral_sq_preMeasure_le_of_twoSided h2 a
      have hnn1 : 0 ≤ v + (M.klDiv a) ^ 2 := by have := hsg.nonneg_v; positivity
      have hnn2 : 0 ≤ Real.exp (-2 * M.revKlDiv a + 2 * v') +
          Real.exp (2 * M.revKlDiv a + 2 * v') := by positivity
      split_ifs <;> linarith
  have hY0_meas : Measurable (Y 0) := by
    dsimp only [Y]
    exact Finset.measurable_sum _ fun j _ ↦
      (measurable_action_obs_llr M A j).mono (A.filtration.le (j + 1)) le_rfl
  have hY0_L2 : MemLp (Y 0) 2 P := by
    have hY0_eq : Y 0 = fun ω ↦ ∑ j ∈ Finset.range W, Z j ω := by ext ω; simp [Y]
    rw [hY0_eq]; exact memLp_finsetSum _ fun j _ ↦ (hZ_props j).1
  have hY0_sq_int : Integrable (fun ω ↦ (Y 0 ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq hY0_L2.aestronglyMeasurable).mp hY0_L2
  have hY0_sq_le : ∫ ω, (Y 0 ω) ^ 2 ∂P ≤ M₂ := by
    have hpt : ∀ ω, (Y 0 ω) ^ 2 ≤ (W : ℝ) * ∑ j ∈ Finset.range W, (Z j ω) ^ 2 := by
      intro ω
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range W) (f := fun j ↦ Z j ω)
      simpa [Y] using hcs
    have hZ_sq_int : ∀ j, Integrable (fun ω ↦ (Z j ω) ^ 2) P := fun j ↦
      (memLp_two_iff_integrable_sq (hZ_props j).1.aestronglyMeasurable).mp (hZ_props j).1
    calc ∫ ω, (Y 0 ω) ^ 2 ∂P
        ≤ ∫ ω, (W : ℝ) * ∑ j ∈ Finset.range W, (Z j ω) ^ 2 ∂P :=
          integral_mono hY0_sq_int ((integrable_finsetSum _ fun j _ ↦ hZ_sq_int j).const_mul _) hpt
      _ = (W : ℝ) * ∑ j ∈ Finset.range W, ∫ ω, (Z j ω) ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hZ_sq_int j]
      _ ≤ (W : ℝ) * ∑ _ ∈ Finset.range W, C₂ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hZ_props j).2) (Nat.cast_nonneg W)
      _ = M₂ := by simp [M₂, sq, mul_assoc]
  have hY0_mean_ge : η ≤ ∫ ω, Y 0 ω ∂P := by
    let R_arm : Fin K → ℕ → SampleSpace α K → ℝ := fun a t ω ↦ M.llr a (ω (t, a))
    have hA_full : ∀ t, Measurable[fullFiltration α K t] (A.action t) := fun t ↦
      (A.measurable_action_filtration t).mono (A.filtration_le_fullFiltration t) le_rfl
    have hR_full : ∀ a t, Measurable[fullFiltration α K (t + 1)] (R_arm a t) := fun a t ↦
      (M.measurable_llr a).comp (measurable_coord_fullFiltration t a)
    have hind_full : ∀ a t, Indep (fullFiltration α K t)
        (MeasurableSpace.comap (R_arm a t) inferInstance) P := by
      intro a t
      have hle_comap : MeasurableSpace.comap (R_arm a t) inferInstance ≤
          MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (t, a)) inferInstance :=
        Measurable.comap_le ((M.measurable_llr a).comp
          (comap_measurable (fun ω : SampleSpace α K ↦ ω (t, a))))
      exact (indep_of_indep_of_le_left (indep_coord_fullFiltration_postLaw M 0 A_set t a)
        hle_comap).symm
    have hsubG_obs : ∀ a t, HasSubgaussianMGF (fun ω ↦ R_arm a t ω - M.armMean A_set a)
        ⟨v_arm a, hv_arm a⟩ P := by
      intro a t
      have hmap : P.map (fun ω : SampleSpace α K ↦ ω (t, a)) =
          if a ∈ A_set then M.postMeasure a else M.preMeasure a := by
        rw [M.postLaw_map_eval 0 A_set t a]; simp
      have hcomp : (fun ω : SampleSpace α K ↦ R_arm a t ω - M.armMean A_set a) =
          (fun x ↦ M.llr a x - M.armMean A_set a) ∘ (fun ω ↦ ω (t, a)) := rfl
      rw [hcomp]
      refine HasSubgaussianMGF.of_map (measurable_pi_apply (t, a)).aemeasurable ?_
      rw [hmap]
      by_cases ha : a ∈ A_set
      · rw [ite_eq_left ha]
        have hv_eq : (⟨v_arm a, hv_arm a⟩ : ℝ≥0) = ⟨v, hsg.nonneg_v⟩ := by
          ext; simp [v_arm, ha]
        have hm_eq : M.armMean A_set a = M.klDiv a := M.armMean_of_mem ha
        rw [hv_eq]
        simpa [hm_eq] using hsg.hasSubgaussianMGF_postMeasure a
      · rw [ite_eq_right ha]
        have hv_eq : (⟨v_arm a, hv_arm a⟩ : ℝ≥0) = ⟨v', hv'_nn⟩ := by
          ext; simp [v_arm, ha]
        have hm_eq : M.armMean A_set a = -M.revKlDiv a := M.armMean_of_notMem ha
        rw [hv_eq]
        simpa [hm_eq] using h2.hasSubgaussianMGF_preMeasure a
    obtain ⟨a_star, ha_star_mem, ha_star_kl⟩ := M.exists_eq_maxKL hA
    have ha_star_mean : M.armMean A_set a_star = M.maxKL A_set := by
      rw [M.armMean_of_mem ha_star_mem, ha_star_kl]
    have hv_star : v_arm a_star ≤ v := by simp [v_arm, ha_star_mem]
    have hopt : ∀ b, M.armMean A_set b ≤ M.armMean A_set a_star := fun b ↦ by
      rw [ha_star_mean]; exact M.armMean_le_maxKL hA hsg.klDiv_pos hsg.revKlDiv_pos b
    have hreg := ucb_regret_le_two_var (P := P) (ℱ := fullFiltration α K) hW hsg.nonneg_v hv_arm
      hA_full hR_full hind_full (fun a t θ ↦ (hsubG_obs a t).integrable_exp_mul θ)
      (fun a t θ ↦ by
        have h1 := (hsubG_obs a t).mgf_le θ
        rw [mgf] at h1
        exact h1.trans_eq (congrArg Real.exp
          (by change v_arm a * θ ^ 2 / 2 = v_arm a / 2 * θ ^ 2; ring)))
      (fun t ht ω ↦ ucbCuSumPolicy_action_eq_ucbStep M v W ht ω) hv_star hopt
    have hsum_eq :
        (∑ a ∈ Finset.univ.filter (fun b ↦ 0 < M.armMean A_set a_star - M.armMean A_set b),
          (2 * (M.armMean A_set a_star - M.armMean A_set a) +
            (8 * v_arm a + 16 * v * Real.log (W : ℝ)) /
              (M.armMean A_set a_star - M.armMean A_set a))) = C₀ + C_reg * Real.log (W : ℝ) := by
      have hfilt : Finset.univ.filter (fun b ↦ 0 < M.armMean A_set a_star - M.armMean A_set b) =
          Finset.univ.filter (fun b ↦ 0 < M.armGap A_set b) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [BanditQCDModel.armGap_def, ha_star_mean]
      rw [hfilt]
      dsimp only [C₀, C_reg]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ha_star_mean, ← BanditQCDModel.armGap_def]
      ring
    have hY0_int_eq : (∫ ω, (∑ t ∈ Finset.range W, R_arm (A.action t ω) t ω) ∂P) =
        ∫ ω, Y 0 ω ∂P := by
      congr 1 with ω; simp [Y, Z, R_arm]
    rw [hsum_eq, ha_star_mean, hY0_int_eq] at hreg
    dsimp only [η]
    linarith
  have hY_L2 : ∀ i : ℕ, MemLp (Y i) 2 P := by
    intro i
    have hmap : P.map (shiftSample (i * W)) = P := map_shiftSample_postLaw M (Nat.zero_le _) A_set
    have hcomp : Y i = Y 0 ∘ shiftSample (i * W) := funext (hY_shift i)
    rw [hcomp]
    have hY0_L2_map : MemLp (Y 0) 2 (P.map (shiftSample (i * W))) := hmap.symm ▸ hY0_L2
    exact (memLp_map_measure_iff hY0_L2_map.aestronglyMeasurable
      (measurable_shiftSample (i * W)).aemeasurable).mp hY0_L2_map
  have hY_drift : ∀ i : ℕ, (fun _ ↦ η) ≤ᵐ[P] P[Y i | 𝒢 i] := by
    intro i
    have hmap : P.map (shiftSample (i * W)) = P := map_shiftSample_postLaw M (Nat.zero_le _) A_set
    have hind : Indep (MeasurableSpace.comap (shiftSample (α := α) (K := K) (i * W)) inferInstance)
        (𝒢 i) P :=
      indep_shiftSample_fullFiltration_postLaw M 0 A_set (i * W)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (shiftSample (α := α) (K := K) (i * W))
        inferInstance] (Y i) := by
      have hcomp : Y i = Y 0 ∘ shiftSample (i * W) := funext (hY_shift i)
      rw [hcomp]
      exact (hY0_meas.comp (comap_measurable _)).stronglyMeasurable
    have hce := condExp_indep_eq (measurable_shiftSample (i * W)).comap_le (𝒢.le i) hsm hind
    have hint_eq : ∫ ω, Y i ω ∂P = ∫ ω, Y 0 ω ∂P := by
      have hasm0 : AEStronglyMeasurable (Y 0) (P.map (shiftSample (i * W))) :=
        hmap.symm ▸ hY0_L2.aestronglyMeasurable
      have h1 := integral_map (f := Y 0) (measurable_shiftSample (i * W)).aemeasurable hasm0
      rw [hmap] at h1
      simpa only [hY_shift i] using h1.symm
    filter_upwards [hce] with ω hω
    rw [hω, hint_eq]
    exact hY0_mean_ge
  have hY_sq : ∀ i : ℕ, P[fun ω ↦ (Y i ω) ^ 2 | 𝒢 i] ≤ᵐ[P] fun _ ↦ M₂ := by
    intro i
    have hmap : P.map (shiftSample (i * W)) = P := map_shiftSample_postLaw M (Nat.zero_le _) A_set
    have hind : Indep (MeasurableSpace.comap (shiftSample (α := α) (K := K) (i * W)) inferInstance)
        (𝒢 i) P :=
      indep_shiftSample_fullFiltration_postLaw M 0 A_set (i * W)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (shiftSample (α := α) (K := K) (i * W))
        inferInstance] (fun ω ↦ (Y i ω) ^ 2) := by
      have hcomp : (fun ω ↦ (Y i ω) ^ 2) = (fun ω ↦ (Y 0 ω) ^ 2) ∘ shiftSample (i * W) := by
        ext ω; simp [hY_shift i ω]
      rw [hcomp]
      exact ((hY0_meas.pow_const 2).comp (comap_measurable _)).stronglyMeasurable
    have hce := condExp_indep_eq (measurable_shiftSample (i * W)).comap_le (𝒢.le i) hsm hind
    have hint_eq : ∫ ω, (Y i ω) ^ 2 ∂P = ∫ ω, (Y 0 ω) ^ 2 ∂P := by
      have hasm0 : AEStronglyMeasurable (fun ω ↦ (Y 0 ω) ^ 2) (P.map (shiftSample (i * W))) :=
        hmap.symm ▸ hY0_sq_int.aestronglyMeasurable
      have h1 := integral_map (f := fun ω ↦ (Y 0 ω) ^ 2)
        (measurable_shiftSample (i * W)).aemeasurable hasm0
      rw [hmap] at h1
      simpa only [hY_shift i] using h1.symm
    filter_upwards [hce] with ω hω
    rw [hω, hint_eq]
    exact hY0_sq_le
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hlc_exp := expected_levelCrossingTime_le (P := P) (𝒢 := 𝒢) (Y := Y) hb hη hM₂_nn
    hY_meas hY_L2 hY_drift hY_sq
  have hlc_fin := ae_levelCrossingTime_ne_top (P := P) (𝒢 := 𝒢) (Y := Y) hb hη hM₂_nn
    hY_meas hY_L2 hY_drift hY_sq
  have hlc_int := integrable_untopA_levelCrossingTime (P := P) (𝒢 := 𝒢) (Y := Y) hb hη hM₂_nn
    hY_meas hY_L2 hY_drift hY_sq
  have hpsum_eq : ∀ m : ℕ, ∀ ω : SampleSpace α K,
      partialSumProcess Y m ω = ∑ j ∈ Finset.range (m * W), Z j ω := by
    intro m ω
    induction m with
    | zero => simp
    | succ m ih =>
      dsimp only [Y]
      rw [partialSumProcess_succ, ih, Nat.succ_mul m W]
      exact Finset.sum_range_add_sum_Ico (fun j ↦ Z j ω) (Nat.le_add_right (m * W) W)
  have hpt_ae : delayRV τ 0 ≤ᵐ[P] fun ω ↦ (W : ℝ) * ((levelCrossingTime Y b ω).untopA : ℝ) := by
    filter_upwards [hlc_fin] with ω hω
    lift levelCrossingTime Y b ω to ℕ using hω with m hm
    have hle_m : levelCrossingTime Y b ω ≤ (m : WithTop ℕ) := hm.ge
    rw [levelCrossingTime_le_iff] at hle_m
    obtain ⟨k, hkm, hbk⟩ := hle_m
    have hk_ne : k ≠ 0 := by
      rintro rfl; simp only [partialSumProcess_zero] at hbk; exact hb.not_ge hbk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    rw [hpsum_eq k ω] at hbk
    have hmax := hbk.trans (sum_range_le_max_cuSumStat M A (k * W) ω)
    have hC_ge : b ≤ cuSumStat M A (k * W) ω := by
      rcases le_total 0 (cuSumStat M A (k * W) ω) with h0 | h0
      · rwa [max_eq_left h0] at hmax
      · rw [max_eq_right h0] at hmax; exact absurd hmax hb.not_ge
    have hτ_le : τ ω ≤ ((m * W : ℕ) : WithTop ℕ) := by
      rw [cuSumStoppingTime_le_iff]
      exact ⟨k * W, Nat.mul_pos hk1 hW_pos, Nat.mul_le_mul_right W hkm, hC_ge⟩
    have huntop : (m : WithTop ℕ).untopA = m := rfl
    calc delayRV τ 0 ω ≤ ((m * W - 0 : ℕ) : ℝ) := delayRV_le_of_le 0 hτ_le
      _ = (W : ℝ) * (((m : WithTop ℕ).untopA : ℕ) : ℝ) := by
          rw [huntop, Nat.sub_zero, Nat.cast_mul, mul_comm]
  calc ∫ ω, delayRV τ 0 ω ∂P
      ≤ ∫ ω, (W : ℝ) * ((levelCrossingTime Y b ω).untopA : ℝ) ∂P :=
        integral_mono_ae (integrable_delayRV_cuSumStoppingTime_postLaw M hsg A 0 A_set hb)
          (hlc_int.const_mul (W : ℝ)) hpt_ae
    _ = (W : ℝ) * ∫ ω, ((levelCrossingTime Y b ω).untopA : ℝ) ∂P := integral_const_mul _ _
    _ ≤ (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) :=
        mul_le_mul_of_nonneg_left hlc_exp (Nat.cast_nonneg W)

/-- **Repaired Lemma 2 (parameterized window-scaling form)**: there exist nonnegative constants
`C₀`, `C_reg`, and `C₂` depending only on `(M, v, A_set)` such that whenever `1 ≤ W`, `0 < b`, and
`η = W * M.maxKL A_set - (C₀ + C_reg * log W) > 0`, the immediate-change expected delay at
`ν = 0` is bounded by `W * (b / η + 2 * √(M₂ * b) / (η * √η) + M₂ / η ^ 2)` where `M₂ = W ^ 2 * C₂`.
-/
theorem repaired_lemma2_delay_zero_le (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    ∃ C₀ C_reg C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C_reg ∧ 0 ≤ C₂ ∧
      ∀ W : ℕ, 1 ≤ W → ∀ b : ℝ, 0 < b →
        let η := (W : ℝ) * M.maxKL A_set - (C₀ + C_reg * Real.log (W : ℝ))
        let M₂ := (W : ℝ) ^ 2 * C₂
        0 < η →
        ∫ ω, delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) 0 ω ∂(M.postLaw 0 A_set) ≤
          (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := by
  obtain ⟨v', _, _, C₂, hC₂, hC₀, hC_reg, hmain⟩ :=
    repaired_lemma2_delay_zero_le_explicit M hsg hA
  exact ⟨_, _, C₂, hC₀, hC_reg, hC₂, hmain⟩

/-- **Repaired Lemma 2 (`c * (1 + √b)` corollary)**: for any `W ≥ 1` with positive drift
`η = W * M.maxKL A_set - (C₀ + C_reg * log W) > 0`, there exists `c > 0` (independent of `b`)
such that for all `b > 0`,
`E_{0, A}[delayRV T_b 0] ≤ W * (b + c * (1 + √b)) / η`. -/
theorem repaired_lemma2_delay_zero_le_linear_sqrt (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    ∃ C₀ C_reg : ℝ, 0 ≤ C₀ ∧ 0 ≤ C_reg ∧
      ∀ W : ℕ, 1 ≤ W →
        let η := (W : ℝ) * M.maxKL A_set - (C₀ + C_reg * Real.log (W : ℝ))
        0 < η → ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b →
          ∫ ω, delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) 0 ω ∂(M.postLaw 0 A_set) ≤
            (W : ℝ) * (b + c * (1 + Real.sqrt b)) / η := by
  obtain ⟨C₀, C_reg, C₂, hC₀, hC_reg, hC₂, hmain⟩ := repaired_lemma2_delay_zero_le M hsg hA
  refine ⟨C₀, C_reg, hC₀, hC_reg, fun W hW hη ↦ ?_⟩
  let η : ℝ := (W : ℝ) * M.maxKL A_set - (C₀ + C_reg * Real.log (W : ℝ))
  let M₂ := (W : ℝ) ^ 2 * C₂
  have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  let c : ℝ := max 1 (max (2 * Real.sqrt (M₂ / η)) (M₂ / η))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨c, hc_pos, fun b hb ↦ ?_⟩
  have h1 := hmain W hW b hb hη
  have hc1 : 2 * Real.sqrt (M₂ / η) ≤ c := (le_max_left _ _).trans (le_max_right 1 _)
  have hc2 : M₂ / η ≤ c := (le_max_right _ _).trans (le_max_right 1 _)
  have hsqrt_eq : 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) =
      (2 * Real.sqrt (M₂ / η) * Real.sqrt b) / η := by
    rw [Real.sqrt_mul hM₂ b, Real.sqrt_div hM₂ η]
    have hη_ne : η ≠ 0 := hη.ne'
    have hsq_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    field_simp
  have hsq_eq : M₂ / η ^ 2 = (M₂ / η) / η := by
    have hη_ne : η ≠ 0 := hη.ne'; field_simp
  have hfrac_le : b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2 ≤
      (b + c * (1 + Real.sqrt b)) / η := by
    rw [hsqrt_eq, hsq_eq, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hη.le
    have hmul_b : 2 * Real.sqrt (M₂ / η) * Real.sqrt b ≤ c * Real.sqrt b :=
      mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg b)
    linarith
  calc ∫ ω, delayRV (cuSumStoppingTime M (ucbCuSumPolicy M v W) b) 0 ω ∂(M.postLaw 0 A_set)
      ≤ (W : ℝ) * (b / η + 2 * Real.sqrt (M₂ * b) / (η * Real.sqrt η) + M₂ / η ^ 2) := h1
    _ ≤ (W : ℝ) * ((b + c * (1 + Real.sqrt b)) / η) :=
        mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg W)
    _ = (W : ℝ) * (b + c * (1 + Real.sqrt b)) / η := (mul_div_assoc _ _ _).symm

/-- **Theorem 1 (First-order asymptotic optimality of UCB-CuSum)**: given
`hsg : HasSubgaussianLLR M v`, `hA : A_set.Nonempty`, and `ε > 0`, there exist `W₀ ≥ 2` and
`δ > 0` such that for all `W ≥ W₀` and `γ > 1` with `W ≤ δ * log γ`, UCB-CuSum with threshold
`b = log γ` satisfies both `MTFA ≥ γ` and `WADD ≤ (1 + ε) * (log γ / M.maxKL A_set)`. -/
theorem ucbCuSum_asymptotic_optimality (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        ENNReal.ofReal γ ≤ M.mtfa (cuSumStoppingTime M (ucbCuSumPolicy M v W) (Real.log γ)) ∧
        M.wadd A_set (ucbCuSumPolicy M v W)
          (cuSumStoppingTime M (ucbCuSumPolicy M v W) (Real.log γ)) ≤
          ENNReal.ofReal ((1 + ε) * (Real.log γ / M.maxKL A_set)) := by
  have hI : 0 < M.maxKL A_set := M.maxKL_pos hA hsg.klDiv_pos
  obtain ⟨C₀, C_reg, C₂, hC₀, hC_reg, hC₂, hlem2⟩ := repaired_lemma2_delay_zero_le M hsg hA
  obtain ⟨W₀, hW₀, δ, hδ, hasymp⟩ := asymptotic_window_delay_bound hI hC₀ hC_reg hC₂ hε
  refine ⟨W₀, hW₀, δ, hδ, fun W hW γ hγ hw_δ ↦ ?_⟩
  have hW1 : 1 ≤ W := by omega
  have hb_pos : 0 < Real.log γ := Real.log_pos hγ
  obtain ⟨hη_pos, hbound⟩ := hasymp W hW γ hγ hw_δ
  refine ⟨ofReal_le_mtfa_ucbCuSum M v W (zero_lt_one.trans hγ), ?_⟩
  have h1 := wadd_cuSum_le_add_delay_zero M hsg hW1 hb_pos hA
  have h2 := hlem2 W hW1 (Real.log γ) hb_pos hη_pos
  exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Filter-limit upper bound on the normalized UCB-CuSum detection delay ratio: as `γ → ∞`,
`W → ∞`, and `W / log γ → 0`, eventually `WADD.toReal / (log γ / M.maxKL A_set) ≤ 1 + ε`. -/
theorem ucbCuSum_wadd_ratio_eventually {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ}
    (M : BanditQCDModel α K) [NeZero K] {v : ℝ} (hsg : HasSubgaussianLLR M v)
    {A_set : Finset (Fin K)} (hA : A_set.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hγ : Tendsto γ l atTop)
    (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    ∀ᶠ n in l,
      ENNReal.ofReal (γ n) ≤
        M.mtfa (cuSumStoppingTime M (ucbCuSumPolicy M v (W n)) (Real.log (γ n))) ∧
      (M.wadd A_set (ucbCuSumPolicy M v (W n))
        (cuSumStoppingTime M (ucbCuSumPolicy M v (W n)) (Real.log (γ n)))).toReal /
        (Real.log (γ n) / M.maxKL A_set) ≤ 1 + ε := by
  have hI : 0 < M.maxKL A_set := M.maxKL_pos hA hsg.klDiv_pos
  obtain ⟨W₀, _, δ, hδ, hopt⟩ := ucbCuSum_asymptotic_optimality M hsg hA hε
  have hev_W : ∀ᶠ n in l, W₀ ≤ W n := by
    filter_upwards [hW.eventually (eventually_ge_atTop (W₀ : ℝ))] with n hn
    exact Nat.cast_le.mp hn
  have hev_γ : ∀ᶠ n in l, 1 < γ n := hγ.eventually (eventually_gt_atTop 1)
  have hev_ratio : ∀ᶠ n in l, (W n : ℝ) / Real.log (γ n) < δ :=
    (tendsto_order.mp hW_ratio).2 δ hδ
  filter_upwards [hev_W, hev_γ, hev_ratio] with n hWn hγn hratio_n
  have hb_pos : 0 < Real.log (γ n) := Real.log_pos hγn
  have hw_δ : (W n : ℝ) ≤ δ * Real.log (γ n) := ((div_lt_iff₀ hb_pos).mp hratio_n).le
  obtain ⟨hmtfa, hwadd⟩ := hopt (W n) hWn (γ n) hγn hw_δ
  refine ⟨hmtfa, ?_⟩
  have hunit_pos : 0 < Real.log (γ n) / M.maxKL A_set := div_pos hb_pos hI
  have htoReal : (M.wadd A_set (ucbCuSumPolicy M v (W n))
      (cuSumStoppingTime M (ucbCuSumPolicy M v (W n)) (Real.log (γ n)))).toReal ≤
      (1 + ε) * (Real.log (γ n) / M.maxKL A_set) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hwadd
  exact (div_le_iff₀ hunit_pos).mpr htoReal

end Lemma2AndTheorem1

end Papers.arxiv_2603_28563
