module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32727.Bellman
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Tightness Witnesses, Exponential Divergence Bias-Span Lower Bound, and Hard MDP Family

This module formalizes the metric-uncertainty span-tightness witnesses (`remark_tv_span_attained`,
`remark_wasserstein_span_attained`), the sharp exponential `p_∧^{-(|\mathcal S| - 1)}` bias-span
lower bound under KL and `f_k` divergence uncertainty (`thm_divergence_bias_span_lower_bound`), and
the three-state weakly communicating non-unichain benchmark MDP family (`hardMDPKernel`,
`hardMDPReward`) from Section 3.2, Section 4, and Appendix F of Chenyu Lu, Zijun Chen, and Nian Si,
*Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak
Communication* (`arXiv:2609.32727v1`).

## Main declarations

- `Papers.arxiv_2609_32727.tvTightKernel`, `Papers.arxiv_2609_32727.tvTightReward`,
  `Papers.arxiv_2609_32727.tvTightBias`, `Papers.arxiv_2609_32727.remark_tv_span_attained`
- `Papers.arxiv_2609_32727.TwoStateMetric`, `Papers.arxiv_2609_32727.wassersteinTightKernel`,
  `Papers.arxiv_2609_32727.wassersteinTightReward`,
  `Papers.arxiv_2609_32727.wassersteinTightBias`,
  `Papers.arxiv_2609_32727.remark_wasserstein_span_attained`
- `Papers.arxiv_2609_32727.thm_divergence_bias_span_lower_bound`
- `Papers.arxiv_2609_32727.hardMDPKernel`, `Papers.arxiv_2609_32727.hardMDPReward`,
  `Papers.arxiv_2609_32727.isTransitionKernel_hardMDPKernel`,
  `Papers.arxiv_2609_32727.isRewardBounded_hardMDPReward`,
  `Papers.arxiv_2609_32727.minSupport_hardMDPKernel`,
  `Papers.arxiv_2609_32727.isWeaklyCommunicating_hardMDPKernel`,
  `Papers.arxiv_2609_32727.not_isUnichain_hardMDPKernel_action0`

## Source correspondence

- `appendices/MainResults.tex` (`arXiv:2609.32727v1`, lines 729–771):
  - `\label{remark:attained}`: `remark_tv_span_attained`, `remark_wasserstein_span_attained`.
- `sections/SRectangularAndSARectangularDR_AMDP.tex` (lines 278–288) and
  `appendices/MainResults.tex` (lines 773–858) (`arXiv:2609.32727v1`):
  - `\label{thm:divergence-bias-span-lower-bound}`: `thm_divergence_bias_span_lower_bound`.
- `sections/NumericalExperiments.tex` (`arXiv:2609.32727v1`, lines 12–36) and
  `figures/nominal_mdp_diagram.png`:
  - `\label{def:hard-mdp-family}`: `hardMDPKernel`, `hardMDPReward`,
    `isTransitionKernel_hardMDPKernel`, `isRewardBounded_hardMDPReward`,
    `minSupport_hardMDPKernel`, `isWeaklyCommunicating_hardMDPKernel`,
    `not_isUnichain_hardMDPKernel_action0`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Single-Action Rectangularity Coincidence and Two-State Tightness Witnesses -/

section SingleActionAndTightness

private lemma matrix_pow_absorbing_row {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (s : S) (hs : ∀ y, M s y = if y = s then 1 else 0) :
    ∀ n : ℕ, ∀ y : S, (M ^ n) s y = if y = s then 1 else 0
  | 0, y => by rw [pow_zero]; simp [Matrix.one_apply, eq_comm]
  | n + 1, y => by
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single s
      (fun z _ hz ↦ by rw [matrix_pow_absorbing_row M s hs n z]; simp [hz])
      (fun h ↦ (h (Finset.mem_univ s)).elim), matrix_pow_absorbing_row M s hs n s, hs y]; simp

private lemma wassersteinDist_nonneg {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (ℓ : ℝ) (q p : S → ℝ) : 0 ≤ wassersteinDist ℓ q p := by
  rw [wassersteinDist_def]; refine Real.rpow_nonneg (Real.sInf_nonneg ?_) _
  rintro _ ⟨ξ, hξ, rfl⟩; exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)

private lemma tvSSet_unit_eq_tvSASet {S : Type*} [Fintype S] (P : S → Unit → S → ℝ) (δ : ℝ) :
    tvSSet P δ = tvSASet P δ := by ext s q_s; simp [Unique.forall_iff]

private lemma wassersteinSSet_unit_eq_wassersteinSASet {S : Type*} [Fintype S]
    [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (P : S → Unit → S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    wassersteinSSet ℓ P δ = wassersteinSASet ℓ P δ := by
  ext s q_s; simp only [mem_wassersteinSSet_iff, mem_wassersteinSASet_iff,
    mem_wassersteinLocalSet_iff, Unique.forall_iff, Fintype.univ_punit, Finset.sum_singleton,
    Fintype.card_unit, Nat.cast_one, one_mul]
  exact and_congr_right fun _ ↦
    Real.rpow_le_rpow_iff (wassersteinDist_nonneg ℓ (q_s ()) (P s ())) hδ (by linarith)

private lemma klSSet_unit_eq_klSASet {S : Type*} [Fintype S] (P : S → Unit → S → ℝ) (δ : ℝ) :
    klSSet P δ = klSASet P δ := by
  ext s q_s; simp only [mem_klSSet_iff, mem_klSASet_iff, mem_klLocalSet_iff, Unique.forall_iff,
    Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one, one_mul, and_assoc]

private lemma fkSSet_unit_eq_fkSASet {S : Type*} [Fintype S] (k : ℝ) (P : S → Unit → S → ℝ)
    (δ : ℝ) : fkSSet k P δ = fkSASet k P δ := by
  ext s q_s; simp only [mem_fkSSet_iff, mem_fkSASet_iff, mem_fkLocalSet_iff, Unique.forall_iff,
    Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one, one_mul, and_assoc]

private lemma optAvgBellmanOp_saLift_unit {S : Type*} [Fintype S]
    {P_sa : S → Unit → Set (S → ℝ)} (hne : ∀ s a, (P_sa s a).Nonempty)
    (hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q) (r : S → Unit → S → ℝ) (v : S → ℝ) (s : S) :
    optAvgBellmanOp (saLift P_sa) r v s =
      sInf ((fun q : S → ℝ ↦ expect q (fun x ↦ r s () x + v x)) '' P_sa s ()) := by
  rw [optAvgBellmanOp_saLift hne hprob r v s]
  have huniv : (Finset.univ : Finset Unit) = {()} := by ext x; simp
  simp only [huniv, Finset.sup'_singleton]

private lemma isConstantGainSolution_twoPoint {S : Type*} [Fintype S] (e : Fin 2 ≃ S)
    {α : ℝ} (hα₀ : 0 < α) {P_sa : S → Unit → Set (S → ℝ)} {r : S → Unit → S → ℝ} {u : S → ℝ}
    (hr0 : ∀ x, r (e 0) () x = 1) (hr1 : ∀ x, r (e 1) () x = 0)
    (hu0 : u (e 0) = 1 / α) (hu1 : u (e 1) = 0) (hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q)
    (h0_le : ∀ q ∈ P_sa (e 0) (), q (e 1) ≤ α)
    (h0_mem : ∃ q₀ ∈ P_sa (e 0) (), q₀ (e 0) = 1 - α ∧ q₀ (e 1) = α)
    (h1_mem : ∃ q₁ ∈ P_sa (e 1) (), q₁ (e 0) = 0 ∧ q₁ (e 1) = 1) :
    IsConstantGainSolution (saLift P_sa) r u 0 := by
  obtain ⟨q₀, hq₀_mem, hq₀_0, hq₀_1⟩ := h0_mem; obtain ⟨q₁, hq₁_mem, hq₁_0, hq₁_1⟩ := h1_mem
  have hne : ∀ s a, (P_sa s a).Nonempty := fun s _ ↦ by
    obtain ⟨i, rfl⟩ := e.surjective s
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      [exact ⟨q₀, hq₀_mem⟩; exact ⟨q₁, hq₁_mem⟩]
  have hbdd : ∀ s : S,
      BddBelow ((fun q : S → ℝ ↦ expect q (fun x ↦ r s () x + u x)) '' P_sa s ()) := fun s ↦
    ⟨-‖fun x ↦ r s () x + u x‖, fun _ ⟨q, hq, h⟩ ↦ h ▸
      neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hprob s () q hq) _))⟩
  have hsum2 : ∀ f : S → ℝ, ∑ x : S, f x = f (e 0) + f (e 1) := fun f ↦ by
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  rw [isConstantGainSolution_iff]; ext s; obtain ⟨i, rfl⟩ := e.surjective s
  rw [optAvgBellmanOp_saLift_unit hne hprob r u (e i)]
  simp only [Pi.add_apply, Function.const_apply, add_zero]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [hu0]; refine le_antisymm (le_trans (csInf_le (hbdd (e 0)) ⟨q₀, hq₀_mem, rfl⟩) ?_)
      (le_csInf ((hne (e 0) ()).image _) fun _ ⟨q, hq, h⟩ ↦ ?_)
    · dsimp only; rw [expect_def, hsum2, hr0, hr0, hu0, hu1, hq₀_0, hq₀_1]
      field_simp [hα₀.ne']; linarith
    · subst h; dsimp only
      have hq_sum : q (e 0) + q (e 1) = 1 := by
        rw [← hsum2]; exact (hprob (e 0) () q hq).sum_eq_one
      have hmul := mul_le_mul_of_nonneg_right (by linarith [h0_le q hq] : 1 - α ≤ q (e 0))
        (by positivity : 0 ≤ 1 / α)
      have halg : 1 + (1 - α) * (1 / α) = 1 / α := by field_simp [hα₀.ne']; ring
      rw [expect_def, hsum2, hr0, hr0, hu0, hu1]; linarith
  · rw [hu1]; refine le_antisymm (le_trans (csInf_le (hbdd (e 1)) ⟨q₁, hq₁_mem, rfl⟩) ?_)
      (le_csInf ((hne (e 1) ()).image _) fun _ ⟨q, hq, h⟩ ↦ ?_)
    · dsimp only; rw [expect_def, hsum2, hr1, hr1, hu0, hu1, hq₁_0, hq₁_1]; linarith
    · subst h; dsimp only; rw [expect_def, hsum2, hr1, hr1, hu0, hu1]
      linarith [mul_nonneg ((hprob (e 1) () q hq).nonneg (e 0)) (by positivity : 0 ≤ 1 / α)]

/-- Nominal transition kernel on `Fin 2 × Unit` attaining `1 / δ` bias span under TV uncertainty. -/
def tvTightKernel (δ : ℝ) (s : Fin 2) (_ : Unit) (s' : Fin 2) : ℝ :=
  if s = 0 then (if s' = 0 then 1 else 0) else (if s' = 0 then δ else 1 - δ)

/-- Reward function `r(0, (), ·) = 1`, `r(1, (), ·) = 0` for the two-state TV witness. -/
def tvTightReward (s : Fin 2) (_ : Unit) (_ : Fin 2) : ℝ := if s = 0 then 1 else 0

/-- Optimal bias vector `u_star = ![1 / δ, 0]` for the two-state TV witness. -/
def tvTightBias (δ : ℝ) : Fin 2 → ℝ := ![1 / δ, 0]

/-- `tvTightKernel δ` is a valid transition kernel for every `δ ∈ [0, 1]`. -/
theorem isTransitionKernel_tvTightKernel {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsTransitionKernel (tvTightKernel δ) := fun s _ ↦ isProbDist_iff.mpr
  ⟨fun s' ↦ by fin_cases s <;> fin_cases s' <;> dsimp [tvTightKernel] <;> linarith,
    by fin_cases s <;> { rw [Fin.sum_univ_two]; dsimp [tvTightKernel]; ring }⟩

/-- `tvTightReward` takes values in `[0, 1]`. -/
theorem isRewardBounded_tvTightReward : IsRewardBounded tvTightReward := fun s _ _ ↦ by
  fin_cases s <;> simp [tvTightReward]

/-- For `δ > 0`, `spanNorm (tvTightBias δ) = 1 / δ`. -/
theorem spanNorm_tvTightBias {δ : ℝ} (hδ₀ : 0 < δ) : spanNorm (tvTightBias δ) = 1 / δ := by
  refine le_antisymm (spanNorm_le_iff.mpr fun i j ↦ ?_)
    (by simpa [tvTightBias] using sub_le_spanNorm (tvTightBias δ) 0 1)
  fin_cases i <;> fin_cases j <;> dsimp [tvTightBias] <;> linarith [one_div_pos.mpr hδ₀]

/-- Tightness of the `1 / δ` bias-span bound under SA- and S-rectangular TV uncertainty. -/
theorem remark_tv_span_attained {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsTransitionKernel (tvTightKernel δ) ∧ IsRewardBounded tvTightReward ∧
      IsConstantGainSolution (tvSASet (tvTightKernel δ) δ) tvTightReward (tvTightBias δ) 0 ∧
      IsConstantGainSolution (tvSSet (tvTightKernel δ) δ) tvTightReward (tvTightBias δ) 0 ∧
      spanNorm (tvTightBias δ) = 1 / δ := by
  have hsol_sa :
      IsConstantGainSolution (tvSASet (tvTightKernel δ) δ) tvTightReward (tvTightBias δ) 0 := by
    rw [tvSASet_eq_saLift]; refine isConstantGainSolution_twoPoint (Equiv.refl (Fin 2)) hδ₀
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl (fun _ _ _ hq ↦ hq.1) ?_ ?_ ?_
    · rintro q ⟨hqp, htv⟩
      have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hqp.sum_eq_one
      rw [finTvDist_apply, Fin.sum_univ_two] at htv; dsimp [Equiv.refl, tvTightKernel] at htv ⊢
      rw [sub_zero, abs_of_nonpos (by linarith [hqp.le_one 0]), abs_of_nonneg (hqp.nonneg 1)] at htv
      linarith
    · refine ⟨![1 - δ, δ], ⟨isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith,
        by rw [Fin.sum_univ_two]; dsimp; ring⟩, ?_⟩, rfl, rfl⟩
      rw [finTvDist_apply, Fin.sum_univ_two]; dsimp [Equiv.refl, tvTightKernel]
      rw [show 1 - δ - 1 = -δ by ring, sub_zero, abs_neg, abs_of_pos hδ₀]; linarith
    · refine ⟨![0, 1], ⟨isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp <;> norm_num,
        by rw [Fin.sum_univ_two]; dsimp; ring⟩, ?_⟩, rfl, rfl⟩
      rw [finTvDist_apply, Fin.sum_univ_two]; dsimp [Equiv.refl, tvTightKernel]
      rw [zero_sub, abs_neg, show 1 - (1 - δ) = δ by ring, abs_of_pos hδ₀]; linarith
  exact ⟨isTransitionKernel_tvTightKernel hδ₀.le hδ₁, isRewardBounded_tvTightReward, hsol_sa,
    by rwa [tvSSet_unit_eq_tvSASet], spanNorm_tvTightBias hδ₀⟩

/-- Two-state carrier `{0, 1}` equipped with the discrete metric of diameter `c > 0`. -/
structure TwoStateMetric (c : ℝ) (hc : 0 < c) where
  /-- Underlying `Fin 2` state index (`0` for `s_+`, `1` for `s_-`). -/
  val : Fin 2

instance instDecidableEqTwoStateMetric {c : ℝ} (hc : 0 < c) :
    DecidableEq (TwoStateMetric c hc) := fun a b ↦
  decidable_of_iff (a.val = b.val) ⟨fun h ↦ by cases a; cases b; congr, congrArg TwoStateMetric.val⟩

/-- Canonical bijection `Fin 2 ≃ TwoStateMetric c hc`. -/
def twoStateEquiv {c : ℝ} (hc : 0 < c) : Fin 2 ≃ TwoStateMetric c hc :=
  ⟨TwoStateMetric.mk, TwoStateMetric.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance instFintypeTwoStateMetric {c : ℝ} (hc : 0 < c) : Fintype (TwoStateMetric c hc) :=
  Fintype.ofEquiv (Fin 2) (twoStateEquiv hc)
instance instNonemptyTwoStateMetric {c : ℝ} (hc : 0 < c) : Nonempty (TwoStateMetric c hc) := ⟨⟨0⟩⟩
instance instDistTwoStateMetric {c : ℝ} (hc : 0 < c) : Dist (TwoStateMetric c hc) where
  dist x y := if x = y then 0 else c

private lemma dist_twoStateMetric_apply {c : ℝ} (hc : 0 < c) (x y : TwoStateMetric c hc) :
    dist x y = if x = y then 0 else c := rfl
private lemma twoStateMetric_zero_ne_one {c : ℝ} (hc : 0 < c) :
    (⟨0⟩ : TwoStateMetric c hc) ≠ ⟨1⟩ := fun h ↦ Fin.zero_ne_one (congrArg TwoStateMetric.val h)

instance instMetricSpaceTwoStateMetric {c : ℝ} (hc : 0 < c) :
    MetricSpace (TwoStateMetric c hc) where
  dist_self x := by simp [dist_twoStateMetric_apply]
  dist_comm x y := by
    by_cases h : x = y <;> [ (subst h; rfl); simp [dist_twoStateMetric_apply, h, Ne.symm h] ]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp only [dist_twoStateMetric_apply, ↓reduceIte]; split_ifs <;> linarith
    · by_cases hxy : x = y
      · subst hxy; simp [dist_twoStateMetric_apply, hxz]
      · simp only [dist_twoStateMetric_apply, hxz, hxy, ↓reduceIte]; split_ifs <;> linarith
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_twoStateMetric_apply] at h; split_ifs at h with hxy <;> [exact hxy; linarith]

/-- Maximum pairwise distance on `TwoStateMetric c hc` equals `c`. -/
theorem diam_twoStateMetric {c : ℝ} (hc : 0 < c) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun p : TwoStateMetric c hc × TwoStateMetric c hc ↦ dist p.1 p.2) = c := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_) ?_
  · rw [dist_twoStateMetric_apply]; split_ifs <;> linarith
  · have hle := Finset.le_sup' (fun p : TwoStateMetric c hc × TwoStateMetric c hc ↦ dist p.1 p.2)
      (Finset.mem_univ (⟨0⟩, ⟨1⟩))
    rwa [dist_twoStateMetric_apply,
      ite_eq_right_iff.mpr fun h ↦ (twoStateMetric_zero_ne_one hc h).elim] at hle

private lemma isDiscreteCoupling_mul {S : Type*} [Fintype S] {q p : S → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) : IsDiscreteCoupling q p (fun x y ↦ q x * p y) := by
  rw [isDiscreteCoupling_iff]; exact ⟨fun x y ↦ mul_nonneg (hq.nonneg x) (hp.nonneg y),
    fun x ↦ by rw [← Finset.mul_sum, hp.sum_eq_one, mul_one],
    fun y ↦ by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]⟩

private lemma wassersteinDist_le_of_mul_cost {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) {q p : S → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hcost : (∑ x, ∑ y, dist x y ^ ℓ * (q x * p y)) ≤ δ ^ ℓ) : wassersteinDist ℓ q p ≤ δ := by
  rw [wassersteinDist_def]
  have hnn : ∀ v ∈ {v : ℝ | ∃ ξ, IsDiscreteCoupling q p ξ ∧
      v = ∑ x, ∑ y, dist x y ^ ℓ * ξ x y}, 0 ≤ v := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)
  exact (Real.rpow_le_rpow (Real.sInf_nonneg hnn)
    (le_trans (csInf_le ⟨0, hnn⟩ ⟨_, isDiscreteCoupling_mul hq hp, rfl⟩) hcost)
    (by positivity)).trans_eq (by rw [← Real.rpow_mul hδ, mul_one_div_cancel hℓ.ne', Real.rpow_one])

/-- Nominal transition kernel on `TwoStateMetric c hc × Unit` attaining `(c / δ)^ℓ` bias span. -/
def wassersteinTightKernel {c : ℝ} (hc : 0 < c) (δ ℓ : ℝ) (s : TwoStateMetric c hc) (_ : Unit)
    (s' : TwoStateMetric c hc) : ℝ :=
  if s.val = 0 then (if s'.val = 0 then 1 else 0)
  else (if s'.val = 0 then (δ / c) ^ ℓ else 1 - (δ / c) ^ ℓ)

/-- Reward function `r(s_+, (), ·) = 1`, `r(s_-, (), ·) = 0` on `TwoStateMetric c hc`. -/
def wassersteinTightReward {c : ℝ} (hc : 0 < c) (s : TwoStateMetric c hc) (_ : Unit)
    (_ : TwoStateMetric c hc) : ℝ := if s.val = 0 then 1 else 0

/-- Optimal bias vector `u_star(s_+) = (c / δ)^ℓ`, `u_star(s_-) = 0` on `TwoStateMetric c hc`. -/
def wassersteinTightBias {c : ℝ} (hc : 0 < c) (δ ℓ : ℝ) (s : TwoStateMetric c hc) : ℝ :=
  if s.val = 0 then (c / δ) ^ ℓ else 0

/-- Tightness of the `(c / δ)^ℓ` bias-span bound under SA- and S-rectangular `ℓ`-Wasserstein
uncertainty on `TwoStateMetric c hc`. -/
theorem remark_wasserstein_span_attained {c δ ℓ : ℝ} (hc : 0 < c) (hδ₀ : 0 < δ)
    (hδc : δ ≤ c) (hℓ : 1 ≤ ℓ) :
    IsTransitionKernel (wassersteinTightKernel hc δ ℓ) ∧
      IsRewardBounded (wassersteinTightReward hc) ∧
      IsConstantGainSolution (wassersteinSASet ℓ (wassersteinTightKernel hc δ ℓ) δ)
        (wassersteinTightReward hc) (wassersteinTightBias hc δ ℓ) 0 ∧
      IsConstantGainSolution (wassersteinSSet ℓ (wassersteinTightKernel hc δ ℓ) δ)
        (wassersteinTightReward hc) (wassersteinTightBias hc δ ℓ) 0 ∧
      spanNorm (wassersteinTightBias hc δ ℓ) = (c / δ) ^ ℓ ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : TwoStateMetric c hc × TwoStateMetric c hc ↦ dist p.1 p.2) = c := by
  let α : ℝ := (δ / c) ^ ℓ; have hℓpos : 0 < ℓ := by linarith
  have hdiv_pos : 0 < δ / c := div_pos hδ₀ hc; have hα₀ : 0 < α := Real.rpow_pos_of_pos hdiv_pos ℓ
  have hα₁ : α ≤ 1 := Real.rpow_le_one hdiv_pos.le ((div_le_one hc).mpr hδc) hℓpos.le
  have hinv_α : (c / δ) ^ ℓ = 1 / α := by
    dsimp [α]; rw [one_div, ← Real.inv_rpow hdiv_pos.le, inv_div]
  have hne01 := twoStateMetric_zero_ne_one hc
  have hsum2 : ∀ f : TwoStateMetric c hc → ℝ, ∑ x, f x = f ⟨0⟩ + f ⟨1⟩ := fun f ↦ by
    rw [← Equiv.sum_comp (twoStateEquiv hc), Fin.sum_univ_two]; rfl
  have hcost2 : ∀ ξ : TwoStateMetric c hc → TwoStateMetric c hc → ℝ,
      (∑ x, ∑ y, dist x y ^ ℓ * ξ x y) = c ^ ℓ * (ξ ⟨0⟩ ⟨1⟩ + ξ ⟨1⟩ ⟨0⟩) := fun ξ ↦ by
    simp_rw [hsum2, dist_self, Real.zero_rpow hℓpos.ne', zero_mul, zero_add, add_zero,
      dist_twoStateMetric_apply hc ⟨0⟩ ⟨1⟩, ite_eq_right_iff.mpr fun h ↦ (hne01 h).elim,
      dist_twoStateMetric_apply hc ⟨1⟩ ⟨0⟩, ite_eq_right_iff.mpr fun h ↦ (hne01 (Eq.symm h)).elim]
    ring
  have hcα : c ^ ℓ * α = δ ^ ℓ := by
    dsimp [α]; rw [Real.div_rpow hδ₀.le hc.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc ℓ).ne']
  have hprob2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      IsProbDist (fun x : TwoStateMetric c hc ↦ if x.val = 0 then a else b) :=
    fun a b ha hb hab ↦ isProbDist_iff.mpr
      ⟨fun ⟨i⟩ ↦ by fin_cases i <;> dsimp <;> linarith, by rw [hsum2]; dsimp; exact hab⟩
  have hP : IsTransitionKernel (wassersteinTightKernel hc δ ℓ) := fun ⟨i⟩ _ ↦ by
    fin_cases i <;> [exact hprob2 1 0 zero_le_one le_rfl (add_zero 1);
      exact hprob2 α (1 - α) hα₀.le (by linarith) (by ring)]
  have hr : IsRewardBounded (wassersteinTightReward hc) := fun ⟨i⟩ _ _ ↦ by
    fin_cases i <;> simp [wassersteinTightReward]
  have hspan : spanNorm (wassersteinTightBias hc δ ℓ) = (c / δ) ^ ℓ := by
    have hpos_cδ : 0 < (c / δ) ^ ℓ := Real.rpow_pos_of_pos (div_pos hc hδ₀) ℓ
    refine le_antisymm (spanNorm_le_iff.mpr fun ⟨i⟩ ⟨j⟩ ↦ ?_)
      (by simpa [wassersteinTightBias] using sub_le_spanNorm (wassersteinTightBias hc δ ℓ) ⟨0⟩ ⟨1⟩)
    fin_cases i <;> fin_cases j <;> dsimp [wassersteinTightBias] <;> linarith
  have hsol_sa : IsConstantGainSolution (wassersteinSASet ℓ (wassersteinTightKernel hc δ ℓ) δ)
      (wassersteinTightReward hc) (wassersteinTightBias hc δ ℓ) 0 := by
    rw [wassersteinSASet_eq_saLift]; refine isConstantGainSolution_twoPoint (twoStateEquiv hc) hα₀
      (fun _ ↦ rfl) (fun _ ↦ rfl) hinv_α rfl (fun _ _ _ hq ↦ hq.1) ?_ ?_ ?_
    · rintro q ⟨hqp, hw⟩; dsimp [twoStateEquiv] at hw ⊢
      let S_c := {v : ℝ | ∃ ξ, IsDiscreteCoupling q (wassersteinTightKernel hc δ ℓ ⟨0⟩ ()) ξ ∧
        v = ∑ x, ∑ y, dist x y ^ ℓ * ξ x y}
      have hlow : c ^ ℓ * q ⟨1⟩ ≤ sInf S_c := by
        refine le_csInf ⟨_, _, isDiscreteCoupling_mul hqp (hP ⟨0⟩ ()), rfl⟩ ?_
        rintro _ ⟨ξ, hξ, rfl⟩; rw [hcost2 ξ]
        have hr1 := hξ.sum_snd ⟨1⟩; rw [hsum2] at hr1
        have hc1 := hξ.sum_fst ⟨1⟩; rw [hsum2] at hc1; dsimp [wassersteinTightKernel] at hc1
        exact mul_le_mul_of_nonneg_left (by linarith [hξ.nonneg ⟨0⟩ ⟨1⟩, hξ.nonneg ⟨1⟩ ⟨1⟩])
          (Real.rpow_nonneg hc.le _)
      have hs_nn := le_trans (mul_nonneg (Real.rpow_nonneg hc.le _) (hqp.nonneg ⟨1⟩)) hlow
      rw [wassersteinDist_def] at hw
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hs_nn _) hw hℓpos.le
      rw [← Real.rpow_mul hs_nn, one_div_mul_cancel hℓpos.ne', Real.rpow_one] at hrp
      exact le_of_mul_le_mul_left (by linarith [hcα] : c ^ ℓ * q ⟨1⟩ ≤ c ^ ℓ * α)
        (Real.rpow_pos_of_pos hc ℓ)
    · dsimp [twoStateEquiv]; have hqp := hprob2 (1 - α) α (by linarith) hα₀.le (by ring)
      refine ⟨_, ⟨hqp, wassersteinDist_le_of_mul_cost hℓpos hδ₀.le hqp (hP ⟨0⟩ ()) ?_⟩, rfl, rfl⟩
      rw [hcost2]; dsimp [wassersteinTightKernel]; linarith [hcα]
    · dsimp [twoStateEquiv]; have hqp := hprob2 0 1 le_rfl zero_le_one (zero_add 1)
      refine ⟨_, ⟨hqp, wassersteinDist_le_of_mul_cost hℓpos hδ₀.le hqp (hP ⟨1⟩ ()) ?_⟩, rfl, rfl⟩
      rw [hcost2]; dsimp [wassersteinTightKernel]; linarith [hcα]
  exact ⟨hP, hr, hsol_sa, by rwa [wassersteinSSet_unit_eq_wassersteinSASet hℓ _ hδ₀.le],
    hspan, diam_twoStateMetric hc⟩

end SingleActionAndTightness

/-! ### 2. Exponential Bias-Span Lower Bound for Divergence Uncertainty Sets -/

section DivergenceBiasSpanLowerBound

private def recBias (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 + recBias q m) / q

private lemma recBias_nonneg {q : ℝ} (hq : 0 < q) : ∀ m : ℕ, 0 ≤ recBias q m
  | 0 => le_rfl
  | m + 1 => div_nonneg (by linarith [recBias_nonneg hq m]) hq.le

private lemma recBias_anti {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    ∀ m : ℕ, recBias p m ≤ recBias q m
  | 0 => le_rfl
  | m + 1 => div_le_div₀ (by linarith [recBias_nonneg (hq.trans_le hqp) m, recBias_anti hq hqp m])
      (by linarith [recBias_anti hq hqp m]) hq hqp

private lemma recBias_closed_form {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ m : ℕ, recBias p m = ((p⁻¹) ^ m - 1) / (1 - p)
  | 0 => by simp [recBias]
  | m + 1 => by
    rw [recBias, recBias_closed_form hp₀ hp₁ m, pow_succ]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'; field_simp [hp₀.ne', h1p]; ring

private lemma rpow_neg_sub_one_eq_inv_pow {p : ℝ} (hp₀ : 0 < p) {N : ℕ} (hN : 1 ≤ N) :
    p ^ (-((N : ℝ) - 1)) = (p⁻¹) ^ (N - 1) := by
  rw [show (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hN, Nat.cast_one],
    Real.rpow_neg hp₀.le, Real.rpow_natCast, inv_pow]

private lemma kl_pred_inf_pos {p_wedge δ : ℝ} (hp₀ : 0 < p_wedge) (hp₁ : p_wedge ≤ 1 / 2)
    (hδ : 0 ≤ δ) (hexp : 1 - p_wedge < Real.exp (-δ)) :
    0 < sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧
      t * Real.log (t / p_wedge) + (1 - t) * Real.log ((1 - t) / (1 - p_wedge)) ≤ δ} := by
  have h1p : 0 < 1 - p_wedge := by linarith
  let f : ℝ → ℝ := fun t ↦ t * Real.log (t / p_wedge) + (1 - t) * Real.log ((1 - t) / (1 - p_wedge))
  have hf_eq : f = fun t ↦ p_wedge * ((t / p_wedge) * Real.log (t / p_wedge)) +
      (1 - p_wedge) * (((1 - t) / (1 - p_wedge)) * Real.log ((1 - t) / (1 - p_wedge))) := by
    ext t; dsimp [f]; field_simp [hp₀.ne', h1p.ne']
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact (continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const _))).add
      (continuous_const.mul (Real.continuous_mul_log.comp
        ((continuous_const.sub continuous_id).div_const _)))
  have hcl : IsClosed {t : ℝ | t ∈ Set.Icc 0 1 ∧ f t ≤ δ} :=
    isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hmem := hcl.csInf_mem
    ⟨p_wedge, ⟨hp₀.le, by linarith⟩, by simpa [f, div_self hp₀.ne', div_self h1p.ne'] using hδ⟩
    ⟨0, fun _ ht ↦ ht.1.1⟩
  rcases eq_or_lt_of_le hmem.1.1 with h0 | hpos
  · exfalso; have hle : f (sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧ f t ≤ δ}) ≤ δ := hmem.2
    rw [← h0] at hle; dsimp [f] at hle
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, one_mul, zero_add, one_div,
      Real.log_inv] at hle
    linarith [(Real.log_lt_iff_lt_exp h1p).mpr hexp]
  · exact hpos

private lemma fk_pred_inf_pos {k p_wedge δ : ℝ} (hk : 1 < k) (hp₀ : 0 < p_wedge)
    (hp₁ : p_wedge ≤ 1 / 2) (hδ : 0 ≤ δ) (hδk : δ < p_wedge / k) :
    0 < sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧
      p_wedge * fkGen k (t / p_wedge) + (1 - p_wedge) * fkGen k ((1 - t) / (1 - p_wedge)) ≤ δ} := by
  have h1p_pos : 0 < 1 - p_wedge := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  refine lt_of_lt_of_le (div_pos (mul_pos hk1 (by linarith [(lt_div_iff₀ hk0).mp hδk])) hk0 :
      0 < (k - 1) * (p_wedge - k * δ) / k)
    (le_csInf ⟨p_wedge, ⟨hp₀.le, by linarith⟩,
      by simp [div_self hp₀.ne', div_self h1p_pos.ne', hδ]⟩ fun t ⟨⟨ht₀, ht₁⟩, hfk⟩ ↦ ?_)
  have h1t : 0 ≤ 1 - t := by linarith
  have hnn2 := mul_nonneg h1p_pos.le (fkGen_nonneg hk (div_nonneg h1t h1p_pos.le))
  have hle1 : p_wedge * fkGen k (t / p_wedge) ≤ δ := by linarith
  rw [fkGen_def] at hle1
  have hrpow_nn : 0 ≤ (t / p_wedge) ^ k := Real.rpow_nonneg (div_nonneg ht₀ hp₀.le) k
  have hmul := mul_le_mul_of_nonneg_right hle1 (mul_nonneg hk0.le hk1.le)
  rw [show p_wedge * (((t / p_wedge) ^ k - k * (t / p_wedge) + k - 1) / (k * (k - 1))) *
      (k * (k - 1)) = p_wedge * (t / p_wedge) ^ k - k * t + p_wedge * (k - 1) by
    field_simp [hp₀.ne', hk0.ne', hk1.ne']; ring] at hmul
  rw [div_le_iff₀ hk0]; nlinarith

private def divLowerZero {S : Type*} {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N) : S :=
  e.symm ⟨0, by omega⟩
private def divLowerLast {S : Type*} {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N) : S :=
  e.symm ⟨N - 1, by omega⟩
private def divLowerPred {S : Type*} {N : ℕ} (e : S ≃ Fin N) (s : S) : S :=
  e.symm ⟨(e s).val - 1, by omega⟩
private def divLowerKernel {S : Type*} [DecidableEq S] {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N)
    (p_wedge : ℝ) (s : S) (_ : Unit) (s' : S) : ℝ :=
  if s = divLowerZero hN e then (if s' = divLowerZero hN e then 1 else 0)
  else if s' = divLowerPred e s then p_wedge
  else if s' = divLowerLast hN e then 1 - p_wedge else 0
private def divLowerReward {S : Type*} [DecidableEq S] {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N)
    (s : S) (_ : Unit) (_ : S) : ℝ := if s = divLowerZero hN e then 1 else 0
private def divLowerBall {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (hN : 2 ≤ N)
    (e : S ≃ Fin N) (p_wedge : ℝ) (φ : ℝ → ℝ → ℝ) (δ : ℝ) (s : S) (_ : Unit) : Set (S → ℝ) :=
  {q | IsProbDist q ∧ AbsCont q (divLowerKernel hN e p_wedge s ()) ∧
    (∑ x : S, ({x | 0 < divLowerKernel hN e p_wedge s () x} : Set S).indicator
      (fun x ↦ φ (q x) (divLowerKernel hN e p_wedge s () x)) x) ≤ δ}

private lemma divLower_pred_ne_last {S : Type*} {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N)
    {s : S} (hs : s ≠ divLowerZero hN e) : divLowerPred e s ≠ divLowerLast hN e := fun h ↦ by
  have hv : (e s).val ≠ 0 := fun hv0 ↦ hs (e.injective (by ext; simpa [divLowerZero] using hv0))
  have heq := congrArg (fun x ↦ (e x).val) h
  simp only [divLowerPred, divLowerLast, Equiv.apply_symm_apply] at heq; have := (e s).isLt; omega

private lemma divLower_sum_pair {S : Type*} [Fintype S] {N : ℕ} (hN : 2 ≤ N)
    (e : S ≃ Fin N) {s : S} (hs : s ≠ divLowerZero hN e) (f : S → ℝ)
    (hf : ∀ x : S, x ≠ divLowerPred e s → x ≠ divLowerLast hN e → f x = 0) :
    ∑ x : S, f x = f (divLowerPred e s) + f (divLowerLast hN e) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({divLowerPred e s, divLowerLast hN e})),
    Finset.sum_pair (divLower_pred_ne_last hN e hs)]
  intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hf x hx.1 hx.2

private lemma isTransitionKernel_divLowerKernel {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N) {p_wedge : ℝ} (hp₀ : 0 < p_wedge)
    (hp₁ : p_wedge ≤ 1 / 2) : IsTransitionKernel (divLowerKernel hN e p_wedge) := fun s _ ↦ by
  rw [isProbDist_iff]; by_cases hs : s = divLowerZero hN e
  · subst hs; refine ⟨fun x ↦ by simp only [divLowerKernel, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single (divLowerZero hN e)
      (fun x _ hx ↦ by simp [divLowerKernel, hx]) (fun hz ↦ (hz (Finset.mem_univ _)).elim)]
    simp [divLowerKernel]
  · refine ⟨fun x ↦ by simp only [divLowerKernel, hs, ↓reduceIte]; split_ifs <;> linarith, ?_⟩
    rw [divLower_sum_pair hN e hs _ (fun x h1 h2 ↦ by simp [divLowerKernel, hs, h1, h2])]
    simp [divLowerKernel, hs, (divLower_pred_ne_last hN e hs).symm]

private lemma divLower_direct_span {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {N : ℕ} (hN : 2 ≤ N) (e : S ≃ Fin N) {p_wedge δ : ℝ} (hp₀ : 0 < p_wedge)
    (hp₁ : p_wedge ≤ 1 / 2) (φ : ℝ → ℝ → ℝ) (hφ_diag : ∀ x > 0, φ x x = 0) (hδ : 0 ≤ δ)
    (hinf_pos : 0 < sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧ φ t p_wedge + φ (1 - t) (1 - p_wedge) ≤ δ}) :
    (∃ u_star g_star, IsConstantGainSolution (saLift (divLowerBall hN e p_wedge φ δ))
        (divLowerReward hN e) u_star g_star) ∧
      ∀ u g, IsConstantGainSolution (saLift (divLowerBall hN e p_wedge φ δ))
          (divLowerReward hN e) u g →
        (p_wedge ^ (-((N : ℝ) - 1)) - 1) / (1 - p_wedge) ≤ spanNorm u ∧
          ((p_wedge⁻¹) ^ (N - 1) - 1) / (1 - p_wedge) ≤ spanNorm u := by
  let P := divLowerKernel hN e p_wedge; let r := divLowerReward hN e
  let T_feas : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 1 ∧ φ t p_wedge + φ (1 - t) (1 - p_wedge) ≤ δ}
  let P_sa := divLowerBall hN e p_wedge φ δ; let q_min : ℝ := sInf T_feas
  have h1p_pos : 0 < 1 - p_wedge := by linarith
  have hT_mem : p_wedge ∈ T_feas :=
    ⟨⟨hp₀.le, by linarith⟩, by rw [hφ_diag _ hp₀, hφ_diag _ h1p_pos, add_zero]; exact hδ⟩
  have hT_bdd : BddBelow T_feas := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hP : IsTransitionKernel P := isTransitionKernel_divLowerKernel hN e hp₀ hp₁
  have hcenter : ∀ s : S, P s () ∈ P_sa s () := fun s ↦ ⟨hP s (), absCont_refl _, by
    have h0 : ∑ x : S, ({x | 0 < divLowerKernel hN e p_wedge s () x} : Set S).indicator
        (fun x ↦ φ (divLowerKernel hN e p_wedge s () x)
          (divLowerKernel hN e p_wedge s () x)) x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Set.indicator_apply_eq_zero.mpr fun hx ↦ hφ_diag _ hx
    dsimp only [P_sa, divLowerBall, P]; linarith⟩
  have hne : ∀ s a, (P_sa s a).Nonempty := fun s _ ↦ ⟨P s (), hcenter s⟩
  have hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q := fun _ _ _ hq ↦ hq.1
  have hbdd_exp : ∀ s : S, ∀ v : S → ℝ,
      BddBelow ((fun q : S → ℝ ↦ expect q (fun x ↦ r s () x + v x)) '' P_sa s ()) := fun s v ↦
    ⟨-‖fun x ↦ r s () x + v x‖, fun _ ⟨q, hq, h⟩ ↦ h ▸
      neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hprob s () q hq) _))⟩
  have hbell_s0 : ∀ v : S → ℝ,
      optAvgBellmanOp (saLift P_sa) r v (divLowerZero hN e) = 1 + v (divLowerZero hN e) :=
    fun v ↦ by
      have hq_exp : ∀ q ∈ P_sa (divLowerZero hN e) (),
          expect q (fun x ↦ r (divLowerZero hN e) () x + v x) = 1 + v (divLowerZero hN e) := by
        rintro q ⟨hqp, hqac, -⟩
        have hqx : ∀ x : S, x ≠ divLowerZero hN e → q x = 0 := fun x hx ↦
          hqac x (by simp [divLowerKernel, hx])
        have hq0 : q (divLowerZero hN e) = 1 := by
          have hs := hqp.sum_eq_one; rwa [Finset.sum_eq_single (divLowerZero hN e)
            (fun x _ hx ↦ hqx x hx) (fun hz ↦ (hz (Finset.mem_univ _)).elim)] at hs
        rw [expect_def, Finset.sum_eq_single (divLowerZero hN e)
          (fun x _ hx ↦ by simp [hqx x hx]) (fun hz ↦ (hz (Finset.mem_univ _)).elim)]
        simp [hq0, r, divLowerReward]
      rw [optAvgBellmanOp_saLift_unit hne hprob r v (divLowerZero hN e)]
      exact le_antisymm (le_trans (csInf_le (hbdd_exp _ v) ⟨P _ (), hcenter _, rfl⟩)
        (hq_exp _ (hcenter _)).le) (le_csInf ((hne _ ()).image _) fun _ ⟨q, hq, h⟩ ↦
          h ▸ (hq_exp q hq).ge)
  have hdiv_pair : ∀ s : S, s ≠ divLowerZero hN e → ∀ q : S → ℝ,
      (∑ x : S, ({x | 0 < divLowerKernel hN e p_wedge s () x} : Set S).indicator
        (fun x ↦ φ (q x) (divLowerKernel hN e p_wedge s () x)) x) =
        φ (q (divLowerPred e s)) p_wedge + φ (q (divLowerLast hN e)) (1 - p_wedge) :=
    fun s hs q ↦ by
      have hne_pl := divLower_pred_ne_last hN e hs
      rw [divLower_sum_pair hN e hs _ (fun x h1 h2 ↦ by simp [divLowerKernel, hs, h1, h2])]
      simp [divLowerKernel, hs, hne_pl.symm, hp₀, h1p_pos]
  have hqt_exp : ∀ s : S, s ≠ divLowerZero hN e → ∀ v : S → ℝ, ∀ t ∈ T_feas,
      optAvgBellmanOp (saLift P_sa) r v s ≤
        v (divLowerLast hN e) + t * (v (divLowerPred e s) - v (divLowerLast hN e)) :=
    fun s hs v t ht ↦ by
      have hne_pl := divLower_pred_ne_last hN e hs; rw [optAvgBellmanOp_saLift_unit hne hprob r v s]
      let q_t : S → ℝ := fun x ↦
        if x = divLowerPred e s then t else if x = divLowerLast hN e then 1 - t else 0
      have hqp : IsProbDist q_t := isProbDist_iff.mpr
        ⟨fun x ↦ by dsimp [q_t]; split_ifs <;> linarith [ht.1.1, ht.1.2], by
          rw [divLower_sum_pair hN e hs q_t (fun x h1 h2 ↦ by simp [q_t, h1, h2])]
          simp [q_t, hne_pl.symm]⟩
      have hqac : AbsCont q_t (P s ()) := fun x hx ↦ by
        by_cases h1 : x = divLowerPred e s
        · simp [P, divLowerKernel, hs, h1, hp₀.ne'] at hx
        · by_cases h2 : x = divLowerLast hN e
          · rw [h2] at hx; simp [P, divLowerKernel, hs, hne_pl.symm, h1p_pos.ne'] at hx
          · simp [q_t, h1, h2]
      have hmem : q_t ∈ P_sa s () := ⟨hqp, hqac, by
        rw [hdiv_pair s hs q_t]; simpa [q_t, hne_pl.symm] using ht.2⟩
      refine le_trans (csInf_le (hbdd_exp s v) ⟨q_t, hmem, rfl⟩) (le_of_eq ?_)
      dsimp only; rw [expect_def, divLower_sum_pair hN e hs _
        (fun x h1 h2 ↦ by simp [q_t, h1, h2])]
      simp only [q_t, ↓reduceIte, hne_pl.symm, r, divLowerReward, hs, zero_add]; ring
  have hbell_pos_eq : ∀ s : S, s ≠ divLowerZero hN e → ∀ v : S → ℝ,
      v (divLowerLast hN e) ≤ v (divLowerPred e s) →
      optAvgBellmanOp (saLift P_sa) r v s =
        v (divLowerLast hN e) + q_min * (v (divLowerPred e s) - v (divLowerLast hN e)) :=
    fun s hs v hmono ↦ by
      have hd : 0 ≤ v (divLowerPred e s) - v (divLowerLast hN e) := sub_nonneg.mpr hmono
      refine le_antisymm ?_ ?_
      · rcases eq_or_lt_of_le hd with hd0 | hd_pos
        · have h0 := hqt_exp s hs v p_wedge hT_mem; rw [← hd0, mul_zero] at h0 ⊢; exact h0
        · have hle : (optAvgBellmanOp (saLift P_sa) r v s - v (divLowerLast hN e)) /
              (v (divLowerPred e s) - v (divLowerLast hN e)) ≤ q_min :=
            le_csInf ⟨p_wedge, hT_mem⟩ fun t ht ↦
              (div_le_iff₀ hd_pos).mpr (by linarith [hqt_exp s hs v t ht])
          linarith [(div_le_iff₀ hd_pos).mp hle]
      · rw [optAvgBellmanOp_saLift_unit hne hprob r v s]; refine le_csInf ((hne s ()).image _) ?_
        rintro _ ⟨q, ⟨hqp, hqac, hdiv⟩, rfl⟩; dsimp only
        have hq_out : ∀ x : S, x ≠ divLowerPred e s → x ≠ divLowerLast hN e → q x = 0 :=
          fun x h1 h2 ↦ hqac x (by simp [divLowerKernel, hs, h1, h2])
        have hq_sum : q (divLowerPred e s) + q (divLowerLast hN e) = 1 := by
          have hs1 := hqp.sum_eq_one; rwa [divLower_sum_pair hN e hs q hq_out] at hs1
        rw [hdiv_pair s hs q] at hdiv
        have hqm : q_min ≤ q (divLowerPred e s) := csInf_le hT_bdd ⟨⟨hqp.nonneg _, hqp.le_one _⟩,
          by rwa [show 1 - q (divLowerPred e s) = q (divLowerLast hN e) by linarith]⟩
        rw [expect_def, divLower_sum_pair hN e hs _ (fun x h1 h2 ↦ by simp [hq_out x h1 h2])]
        simp only [r, divLowerReward, hs, ↓reduceIte, zero_add]
        rw [show q (divLowerLast hN e) = 1 - q (divLowerPred e s) by linarith]
        nlinarith [mul_le_mul_of_nonneg_right hqm hd]
  let u_star : S → ℝ := fun s ↦ recBias q_min (N - 1 - (e s).val)
  have hu_star_sol : IsConstantGainSolution (saLift P_sa) r u_star 1 := by
    rw [isConstantGainSolution_iff]; ext s; by_cases hs : s = divLowerZero hN e
    · rw [hs, hbell_s0]; simp [add_comm]
    · have hv0 : (e s).val ≠ 0 := fun h0 ↦
        hs (e.injective (by ext; simpa [divLowerZero] using h0))
      have hu_last : u_star (divLowerLast hN e) = 0 := by simp [u_star, divLowerLast, recBias]
      have hu_pred : u_star (divLowerPred e s) = (1 + u_star s) / q_min := by
        simp only [u_star, divLowerPred, Equiv.apply_symm_apply]; have := (e s).isLt
        rw [show N - 1 - ((e s).val - 1) = (N - 1 - (e s).val) + 1 by omega, recBias]
      have hmono : u_star (divLowerLast hN e) ≤ u_star (divLowerPred e s) := by
        rw [hu_last, hu_pred]
        exact div_nonneg (by linarith [recBias_nonneg hinf_pos (N - 1 - (e s).val)]) hinf_pos.le
      rw [hbell_pos_eq s hs u_star hmono, hu_last, zero_add, sub_zero, hu_pred,
        mul_div_cancel₀ _ hinf_pos.ne']; simp [add_comm]
  refine ⟨⟨u_star, 1, hu_star_sol⟩, fun u g hSol ↦ ?_⟩
  have hg : g = 1 := by
    have hz := congr_fun (isConstantGainSolution_iff.mp hSol) (divLowerZero hN e)
    rw [hbell_s0] at hz; simp only [Pi.add_apply, Function.const_apply] at hz; linarith
  subst hg; let w : S → ℝ := u + Function.const S (-u (divLowerLast hN e))
  have hw_sol : IsConstantGainSolution (saLift P_sa) r w 1 := by
    rw [isConstantGainSolution_iff] at hSol ⊢
    have hState : IsStateUncertaintySet (saLift P_sa) :=
      ⟨fun s ↦ ⟨fun _ ↦ P s (), fun _ ↦ hcenter s⟩, fun s q_s hq a ↦ hprob s a (q_s a) (hq a)⟩
    rw [optAvgBellmanOp_add_const hState r u (-u (divLowerLast hN e)), hSol]
    ext x; simp [w, add_right_comm]
  have hw_last : w (divLowerLast hN e) = 0 := by simp [w]
  have hw_rec : ∀ m : ℕ, (hm : m ≤ N - 1) → w (e.symm ⟨N - 1 - m, by omega⟩) = recBias q_min m := by
    intro m; induction m with
    | zero => intro _; simpa [divLowerLast, recBias] using hw_last
    | succ m ih =>
      intro hm
      let s_cur : S := e.symm ⟨N - 1 - m, by omega⟩
      let s_next : S := e.symm ⟨N - 1 - (m + 1), by omega⟩
      have hs_cur : s_cur ≠ divLowerZero hN e := fun h ↦ by
        have hv := congrArg (fun x ↦ (e x).val) h
        simp only [s_cur, divLowerZero, Equiv.apply_symm_apply] at hv; omega
      have hpred_eq : divLowerPred e s_cur = s_next := by
        simp only [divLowerPred, s_cur, s_next, Equiv.apply_symm_apply]; rfl
      have hws : w s_cur = recBias q_min m := ih (by omega)
      have hws_nn : 0 ≤ w s_cur := hws ▸ recBias_nonneg hinf_pos m
      have hbell_val : optAvgBellmanOp (saLift P_sa) r w s_cur = w s_cur + 1 :=
        congr_fun (isConstantGainSolution_iff.mp hw_sol) s_cur
      have hcenter_le := hqt_exp s_cur hs_cur w p_wedge hT_mem
      rw [hbell_val, hw_last, zero_add, sub_zero, hpred_eq] at hcenter_le
      have hnext_nn : w (divLowerLast hN e) ≤ w (divLowerPred e s_cur) := by
        rw [hw_last, hpred_eq]; nlinarith
      rw [hbell_pos_eq s_cur hs_cur w hnext_nn, hw_last, zero_add, sub_zero, hpred_eq] at hbell_val
      rw [recBias, ← hws, eq_div_iff hinf_pos.ne']; linarith
  have hw_s0 : u (divLowerZero hN e) - u (divLowerLast hN e) = recBias q_min (N - 1) := by
    have h0 := hw_rec (N - 1) le_rfl
    rw [show e.symm ⟨N - 1 - (N - 1), by omega⟩ = divLowerZero hN e by
      dsimp [divLowerZero]; congr 1; ext; simp] at h0
    simpa [w, sub_eq_add_neg] using h0
  have hspan_le : ((p_wedge⁻¹) ^ (N - 1) - 1) / (1 - p_wedge) ≤ spanNorm u :=
    calc ((p_wedge⁻¹) ^ (N - 1) - 1) / (1 - p_wedge)
      _ = recBias p_wedge (N - 1) := (recBias_closed_form hp₀ (by linarith) (N - 1)).symm
      _ ≤ recBias q_min (N - 1) := recBias_anti hinf_pos (csInf_le hT_bdd hT_mem) (N - 1)
      _ = u (divLowerZero hN e) - u (divLowerLast hN e) := hw_s0.symm
      _ ≤ spanNorm u := sub_le_spanNorm u _ _
  exact ⟨rpow_neg_sub_one_eq_inv_pow hp₀ (by omega : 1 ≤ N) ▸ hspan_le, hspan_le⟩

/-- Exponential bias-span lower bound under SA- and S-rectangular KL and `f_k` divergence
uncertainty on any finite nontrivial state space `S` (`|S| ≥ 2`) and `0 < p_wedge ≤ 1 / 2`. -/
theorem thm_divergence_bias_span_lower_bound {S : Type*} [Fintype S] [Nontrivial S]
    {p_wedge : ℝ} (hp₀ : 0 < p_wedge) (hp₁ : p_wedge ≤ 1 / 2) :
    ∃ (P : S → Unit → S → ℝ) (hP : IsTransitionKernel P) (r : S → Unit → S → ℝ),
      IsWeaklyCommunicating P hP ∧ IsRewardBounded r ∧ minSupport P = p_wedge ∧
      (∀ δ : ℝ, 0 < δ → 1 - p_wedge < Real.exp (-δ) →
        (∃ u_star g_star, IsConstantGainSolution (klSASet P δ) r u_star g_star) ∧
        (∃ u_star g_star, IsConstantGainSolution (klSSet P δ) r u_star g_star) ∧
        (∀ u_star g_star, IsConstantGainSolution (klSASet P δ) r u_star g_star →
          (p_wedge ^ (-((Fintype.card S : ℝ) - 1)) - 1) / (1 - p_wedge) ≤ spanNorm u_star ∧
          ((p_wedge⁻¹) ^ (Fintype.card S - 1) - 1) / (1 - p_wedge) ≤ spanNorm u_star) ∧
        (∀ u_star g_star, IsConstantGainSolution (klSSet P δ) r u_star g_star →
          (p_wedge ^ (-((Fintype.card S : ℝ) - 1)) - 1) / (1 - p_wedge) ≤ spanNorm u_star ∧
          ((p_wedge⁻¹) ^ (Fintype.card S - 1) - 1) / (1 - p_wedge) ≤ spanNorm u_star)) ∧
      (∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → δ < p_wedge / k →
        (∃ u_star g_star, IsConstantGainSolution (fkSASet k P δ) r u_star g_star) ∧
        (∃ u_star g_star, IsConstantGainSolution (fkSSet k P δ) r u_star g_star) ∧
        (∀ u_star g_star, IsConstantGainSolution (fkSASet k P δ) r u_star g_star →
          (p_wedge ^ (-((Fintype.card S : ℝ) - 1)) - 1) / (1 - p_wedge) ≤ spanNorm u_star ∧
          ((p_wedge⁻¹) ^ (Fintype.card S - 1) - 1) / (1 - p_wedge) ≤ spanNorm u_star) ∧
        (∀ u_star g_star, IsConstantGainSolution (fkSSet k P δ) r u_star g_star →
          (p_wedge ^ (-((Fintype.card S : ℝ) - 1)) - 1) / (1 - p_wedge) ≤ spanNorm u_star ∧
          ((p_wedge⁻¹) ^ (Fintype.card S - 1) - 1) / (1 - p_wedge) ≤ spanNorm u_star)) := by
  classical
  let N := Fintype.card S; have hN : 2 ≤ N := Fintype.one_lt_card
  let e : S ≃ Fin N := Fintype.equivFin S
  let s0 : S := divLowerZero hN e; let s1 : S := e.symm ⟨1, by omega⟩
  let P := divLowerKernel hN e p_wedge; let r := divLowerReward hN e
  have hP : IsTransitionKernel P := isTransitionKernel_divLowerKernel hN e hp₀ hp₁
  have hr : IsRewardBounded r := fun s _ _ ↦ by
    by_cases hs : s = divLowerZero hN e <;> simp [r, divLowerReward, hs]
  have hs1_ne : s1 ≠ divLowerZero hN e := fun h ↦ by
    have hv := congrArg (fun x ↦ (e x).val) h; simp [s1, divLowerZero] at hv
  have hP_s1 : P s1 () s0 = p_wedge := by
    simp [P, divLowerKernel, s0, hs1_ne,
      show divLowerPred e s1 = divLowerZero hN e by simp [divLowerPred, s1, divLowerZero]]
  have hmin : minSupport P = p_wedge := by
    refine le_antisymm (hP_s1 ▸ minSupport_le_of_pos (hP_s1.symm ▸ hp₀)) ?_
    rw [minSupport_def]; refine le_csInf ⟨p_wedge, s1, (), s0, hP_s1.symm ▸ hp₀, hP_s1.symm⟩ ?_
    rintro _ ⟨s, _, s', hpos, rfl⟩; dsimp only [P, divLowerKernel] at hpos ⊢
    by_cases h0 : s = divLowerZero hN e <;>
      { simp only [h0, ↓reduceIte] at hpos ⊢; split_ifs at hpos ⊢ <;> linarith }
  have hwc : IsWeaklyCommunicating P hP := by
    rw [isWeaklyCommunicating_iff]
    refine ⟨{s0}, {s0}ᶜ, disjoint_compl_right, Set.union_compl_self _, ?_, ?_⟩
    · intro x hx y hy; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
      exact ⟨detPolicy (fun _ ↦ ()), isStationaryPolicy_detPolicy _,
        (inducedKernel_communicates_iff _ _ _ _).mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    · intro w hw π hπ
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hw; rw [inducedKernel_isTransient_iff]
      let M := inducedMatrix P π
      have hM : ∀ x y : S, M x y = P x () y := fun x y ↦ by
        have hπ1 : π x () = 1 := by simpa using (hπ x).sum_eq_one
        simp [M, inducedMatrix_apply, hπ1]
      have hM_nn : ∀ m : ℕ, ∀ x y : S, 0 ≤ (M ^ m) x y := fun m ↦ by
        induction m with
        | zero => rw [pow_zero]; intro x y; simp only [Matrix.one_apply]; split_ifs <;> norm_num
        | succ m ih =>
          intro x y; rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hM z y ▸ (hP z ()).nonneg y)
      have h0_abs := matrix_pow_absorbing_row M s0 fun y ↦ by rw [hM]; simp [P, divLowerKernel, s0]
      have hreach : ∀ k : ℕ, (hk : k < N) → 0 < (M ^ k) (e.symm ⟨k, hk⟩) s0 := fun k ↦ by
        induction k with
        | zero => intro _; simp [s0, divLowerZero]
        | succ k ih =>
          intro hk; rw [pow_succ', Matrix.mul_apply]
          let sk1 : S := e.symm ⟨k + 1, hk⟩; let sk : S := e.symm ⟨k, by omega⟩
          have hsk1_ne : sk1 ≠ divLowerZero hN e := fun h ↦ by
            have hv := congrArg (fun x ↦ (e x).val) h; simp [sk1, divLowerZero] at hv
          have hstep : M sk1 sk = p_wedge := by
            rw [hM]; simp [P, divLowerKernel, hsk1_ne,
              show divLowerPred e sk1 = sk by simp [divLowerPred, sk1, sk]]
          calc 0 < p_wedge * (M ^ k) sk s0 := mul_pos hp₀ (ih (by omega))
            _ = M sk1 sk * (M ^ k) sk s0 := by rw [hstep]
            _ ≤ ∑ z, M sk1 z * (M ^ k) z s0 := Finset.single_le_sum
                (fun z _ ↦ mul_nonneg (hM sk1 z ▸ (hP _ ()).nonneg z) (hM_nn k z s0))
                (Finset.mem_univ sk)
      exact ⟨s0, ⟨(e w).val, by simpa [e.symm_apply_apply w] using hreach (e w).val (e w).isLt⟩,
        fun ⟨n, hn⟩ ↦ by linarith [show (M ^ n) s0 w = 0 by simp [h0_abs, hw]]⟩
  refine ⟨P, hP, r, hwc, hr, hmin, ?_, ?_⟩
  · intro δ hδ₀ hexp
    obtain ⟨hex, hall⟩ := divLower_direct_span hN e hp₀ hp₁ (fun q p ↦ q * Real.log (q / p))
      (fun x hx ↦ by simp [div_self hx.ne']) hδ₀.le (kl_pred_inf_pos hp₀ hp₁ hδ₀.le hexp)
    exact ⟨hex, by rwa [klSSet_unit_eq_klSASet], hall,
      fun u g hsol ↦ hall u g (by rwa [klSSet_unit_eq_klSASet] at hsol)⟩
  · intro k hk δ hδ₀ hδk
    obtain ⟨hex, hall⟩ := divLower_direct_span hN e hp₀ hp₁ (fun q p ↦ p * fkGen k (q / p))
      (fun x hx ↦ by simp [div_self hx.ne']) hδ₀.le (fk_pred_inf_pos hk hp₀ hp₁ hδ₀.le hδk)
    exact ⟨hex, by rwa [fkSSet_unit_eq_fkSASet], hall,
      fun u g hsol ↦ hall u g (by rwa [fkSSet_unit_eq_fkSASet] at hsol)⟩

end DivergenceBiasSpanLowerBound

/-! ### 3. Three-State Weakly Communicating Non-Unichain Benchmark Family -/

section HardMDPFamily

/-- Three-state, two-action nominal transition kernel family (`p ∈ (0, 1)`). -/
def hardMDPKernel (p : ℝ) (s : Fin 3) (a : Fin 2) (s' : Fin 3) : ℝ :=
  if s = 0 then
    if a = 0 then (if s' = 0 then p else if s' = 1 then 1 - p else 0)
    else (if s' = 0 then p else if s' = 2 then 1 - p else 0)
  else if s = 1 then
    if a = 0 then (if s' = 1 then 1 else 0) else (if s' = 2 then 1 else 0)
  else if a = 0 then (if s' = 2 then 1 else 0) else (if s' = 1 then 1 else 0)

lemma hardMDPKernel_apply (p : ℝ) (s : Fin 3) (a : Fin 2) (s' : Fin 3) :
    hardMDPKernel p s a s' =
      if s = 0 then
        if a = 0 then (if s' = 0 then p else if s' = 1 then 1 - p else 0)
        else (if s' = 0 then p else if s' = 2 then 1 - p else 0)
      else if s = 1 then
        if a = 0 then (if s' = 1 then 1 else 0) else (if s' = 2 then 1 else 0)
      else if a = 0 then (if s' = 2 then 1 else 0) else (if s' = 1 then 1 else 0) :=
  rfl

/-- Reward function for the three-state benchmark MDP family (`0` at `0`, `1` or `5 / 6` else). -/
def hardMDPReward (s : Fin 3) (a : Fin 2) (_ : Fin 3) : ℝ :=
  if s = 0 then 0 else if a = 0 then 1 else 5 / 6

lemma hardMDPReward_apply (s : Fin 3) (a : Fin 2) (s' : Fin 3) :
    hardMDPReward s a s' = if s = 0 then 0 else if a = 0 then 1 else 5 / 6 :=
  rfl

/-- `hardMDPKernel p` is a valid transition kernel for every `p ∈ (0, 1)`. -/
theorem isTransitionKernel_hardMDPKernel {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsTransitionKernel (hardMDPKernel p) := fun s a ↦ isProbDist_iff.mpr (by
  fin_cases s <;> fin_cases a <;>
    exact ⟨fun s' ↦ by fin_cases s' <;> dsimp [hardMDPKernel] <;> linarith,
      by rw [Fin.sum_univ_three]; dsimp [hardMDPKernel]; ring⟩)

/-- `hardMDPReward` takes values in `[0, 1]`. -/
theorem isRewardBounded_hardMDPReward : IsRewardBounded hardMDPReward := fun s a _ ↦ by
  rw [Set.mem_Icc]; fin_cases s <;> fin_cases a <;> dsimp [hardMDPReward] <;> norm_num

/-- Minimum positive nominal support of `hardMDPKernel p` is `min p (1 - p)` for `p ∈ (0, 1)`. -/
theorem minSupport_hardMDPKernel {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    minSupport (hardMDPKernel p) = min p (1 - p) := by
  refine le_antisymm ?_ (by
    rw [minSupport_def]; refine le_csInf ⟨p, 0, 0, 0, hp₀, rfl⟩ fun _ ⟨s, a, s', hpos, h⟩ ↦ ?_
    subst h; fin_cases s <;> fin_cases a <;> fin_cases s' <;>
      dsimp [hardMDPKernel] at hpos ⊢ <;> linarith [min_le_left p (1 - p), min_le_right p (1 - p)])
  rcases le_total p (1 - p) with hle | hle
  · rw [min_eq_left hle]; have h0 : hardMDPKernel p 0 0 0 = p := rfl
    exact h0 ▸ minSupport_le_of_pos (h0.symm ▸ hp₀)
  · rw [min_eq_right hle]; have h1 : hardMDPKernel p 0 0 1 = 1 - p := rfl
    exact h1 ▸ minSupport_le_of_pos (by rw [h1]; linarith)

/-- For every `p ∈ (0, 1)`, `hardMDPKernel p` is weakly communicating. -/
theorem isWeaklyCommunicating_hardMDPKernel {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsWeaklyCommunicating (hardMDPKernel p) (isTransitionKernel_hardMDPKernel hp₀ hp₁) := by
  let hP := isTransitionKernel_hardMDPKernel hp₀ hp₁
  let C : Set (Fin 3) := {1, 2}; let T : Set (Fin 3) := {0}; rw [isWeaklyCommunicating_iff]
  refine ⟨C, T, by simp [C, T], by ext x; fin_cases x <;> simp [C, T], ?_, ?_⟩
  · intro x hx y hy; let π_swap := detPolicy (fun _ : Fin 3 ↦ (1 : Fin 2))
    have hπ_swap := isStationaryPolicy_detPolicy (fun _ : Fin 3 ↦ (1 : Fin 2))
    refine ⟨π_swap, hπ_swap, (inducedKernel_communicates_iff hP hπ_swap x y).mpr ?_⟩
    let M := inducedMatrix (hardMDPKernel p) π_swap
    have hM12 : (M ^ 1) 1 2 = 1 := by simp [M, π_swap, inducedMatrix_apply, hardMDPKernel]
    have hM21 : (M ^ 1) 2 1 = 1 := by simp [M, π_swap, inducedMatrix_apply, hardMDPKernel]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      [exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩; exact ⟨⟨1, by linarith⟩, ⟨1, by linarith⟩⟩;
        exact ⟨⟨1, by linarith⟩, ⟨1, by linarith⟩⟩; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩]
  · intro w hw π hπ
    rw [Set.mem_singleton_iff] at hw; subst hw; rw [inducedKernel_isTransient_iff]
    let M := inducedMatrix (hardMDPKernel p) π
    have hno_ret : ∀ n : ℕ, ∀ z : Fin 3, z ≠ 0 → (M ^ n) z 0 = 0 := fun n ↦ by
      induction n with
      | zero => intro z hz; simp [hz]
      | succ n ih =>
        intro z hz; rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
        have hM0 : M z 0 = 0 := by
          fin_cases z <;> [exact (hz rfl).elim; simp [M, inducedMatrix_apply, hardMDPKernel];
            simp [M, inducedMatrix_apply, hardMDPKernel]]
        rw [hM0, zero_mul, ih 1 (by decide), ih 2 (by decide), mul_zero, mul_zero, add_zero,
          add_zero]
    have hsum0 : M 0 1 + M 0 2 = 1 - p := by
      have hπ0 : π 0 0 + π 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hπ 0).sum_eq_one
      have h1 : M 0 1 = π 0 0 * (1 - p) := by
        dsimp only [M]; rw [inducedMatrix_apply, Fin.sum_univ_two]; dsimp [hardMDPKernel]; ring
      have h2 : M 0 2 = π 0 1 * (1 - p) := by
        dsimp only [M]; rw [inducedMatrix_apply, Fin.sum_univ_two]; dsimp [hardMDPKernel]; ring
      nlinarith
    by_cases h01 : 0 < M 0 1
    · exact ⟨1, ⟨1, by rwa [pow_one]⟩,
        fun ⟨n, hn⟩ ↦ by rw [hno_ret n 1 (by decide)] at hn; linarith⟩
    · exact ⟨2, ⟨1, by rw [pow_one]; linarith⟩,
        fun ⟨n, hn⟩ ↦ by rw [hno_ret n 2 (by decide)] at hn; linarith⟩

/-- Selecting deterministic action `0` at every state of `hardMDPKernel p` creates two absorbing
states `1` and `2`, so the induced Markov transition matrix is not unichain. -/
theorem not_isUnichain_hardMDPKernel_action0 {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ¬ (inducedMatrix (hardMDPKernel p) (detPolicy (fun _ ↦ 0))).IsUnichain := by
  let d₀ : Fin 3 → Fin 2 := fun _ ↦ 0; let M := inducedMatrix (hardMDPKernel p) (detPolicy d₀)
  have hStoch := isStochasticMatrix_inducedMatrix (isTransitionKernel_hardMDPKernel hp₀ hp₁)
    (isStationaryPolicy_detPolicy d₀)
  have habs1 := matrix_pow_absorbing_row M 1 fun j ↦ by
    fin_cases j <;> simp [M, d₀, inducedMatrix_apply, detPolicy_apply, hardMDPKernel]
  have habs2 := matrix_pow_absorbing_row M 2 fun j ↦ by
    fin_cases j <;> simp [M, d₀, inducedMatrix_apply, detPolicy_apply, hardMDPKernel]
  intro hUni; obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hStoch).mp hUni
  obtain ⟨n₁, hn₁⟩ := hy 1; obtain ⟨n₂, hn₂⟩ := hy 2
  have hy1 : y = 1 := by by_contra h1; linarith [show (M ^ n₁) 1 y = 0 by simp [habs1, h1]]
  have hy2 : y = 2 := by by_contra h2; linarith [show (M ^ n₂) 2 y = 0 by simp [habs2, h2]]
  exact absurd (hy1.symm.trans hy2) (by decide)

end HardMDPFamily

end Papers.arxiv_2609_32727
