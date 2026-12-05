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

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Inf-Sup Constant-Gain Existence, Minimax Duality, Gain Uniqueness, and Weak Communication

This module formalizes the foundational structural lemmas from Appendix A (`BasicProperties.tex`,
lines 28–561) of Chenyu Lu, Zijun Chen, and Nian Si, *Distributionally Robust Average-Reward
Reinforcement Learning: Finite-Sample Guarantees under Weak Communication* (`arXiv:2609.32727v1`):

- Probability simplex compactness and convexity (`isCompact_setOf_isProbDist`,
  `convex_setOf_isProbDist`) and simplex linear-pairing maximization (`sSup_probDist_mul_eq_sup'`).
- Uniform span bounds via taboo transition matrices and vanishing-discount existence of solutions
  to the inf-sup constant-gain equation (`lem_inf_sup_constant_gain_existence`).
- Sion minimax reduction from the inf-sup constant-gain equation to the optimal average-reward
  Bellman equation (`lem_inf_sup_to_optimal_bellman`) and uniqueness of the constant gain
  (`lem_constant_gain_uniqueness`).
- Nonnegativity of discrete Kullback–Leibler and `f_k`-divergences (`klDivDist_nonneg`,
  `fkDivDist_nonneg`), exact transition support preservation
  (`pos_iff_pos_of_isDivergenceUncertainty`), and adversarial weak communication under divergence
  uncertainty (`lem_adversarial_weak_communication`).

## Main declarations

- `Papers.arxiv_2609_32727.isCompact_setOf_isProbDist`,
  `Papers.arxiv_2609_32727.convex_setOf_isProbDist`,
  `Papers.arxiv_2609_32727.sSup_probDist_mul_eq_sup'`
- `Papers.arxiv_2609_32727.lem_inf_sup_constant_gain_existence`
- `Papers.arxiv_2609_32727.lem_inf_sup_to_optimal_bellman`
- `Papers.arxiv_2609_32727.lem_constant_gain_uniqueness`
- `Papers.arxiv_2609_32727.klDivDist_nonneg`,
  `Papers.arxiv_2609_32727.fkDivDist_nonneg`,
  `Papers.arxiv_2609_32727.pos_iff_pos_of_isDivergenceUncertainty`,
  `Papers.arxiv_2609_32727.lem_adversarial_weak_communication`

## Source correspondence

- Lemma `\label{lem:inf-sup-constant-gain-existence}` (`BasicProperties.tex`, lines 28–357):
  `lem_inf_sup_constant_gain_existence`.
- Lemma `\label{lem:inf-sup-to-optimal-bellman}` (`BasicProperties.tex`, lines 362–393):
  `lem_inf_sup_to_optimal_bellman`.
- Lemma `\label{lem:constant-gain-uniqueness}` (`BasicProperties.tex`, lines 397–443):
  `lem_constant_gain_uniqueness`.
- Lemma `\label{prop:adversarial-weak-communication}` (`BasicProperties.tex`, lines 445–561):
  `pos_iff_pos_of_isDivergenceUncertainty`, `lem_adversarial_weak_communication`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Simplex Geometry and Inf-Sup Operator Contraction -/

section SimplexAndInfSup

variable {X S A : Type*}

/-- The probability simplex `{p : X → ℝ | IsProbDist p}` on a finite type is compact. -/
lemma isCompact_setOf_isProbDist [Fintype X] : IsCompact {p : X → ℝ | IsProbDist p} := by
  have hnn : IsClosed {p : X → ℝ | ∀ x, 0 ≤ p x} := by
    rw [show {p : X → ℝ | ∀ x, 0 ≤ p x} = ⋂ x, {p | 0 ≤ p x} by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
  have hsum : IsClosed {p : X → ℝ | ∑ x, p x = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun x _ ↦ continuous_apply x) continuous_const
  exact (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (hnn.inter hsum) fun p hp x _ ↦ hp.mem_Icc x

/-- The probability simplex `{p : X → ℝ | IsProbDist p}` on a finite type is convex. -/
lemma convex_setOf_isProbDist [Fintype X] : Convex ℝ {p : X → ℝ | IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x)), ?_⟩
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.sum_eq_one, hq.sum_eq_one, hab]

/-- Maximizing a linear pairing `∑ a, φ a * f a` over `Δ(A)` reduces to `Finset.univ.sup'`. -/
lemma sSup_probDist_mul_eq_sup' [Fintype A] [Nonempty A] (f : A → ℝ) :
    sSup ((fun φ : A → ℝ ↦ ∑ a : A, φ a * f a) '' {φ | IsProbDist φ}) =
      Finset.univ.sup' Finset.univ_nonempty f := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hne : ({φ : A → ℝ | IsProbDist φ}).Nonempty := ⟨_, isProbDist_ite_eq a₀⟩
  have hle : ∀ φ : A → ℝ, IsProbDist φ →
      ∑ a : A, φ a * f a ≤ Finset.univ.sup' Finset.univ_nonempty f := fun φ hφ ↦ by
    rw [← expect_def]
    exact expect_le_sup_of_isProbDist hφ f
  have hbdd : BddAbove ((fun φ : A → ℝ ↦ ∑ a : A, φ a * f a) '' {φ | IsProbDist φ}) :=
    ⟨Finset.univ.sup' Finset.univ_nonempty f, by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ⟩
  refine le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ))
    (Finset.sup'_le Finset.univ_nonempty f fun a _ ↦ ?_)
  have hmem : f a ∈ (fun φ : A → ℝ ↦ ∑ b : A, φ b * f b) '' {φ | IsProbDist φ} :=
    ⟨_, isProbDist_ite_eq a, by simp⟩
  exact le_csSup hbdd hmem

private lemma infSupAvgOp_eq_sInf_sup' [Fintype S] [Fintype A] [Nonempty A]
    (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (α : ℝ) (u : S → ℝ) (s : S) :
    infSupAvgOp P_set r α u s = sInf ((fun q_s : A → S → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ expect (q_s a) (fun x ↦ r s a x - α + u x))) '' P_set s) := by
  rw [infSupAvgOp_apply]
  congr 1; ext y; simp_rw [sSup_probDist_mul_eq_sup']

private lemma infSupDiscOp_eq_infSupAvgOp [Fintype S] [Fintype A]
    (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    infSupDiscOp P_set r γ v = infSupAvgOp P_set r 0 (γ • v) := by
  ext s
  have h : ∀ a : A, stagePayoff r γ v s a = fun x ↦ r s a x - 0 + (γ • v) x :=
    fun _ ↦ by ext; simp [stagePayoff_apply]
  rw [infSupDiscOp_apply, infSupAvgOp_apply]
  simp_rw [h]

private lemma bddBelow_infSup_sup' [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hP : IsStateUncertaintySet P_set) (g : A → S → ℝ) (s : S) :
    BddBelow ((fun q_s : A → S → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ expect (q_s a) (g a))) '' P_set s) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨-‖g a₀‖, fun _ ⟨q_s, hq, h⟩ ↦ h ▸
    (neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hP.isProbDist hq a₀) _))).trans
      (Finset.le_sup' (fun a ↦ expect (q_s a) (g a)) (Finset.mem_univ a₀))⟩

private lemma infSupAvgOp_le_add_of_le [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ)
    {α₁ α₂ c : ℝ} {u₁ u₂ : S → ℝ} {s : S}
    (hpt : ∀ a x, r s a x - α₁ + u₁ x ≤ (r s a x - α₂ + u₂ x) + c) :
    infSupAvgOp P_set r α₁ u₁ s ≤ infSupAvgOp P_set r α₂ u₂ s + c := by
  rw [infSupAvgOp_eq_sInf_sup', infSupAvgOp_eq_sInf_sup', ← sub_le_iff_le_add]
  refine le_csInf ((hP.nonempty s).image _) fun _ ⟨q_s, hq, h⟩ ↦ ?_
  subst h; rw [sub_le_iff_le_add]
  refine (csInf_le (bddBelow_infSup_sup' hP _ s) ⟨q_s, hq, rfl⟩).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
  have hexp : expect (q_s a) (fun x ↦ r s a x - α₁ + u₁ x) ≤
      expect (q_s a) (fun x ↦ r s a x - α₂ + u₂ x) + c :=
    (expect_mono (hP.isProbDist hq a).nonneg
      (show (fun x ↦ r s a x - α₁ + u₁ x) ≤ (fun x ↦ r s a x - α₂ + u₂ x) + Function.const S c from
        hpt a)).trans_eq (by rw [expect_add, expect_const (hP.isProbDist hq a)])
  exact hexp.trans (add_le_add_left (Finset.le_sup'
    (fun b ↦ expect (q_s b) (fun x ↦ r s b x - α₂ + u₂ x)) (Finset.mem_univ a)) c)

private lemma infSupAvgOp_shift [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ)
    (α d c : ℝ) (u : S → ℝ) :
    infSupAvgOp P_set r (α + d) (u + Function.const S c) =
      infSupAvgOp P_set r α u + Function.const S (c - d) := by
  ext s; simp only [Pi.add_apply, Function.const_apply]
  refine le_antisymm (infSupAvgOp_le_add_of_le hP r fun a x ↦ by simp; ring_nf; exact le_rfl) ?_
  linarith [infSupAvgOp_le_add_of_le hP r (α₁ := α) (α₂ := α + d) (u₁ := u)
    (u₂ := u + Function.const S c) (c := d - c) (s := s) fun a x ↦ by simp; ring_nf; exact le_rfl]

private lemma norm_infSupAvgOp_sub_le [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hP : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (α₁ α₂ : ℝ) (u₁ u₂ : S → ℝ) :
    ‖infSupAvgOp P_set r α₁ u₁ - infSupAvgOp P_set r α₂ u₂‖ ≤ |α₁ - α₂| + ‖u₁ - u₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro s
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (infSupAvgOp_le_add_of_le hP r fun a x ↦ ?_),
    sub_le_iff_le_add'.mpr (infSupAvgOp_le_add_of_le hP r fun a x ↦ ?_)⟩
  · linarith [(show α₂ - α₁ ≤ |α₁ - α₂| by rw [abs_sub_comm]; exact le_abs_self _),
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) x)]
  · linarith [le_abs_self (α₁ - α₂),
      (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) x)]

private lemma exists_infSupDisc_fixedPoint [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hP : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ v' : S → ℝ, infSupDiscOp P_set r γ v' = v' ∧ ∀ s, 0 ≤ v' s ∧ v' s ≤ (1 - γ)⁻¹ := by
  have hcontr : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (infSupDiscOp P_set r γ) :=
    ⟨hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, infSupDiscOp_eq_infSupAvgOp, infSupDiscOp_eq_infSupAvgOp]
      exact (norm_infSupAvgOp_sub_le hP r 0 0 (γ • u) (γ • v)).trans_eq
        (by rw [sub_self, abs_zero, zero_add, ← smul_sub, norm_smul, Real.norm_of_nonneg hγ₀]; rfl)⟩
  refine ⟨hcontr.fixedPoint (infSupDiscOp P_set r γ), hcontr.fixedPoint_isFixedPt, fun s ↦ ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmono : ∀ {u v : S → ℝ}, u ≤ v → infSupDiscOp P_set r γ u ≤ infSupDiscOp P_set r γ v := by
    intro u v huv x; rw [infSupDiscOp_eq_infSupAvgOp, infSupDiscOp_eq_infSupAvgOp]
    simpa using infSupAvgOp_le_add_of_le hP r (c := 0) (s := x) fun a y ↦ by
      simp [Pi.smul_apply]; linarith [mul_le_mul_of_nonneg_left (huv y) hγ₀]
  have h0_le : (0 : S → ℝ) ≤ infSupDiscOp P_set r γ 0 := fun x ↦ by
    rw [Pi.zero_apply, infSupDiscOp_eq_infSupAvgOp, smul_zero, infSupAvgOp_eq_sInf_sup']
    refine le_csInf ((hP.nonempty x).image _) fun _ ⟨q_s, hq, h⟩ ↦ h ▸ ?_
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (Finset.sum_nonneg fun y _ ↦ mul_nonneg ((hP.isProbDist hq a₀).nonneg y)
      (by simp only [sub_zero, Pi.zero_apply, add_zero]; exact hr.nonneg x a₀ y)).trans
      (Finset.le_sup' (fun a ↦ expect (q_s a) (fun y ↦ r x a y - 0 + (0 : S → ℝ) y))
        (Finset.mem_univ a₀))
  have hub_le : infSupDiscOp P_set r γ (Function.const S (1 - γ)⁻¹) ≤
      Function.const S (1 - γ)⁻¹ := fun x ↦ by
    obtain ⟨q₀, hq₀⟩ := hP.nonempty x
    rw [infSupDiscOp_eq_infSupAvgOp, infSupAvgOp_eq_sInf_sup']
    refine (csInf_le (bddBelow_infSup_sup' hP _ x) ⟨q₀, hq₀, rfl⟩).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
    have hid : 1 + γ * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by field_simp [h1γ.ne']; ring
    exact (expect_mono (hP.isProbDist hq₀ a).nonneg fun y : S ↦
      show r x a y - 0 + (γ • Function.const S (1 - γ)⁻¹) y ≤ Function.const S (1 - γ)⁻¹ y by
        simp only [sub_zero, Pi.smul_apply, Function.const_apply, smul_eq_mul]
        linarith [hr.le_one x a y]).trans_eq (expect_const (hP.isProbDist hq₀ a) (1 - γ)⁻¹)
  have hiter : ∀ k : ℕ, (0 : S → ℝ) ≤ (infSupDiscOp P_set r γ)^[k] 0 ∧
      (infSupDiscOp P_set r γ)^[k] (Function.const S (1 - γ)⁻¹) ≤ Function.const S (1 - γ)⁻¹ :=
    fun k ↦ Nat.rec ⟨le_rfl, le_rfl⟩ (fun k ih ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨h0_le.trans (hmono ih.1), (hmono ih.2).trans hub_le⟩) k
  exact ⟨ge_of_tendsto ((continuous_apply s).tendsto _ |>.comp
      (hcontr.tendsto_iterate_fixedPoint 0)) (Eventually.of_forall fun k ↦ (hiter k).1 s),
    le_of_tendsto ((continuous_apply s).tendsto _ |>.comp
      (hcontr.tendsto_iterate_fixedPoint _)) (Eventually.of_forall fun k ↦ (hiter k).2 s)⟩

end SimplexAndInfSup

/-! ### 2. Taboo Matrix Escape Bounds and Lemma 1 -/

section Lemma1

variable {X S A : Type*}

private lemma inf'_le_of_mem {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : s.inf' hs f ≤ f i :=
  Finset.inf'_le f hi

private lemma finset_sum_pos_iff_of_nonneg [Fintype X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 < ∑ x : X, f x ↔ ∃ x : X, 0 < f x :=
  ⟨fun h ↦ by by_contra! hall; exact h.not_ge (Finset.sum_nonpos fun x _ ↦ hall x),
    fun ⟨x, hx⟩ ↦ lt_of_lt_of_le hx (Finset.single_le_sum (fun y _ ↦ hf y) (Finset.mem_univ x))⟩

private lemma isStochasticMatrix_pow [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (n : ℕ) : IsStochasticMatrix (M ^ n) :=
  (isStochasticMatrix_iff_mem_rowStochastic _).mpr
    (Submonoid.pow_mem _ ((isStochasticMatrix_iff_mem_rowStochastic M).mp hM) n)

private lemma matrix_pow_pos_iff_reachesExact [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : ∀ x y, 0 ≤ M x y) :
    ∀ (m : ℕ) (x y : S), 0 < (M ^ m) x y ↔ Relation.ReachesExact (fun u v ↦ 0 < M u v) m x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply, Relation.reachesExact_zero]
    exact ⟨fun h ↦ by by_contra hne; simp [hne] at h, fun h ↦ by subst h; norm_num⟩
  | m + 1, x, y => by
    have hnn : ∀ k u v, 0 ≤ (M ^ k) u v := fun k ↦ Nat.rec
      (fun u v ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num)
      (fun k ih u v ↦ by
        simp only [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (hM w v)) k
    simp only [pow_succ', Matrix.mul_apply, Relation.reachesExact_succ,
      finset_sum_pos_iff_of_nonneg fun z ↦ mul_nonneg (hM x z) (hnn m z y)]
    refine exists_congr fun z ↦ ?_
    rw [← matrix_pow_pos_iff_reachesExact hM m z y]
    exact ⟨fun h ↦ ⟨pos_of_mul_pos_left h (hnn m z y), pos_of_mul_pos_right h (hM x z)⟩,
      fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩

private def tabooMatrix (S₀ : Set S) (M : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x z ↦ S₀ᶜ.indicator (fun u ↦ M u z) x

private def escapeProb [Fintype S] [DecidableEq S] (S₀ : Set S) (M : Matrix S S ℝ) (w : S) : ℝ :=
  1 - ∑ z : S, ((tabooMatrix S₀ M) ^ Fintype.card S) w z

private lemma tabooMatrix_pow_nonneg [Fintype S] [DecidableEq S] (S₀ : Set S)
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    ∀ (n : ℕ) (x z : S), 0 ≤ ((tabooMatrix S₀ M) ^ n) x z
  | 0, x, z => by simp [Matrix.one_apply]; split_ifs <;> norm_num
  | n + 1, x, z => by
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (tabooMatrix_pow_nonneg S₀ hM n x u)
      (Set.indicator_nonneg (fun _ _ ↦ hM.1 _ z) u)

private lemma tabooMatrix_row_antitone [Fintype S] [DecidableEq S] (S₀ : Set S)
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (x : S) :
    Antitone (fun n : ℕ ↦ ∑ z : S, ((tabooMatrix S₀ M) ^ n) x z) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  simp only [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
  have ht_sum : ∀ u : S, ∑ z : S, tabooMatrix S₀ M u z ≤ 1 := fun u ↦ by
    by_cases hu : u ∈ S₀
    · simp [tabooMatrix, Set.indicator_of_notMem (show u ∉ S₀ᶜ by simpa using hu)]
    · simp [tabooMatrix, Set.indicator_of_mem (show u ∈ S₀ᶜ from hu), hM.2 u]
  exact (Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm).trans_le
    ((Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (ht_sum u)
      (tabooMatrix_pow_nonneg S₀ hM n x u)).trans_eq (by simp))

private lemma taboo_upper_bound [Fintype S] [Nonempty S] [DecidableEq S] (S₀ : Set S)
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (z : S → ℝ) (hz_zero : ∀ c ∈ S₀, z c ≤ 0)
    (hz_step : ∀ x, x ∉ S₀ → z x ≤ 1 + γ * ∑ u : S, M x u * z u)
    {δ' : ℝ} (hδ' : 0 < δ') (hesc : ∀ x : S, δ' ≤ escapeProb S₀ M x) (x : S) :
    z x ≤ (Fintype.card S : ℝ) / δ' := by
  let w : S → ℝ := fun u ↦ max 0 (z u)
  have hw_one : ∀ u : S, w u ≤ 1 + ∑ v : S, tabooMatrix S₀ M u v * w v := fun u ↦ by
    by_cases hu : u ∈ S₀
    · simp [w, max_eq_left (hz_zero u hu), tabooMatrix,
        Set.indicator_of_notMem (show u ∉ S₀ᶜ by simpa using hu)]
    · simp only [tabooMatrix, Matrix.of_apply, Set.indicator_of_mem (show u ∈ S₀ᶜ from hu)]
      refine max_le (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hM.1 u v) (le_max_left 0 _))) ((hz_step u hu).trans (add_le_add_right ?_ 1))
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (le_max_right 0 _) (hM.1 u v)) hγ₀).trans
        (mul_le_of_le_one_left (Finset.sum_nonneg fun v _ ↦
          mul_nonneg (hM.1 u v) (le_max_left 0 _)) hγ₁)
  have hiter : ∀ (k : ℕ) (u : S),
      w u ≤ (k : ℝ) + ∑ v : S, ((tabooMatrix S₀ M) ^ k) u v * w v := fun k ↦ by
    induction k with
    | zero => intro u; simp [Matrix.one_apply]
    | succ k ih =>
      intro u
      have ht_nn : ∀ v, 0 ≤ tabooMatrix S₀ M u v := fun v ↦ by
        simpa [pow_one] using tabooMatrix_pow_nonneg S₀ hM 1 u v
      have ht_sum : ∑ v : S, tabooMatrix S₀ M u v ≤ 1 := by
        simpa [pow_one, Matrix.one_apply] using tabooMatrix_row_antitone S₀ hM u (Nat.zero_le 1)
      have hmul_eq : ∑ v : S, tabooMatrix S₀ M u v * ∑ y : S, ((tabooMatrix S₀ M) ^ k) v y * w y =
          ∑ y : S, ((tabooMatrix S₀ M) ^ (k + 1)) u y * w y := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ by
          simp only [← Finset.sum_mul, pow_succ', Matrix.mul_apply]
      calc w u ≤ 1 + ∑ v : S, tabooMatrix S₀ M u v *
              ((k : ℝ) + ∑ y : S, ((tabooMatrix S₀ M) ^ k) v y * w y) :=
            (hw_one u).trans (add_le_add_right (Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left (ih v) (ht_nn v)) 1)
        _ = 1 + (∑ v : S, tabooMatrix S₀ M u v) * (k : ℝ) +
              ∑ y : S, ((tabooMatrix S₀ M) ^ (k + 1)) u y * w y := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmul_eq]; ring
        _ ≤ ((k + 1 : ℕ) : ℝ) + ∑ y : S, ((tabooMatrix S₀ M) ^ (k + 1)) u y * w y := by
            push_cast; linarith [mul_le_of_le_one_left (Nat.cast_nonneg k) ht_sum]
  set N := Fintype.card S; set W := Finset.univ.sup' Finset.univ_nonempty w
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have hW_nn : 0 ≤ W := (le_max_left 0 (z x₀)).trans (Finset.le_sup' w (Finset.mem_univ x₀))
  have hW_le : W ≤ (N : ℝ) + (1 - δ') * W := Finset.sup'_le Finset.univ_nonempty w fun u _ ↦ by
    have hescu : δ' ≤ 1 - ∑ v : S, ((tabooMatrix S₀ M) ^ N) u v := hesc u
    have hrem : ∑ v : S, ((tabooMatrix S₀ M) ^ N) u v * w v ≤ (1 - δ') * W :=
      (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ v))
        (tabooMatrix_pow_nonneg S₀ hM N u v)).trans
        ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) hW_nn))
    linarith [hiter N u]
  exact (le_max_right 0 _).trans
    ((Finset.le_sup' w (Finset.mem_univ x)).trans ((le_div_iff₀ hδ').mpr (by linarith)))

private lemma escapeProb_pos [Fintype S] [DecidableEq S] (S₀ : Set S)
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {w : S}
    (hex : ∃ c ∈ S₀, ∃ m : ℕ, 0 < (M ^ m) w c) : 0 < escapeProb S₀ M w := by
  classical
  obtain ⟨c₁, hc₁, m₁, hm₁⟩ := hex
  obtain ⟨k₁, hk₁_le, hrek₁⟩ := Relation.exists_reachesExact_lt_card_of_reflTransGen
    ((matrix_pow_pos_iff_reachesExact hM.1 m₁ w c₁).mp hm₁).reflTransGen
  have hpos₁ : 0 < (M ^ k₁) w c₁ := (matrix_pow_pos_iff_reachesExact hM.1 k₁ w c₁).mpr hrek₁
  have hex' : ∃ m : ℕ, ∃ c ∈ S₀, 0 < (M ^ m) w c := ⟨k₁, c₁, hc₁, hpos₁⟩
  let m₀ := Nat.find hex'; obtain ⟨c₀, hc₀, hm₀_pos⟩ := Nat.find_spec hex'
  have hm₀_lt : m₀ < Fintype.card S :=
    Nat.lt_of_succ_le ((Nat.succ_le_succ (Nat.find_min' hex' ⟨c₁, hc₁, hpos₁⟩)).trans hk₁_le)
  have hbefore : ∀ j ≤ m₀, ∀ z : S, ((tabooMatrix S₀ M) ^ j) w z = (M ^ j) w z := fun j ↦ by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj z; have hj_lt : j < m₀ := Nat.lt_of_succ_le hj
      simp only [pow_succ, Matrix.mul_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih hj_lt.le u]
      by_cases hu : u ∈ S₀
      · simp [le_antisymm (not_lt.mp fun hp ↦ Nat.find_min hex' hj_lt ⟨u, hu, hp⟩)
          ((isStochasticMatrix_pow hM j).1 w u)]
      · simp [tabooMatrix, Set.indicator_of_mem (show u ∈ S₀ᶜ from hu)]
  have hstep_lt : ∑ z : S, ((tabooMatrix S₀ M) ^ (m₀ + 1)) w z ≤ 1 - (M ^ m₀) w c₀ := by
    simp only [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
    have hrow : ∀ u : S, ∑ z : S, tabooMatrix S₀ M u z ≤ if u = c₀ then 0 else 1 := fun u ↦ by
      simp only [tabooMatrix, Matrix.of_apply]
      by_cases hu : u ∈ S₀
      · simp only [Set.indicator_of_notMem (show u ∉ S₀ᶜ by simpa using hu), Finset.sum_const_zero]
        split_ifs <;> norm_num
      · simp [Set.indicator_of_mem (show u ∈ S₀ᶜ from hu), hM.2 u,
          show u ≠ c₀ from fun h ↦ hu (h ▸ hc₀)]
    have hpt : ∀ u : S, (M ^ m₀) w u * (if u = c₀ then (0 : ℝ) else 1) =
        (M ^ m₀) w u - if u = c₀ then (M ^ m₀) w c₀ else 0 := fun u ↦ by
      split_ifs with h <;> simp [h]
    calc ∑ u : S, ∑ z : S, ((tabooMatrix S₀ M) ^ m₀) w u * tabooMatrix S₀ M u z
        = ∑ u : S, (M ^ m₀) w u * ∑ z : S, tabooMatrix S₀ M u z :=
          Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, hbefore m₀ le_rfl u]
      _ ≤ ∑ u : S, (M ^ m₀) w u * (if u = c₀ then 0 else 1) := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hrow u) ((isStochasticMatrix_pow hM m₀).1 w u)
      _ = 1 - (M ^ m₀) w c₀ := by
          simp [hpt, Finset.sum_sub_distrib, (isStochasticMatrix_pow hM m₀).2 w]
  linarith [escapeProb.eq_def S₀ M w, tabooMatrix_row_antitone S₀ hM w (Nat.succ_le_of_lt hm₀_lt)]

private lemma weaklyCommunicating_pointwise_escape [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] {Q : S → A → S → ℝ} (hQ : IsTransitionKernel Q)
    (hWC : IsWeaklyCommunicating Q hQ) :
    ∃ (C : Set S) (π_reach : S → A → ℝ), C.Nonempty ∧ IsStationaryPolicy π_reach ∧
      (∀ w : S, ∀ y ∈ C, 0 < escapeProb ({y} : Set S) (inducedMatrix Q π_reach) w) ∧
      (∀ π : S → A → ℝ, IsStationaryPolicy π → ∀ w : S,
        0 < escapeProb C (inducedMatrix Q π) w) := by
  classical
  obtain ⟨C, T, -, huniv, hcomm, htrans⟩ := hWC
  let ms : MeasurableSpace S := ⊤
  have hms : MeasurableSingletonClass S := @MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial
  have hex_rec : ∀ (π : S → A → ℝ) (hπ : IsStationaryPolicy π) (w : S),
      ∃ r ∈ C, ∃ m : ℕ, 0 < ((inducedMatrix Q π) ^ m) w r := fun π hπ w ↦ by
    let κ : ProbabilityTheory.Kernel S S := inducedKernel hQ hπ
    have hmk : ProbabilityTheory.IsMarkovKernel κ := isMarkovKernel_inducedKernel hQ hπ
    obtain ⟨r, hwr, hret⟩ := κ.exists_reaches_forall_reaches_reaches_of_finite (Set.toFinite _)
    have hrC : r ∈ C := (huniv ▸ Set.mem_univ r).resolve_right fun hrT ↦
      (ProbabilityTheory.Kernel.isTransient_iff.mp (htrans r hrT π hπ))
        ((inducedKernel_isRecurrent_iff hQ hπ r).mpr hret)
    obtain ⟨m, hm⟩ := (inducedKernel_reaches_iff hQ hπ w r).mp hwr; exact ⟨r, hrC, m, hm⟩
  obtain ⟨w₀⟩ := ‹Nonempty S›
  obtain ⟨r₀, hr₀C, -⟩ := hex_rec (unifPolicy S) isStationaryPolicy_unifPolicy w₀
  have : Nonempty (C × C) := ⟨(⟨r₀, hr₀C⟩, ⟨r₀, hr₀C⟩)⟩
  choose π_pair hπ_pair hcomm_pair using fun p : C × C ↦ hcomm p.1.1 p.1.2 p.2.1 p.2.2
  let K : ℝ := (Fintype.card (C × C) : ℝ)⁻¹
  have hK_pos : 0 < K := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let π_C : S → A → ℝ := fun s a ↦ K * ∑ p : C × C, π_pair p s a
  have hπ_C : IsStationaryPolicy π_C := fun s ↦ ⟨fun a ↦
    mul_nonneg hK_pos.le (Finset.sum_nonneg fun p _ ↦ (hπ_pair p s).nonneg a), by
    have hp1 : ∀ p : C × C, ∑ a : A, π_pair p s a = 1 := fun p ↦ (hπ_pair p s).sum_eq_one
    simp only [π_C, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, K]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩
  let π_reach : S → A → ℝ := fun s a ↦ (1 / 2 : ℝ) * unifPolicy S s a + (1 / 2 : ℝ) * π_C s a
  have hπ_reach : IsStationaryPolicy π_reach := fun s ↦
    convex_setOf_isProbDist (isStationaryPolicy_unifPolicy s) (hπ_C s) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨C, π_reach, ⟨r₀, hr₀C⟩, hπ_reach, fun w y hy ↦ ?_, fun π hπ w ↦ ?_⟩
  · refine escapeProb_pos {y} (isStochasticMatrix_inducedMatrix hQ hπ_reach) ?_
    obtain ⟨r, hrC, m₁, hm₁⟩ := hex_rec π_reach hπ_reach w
    let p : C × C := (⟨r, hrC⟩, ⟨y, hy⟩)
    obtain ⟨⟨m₂, hm₂⟩, -⟩ := (inducedKernel_communicates_iff hQ (hπ_pair p) r y).mp (hcomm_pair p)
    have hstep_imp : ∀ ⦃u v : S⦄, 0 < inducedMatrix Q (π_pair p) u v →
        0 < inducedMatrix Q π_reach u v := fun u v huv ↦ by
      refine lt_of_lt_of_le (mul_pos (half_pos hK_pos) huv) ?_
      simp only [inducedMatrix_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
      have hpol : K / 2 * π_pair p u a ≤ π_reach u a := by
        have hsingle := Finset.single_le_sum (fun q _ ↦ (hπ_pair q u).nonneg a) (Finset.mem_univ p)
        have hnn_u := (isStationaryPolicy_unifPolicy u).nonneg a
        dsimp only [π_reach, π_C]; nlinarith
      exact (by ring : K / 2 * (π_pair p u a * Q u a v) = (K / 2 * π_pair p u a) * Q u a v).trans_le
        (mul_le_mul_of_nonneg_right hpol ((hQ u a).nonneg v))
    have hst_p := isStochasticMatrix_inducedMatrix hQ (hπ_pair p)
    have hst_r := isStochasticMatrix_inducedMatrix hQ hπ_reach
    have hm₂' := (matrix_pow_pos_iff_reachesExact hst_r.1 m₂ r y).mpr
      (((matrix_pow_pos_iff_reachesExact hst_p.1 m₂ r y).mp hm₂).map
        (R' := fun u v ↦ 0 < inducedMatrix Q π_reach u v) id hstep_imp)
    refine ⟨y, Set.mem_singleton y, m₁ + m₂, ?_⟩; rw [pow_add, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hm₁ hm₂') (Finset.single_le_sum (fun u _ ↦ mul_nonneg
      ((isStochasticMatrix_pow hst_r m₁).1 w u) ((isStochasticMatrix_pow hst_r m₂).1 u y))
      (Finset.mem_univ r))
  · obtain ⟨r, hrC, m, hm⟩ := hex_rec π hπ w
    exact escapeProb_pos C (isStochasticMatrix_inducedMatrix hQ hπ) ⟨r, hrC, m, hm⟩

private lemma continuous_escapeProb [Fintype S] [DecidableEq S] [Fintype A]
    (S₀ : Set S) (w : S) :
    Continuous (fun p : (S → A → S → ℝ) × (S → A → ℝ) ↦
      escapeProb S₀ (inducedMatrix p.1 p.2) w) := by
  have h1 : ∀ x z : S, Continuous (fun p : (S → A → S → ℝ) × (S → A → ℝ) ↦
      tabooMatrix S₀ (inducedMatrix p.1 p.2) x z) := fun x z ↦ by
    by_cases hx : x ∈ S₀
    · simp only [tabooMatrix, Matrix.of_apply,
        Set.indicator_of_notMem (show x ∉ S₀ᶜ by simpa using hx)]; exact continuous_const
    · simp only [tabooMatrix, Matrix.of_apply, Set.indicator_of_mem (show x ∈ S₀ᶜ from hx),
        inducedMatrix_apply]
      exact continuous_finsetSum Finset.univ fun a _ ↦
        (show Continuous fun p : (S → A → S → ℝ) × (S → A → ℝ) ↦ p.2 x a from
          (continuous_apply a).comp ((continuous_apply x).comp continuous_snd)).mul
        (show Continuous fun p : (S → A → S → ℝ) × (S → A → ℝ) ↦ p.1 x a z from
          (continuous_apply z).comp
            ((continuous_apply a).comp ((continuous_apply x).comp continuous_fst)))
  have hpow : ∀ (n : ℕ) (x z : S), Continuous (fun p : (S → A → S → ℝ) × (S → A → ℝ) ↦
      ((tabooMatrix S₀ (inducedMatrix p.1 p.2)) ^ n) x z) := fun n ↦ Nat.rec
    (fun _ _ ↦ continuous_const) (fun n ih x z ↦ by
      simp only [pow_succ, Matrix.mul_apply]
      exact continuous_finsetSum Finset.univ fun u _ ↦ (ih x u).mul (h1 u z)) n
  exact continuous_const.sub (continuous_finsetSum Finset.univ fun z _ ↦ hpow (Fintype.card S) w z)

private lemma continuous_escapeProb_fst [Fintype S] [DecidableEq S] [Fintype A]
    (S₀ : Set S) (π : S → A → ℝ) (w : S) :
    Continuous (fun Q' : S → A → S → ℝ ↦ escapeProb S₀ (inducedMatrix Q' π) w) := by
  have hg : Continuous (fun Q' : S → A → S → ℝ ↦ (Q', π)) :=
    continuous_id.prodMk continuous_const
  exact Continuous.comp (g := fun p ↦ escapeProb S₀ (inducedMatrix p.1 p.2) w)
    (f := fun Q' ↦ (Q', π)) (continuous_escapeProb S₀ w) hg

private lemma exists_min_infSupDisc [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hComp : ∀ s, IsCompact (P_set s)) {r : S → A → S → ℝ} {γ : ℝ} {v' : S → ℝ}
    (hv'_fix : infSupDiscOp P_set r γ v' = v') :
    ∃ Q_γ : S → A → S → ℝ, inUncertaintySet P_set Q_γ ∧ ∀ s : S,
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (Q_γ s a) (stagePayoff r γ v' s a)) = v' s := by
  have hex : ∀ s : S, ∃ q_s ∈ P_set s, Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ expect (q_s a) (stagePayoff r γ v' s a)) = v' s := fun s ↦ by
    have hg_cont : Continuous (fun q_s : A → S → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ expect (q_s a) (stagePayoff r γ v' s a))) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun a _ ↦
        continuous_finsetSum Finset.univ fun x _ ↦
          ((continuous_apply x).comp
            (continuous_apply a : Continuous fun q_s : A → S → ℝ ↦ q_s a)).mul continuous_const
    obtain ⟨q_s, hq_s, hmin⟩ := (hComp s).exists_isMinOn (hState.nonempty s) hg_cont.continuousOn
    have hpay : ∀ (q' : A → S → ℝ) (a : A), expect (q' a) (stagePayoff r γ v' s a) =
        expect (q' a) (fun x ↦ r s a x - 0 + (γ • v') x) := fun _ _ ↦ by
      congr 1; ext; simp [stagePayoff_apply]
    refine ⟨q_s, hq_s, ?_⟩
    rw [← congr_fun hv'_fix s, infSupDiscOp_eq_infSupAvgOp, infSupAvgOp_eq_sInf_sup']
    simp_rw [← hpay]
    exact le_antisymm (le_csInf ((hState.nonempty s).image _) fun _ ⟨q', hq', h⟩ ↦ h ▸ hmin hq')
      (csInf_le (bddBelow_infSup_sup' hState _ s) ⟨q_s, hq_s, rfl⟩)
  choose Q_γ hQ_mem hQ_eq using hex; exact ⟨Q_γ, hQ_mem, hQ_eq⟩

private lemma uniform_span_bound_infSupDisc [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hAdv : IsAdversaryWeaklyCommunicating P_set) (hComp : ∀ s, IsCompact (P_set s))
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) :
    ∃ B_span : ℝ, ∀ {γ : ℝ} {v' : S → ℝ}, 0 < γ → γ < 1 → infSupDiscOp P_set r γ v' = v' →
      (∀ s, 0 ≤ v' s ∧ v' s ≤ (1 - γ)⁻¹) → spanNorm v' ≤ B_span := by
  classical
  let P_prod : Set (S → A → S → ℝ) := Set.univ.pi P_set
  have hP_prod_comp : IsCompact P_prod := isCompact_univ_pi hComp
  obtain ⟨Q₀_wit, hQ₀_wit, -⟩ := hState.exists_inUncertaintySet
  have hP_prod_ne : P_prod.Nonempty := ⟨Q₀_wit, fun s _ ↦ hQ₀_wit s⟩
  let polSet : Set (S → A → ℝ) := Set.univ.pi fun _ : S ↦ {φ : A → ℝ | IsProbDist φ}
  have hpol_comp : IsCompact polSet := isCompact_univ_pi fun _ ↦ isCompact_setOf_isProbDist
  have hpol_ne : polSet.Nonempty := ⟨unifPolicy S, fun s _ ↦ isStationaryPolicy_unifPolicy s⟩
  have hloc : ∀ Q ∈ P_prod, ∃ (r_Q δ_Q : ℝ) (C_Q : Set S) (π_Q : S → A → ℝ),
      0 < r_Q ∧ 0 < δ_Q ∧ C_Q.Nonempty ∧ IsStationaryPolicy π_Q ∧
      (∀ Q' ∈ P_prod, dist Q' Q < r_Q →
        (∀ w : S, ∀ y ∈ C_Q, δ_Q ≤ escapeProb ({y} : Set S) (inducedMatrix Q' π_Q) w) ∧
        (∀ π : S → A → ℝ, IsStationaryPolicy π → ∀ w : S,
          δ_Q ≤ escapeProb C_Q (inducedMatrix Q' π) w)) := by
    intro Q hQ_mem
    obtain ⟨hQ_ker, hQ_wc⟩ := hAdv Q fun s ↦ hQ_mem s (Set.mem_univ s)
    obtain ⟨C, π_reach, hC_ne, hπ_reach, hesc1, hesc2⟩ :=
      weaklyCommunicating_pointwise_escape hQ_ker hQ_wc
    let I₁ : Finset (S × S) := Finset.univ ×ˢ Finset.univ.filter (· ∈ C)
    have hI₁_ne : I₁.Nonempty := Finset.Nonempty.product Finset.univ_nonempty
      ⟨hC_ne.some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_ne.some_mem⟩⟩
    let F₁ : (S → A → S → ℝ) → ℝ := fun Q' ↦
      I₁.inf' hI₁_ne fun wy ↦ escapeProb ({wy.2} : Set S) (inducedMatrix Q' π_reach) wy.1
    have hF₁_cont : Continuous F₁ :=
      Continuous.finset_inf'_apply hI₁_ne fun wy _ ↦ continuous_escapeProb_fst {wy.2} π_reach wy.1
    have hF₁_pos : 0 < F₁ Q := (Finset.lt_inf'_iff hI₁_ne).mpr fun wy hwy ↦
      hesc1 wy.1 wy.2 (Finset.mem_filter.mp (Finset.mem_product.mp hwy).2).2
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.continuousAt_iff.mp hF₁_cont.continuousAt (F₁ Q / 2) (half_pos hF₁_pos)
    let f₂ : (S → A → S → ℝ) × (S → A → ℝ) → ℝ := fun p ↦
      Finset.univ.inf' Finset.univ_nonempty fun w ↦ escapeProb C (inducedMatrix p.1 p.2) w
    have hf₂_cont : Continuous f₂ :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun w _ ↦ continuous_escapeProb C w
    have hgQ : Continuous (fun π : S → A → ℝ ↦ (Q, π)) :=
      continuous_const.prodMk continuous_id
    have hf₂Q_cont : Continuous (fun π : S → A → ℝ ↦ f₂ (Q, π)) :=
      Continuous.comp (g := f₂) (f := fun π ↦ (Q, π)) hf₂_cont hgQ
    obtain ⟨π₀, hπ₀_mem, hπ₀_min⟩ :=
      hpol_comp.exists_isMinOn hpol_ne hf₂Q_cont.continuousOn
    have hδ₂_pos : 0 < f₂ (Q, π₀) := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦
      hesc2 π₀ (fun s ↦ hπ₀_mem s (Set.mem_univ s)) w
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.uniformContinuousOn_iff.mp
      ((hP_prod_comp.prod hpol_comp).uniformContinuousOn_of_continuous hf₂_cont.continuousOn)
      (f₂ (Q, π₀) / 2) (half_pos hδ₂_pos)
    refine ⟨min r₁ r₂, min (F₁ Q / 2) (f₂ (Q, π₀) / 2), C, π_reach,
      lt_min hr₁_pos hr₂_pos, lt_min (half_pos hF₁_pos) (half_pos hδ₂_pos),
      hC_ne, hπ_reach, fun Q' hQ' hdist ↦ ⟨fun w y hy ↦ ?_, fun π hπ w ↦ ?_⟩⟩
    · have h1 := hr₁ (hdist.trans_le (min_le_left _ _))
      rw [Real.dist_eq, abs_sub_lt_iff] at h1
      have hmem : (w, y) ∈ I₁ :=
        Finset.mem_product.mpr ⟨Finset.mem_univ w, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      have hle_inf : F₁ Q' ≤ escapeProb ({y} : Set S) (inducedMatrix Q' π_reach) w :=
        Finset.inf'_le (fun wy : S × S ↦
          escapeProb ({wy.2} : Set S) (inducedMatrix Q' π_reach) wy.1) hmem
      exact (min_le_left _ _).trans ((by linarith [h1.2] : F₁ Q / 2 ≤ F₁ Q').trans hle_inf)
    · have hπ_mem : π ∈ polSet := fun s _ ↦ hπ s
      have hd₂ : dist (Q', π) (Q, π) < r₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist.trans_le (min_le_right _ _)
      have h2 := hr₂ (Q', π) ⟨hQ', hπ_mem⟩ (Q, π) ⟨hQ_mem, hπ_mem⟩ hd₂
      rw [Real.dist_eq, abs_sub_lt_iff] at h2
      have hmin_le : f₂ (Q, π₀) ≤ f₂ (Q, π) := hπ₀_min hπ_mem
      have hle_inf : f₂ (Q', π) ≤ escapeProb C (inducedMatrix Q' π) w :=
        Finset.inf'_le (fun w' : S ↦ escapeProb C (inducedMatrix Q' π) w') (Finset.mem_univ w)
      exact (min_le_right _ _).trans ((by linarith [h2.2] : f₂ (Q, π₀) / 2 ≤ f₂ (Q', π)).trans
        hle_inf)
  choose r_Q δ_Q C_Q π_Q hr_Q hδ_Q hC_Q hπ_Q hball_Q using fun q : P_prod ↦ hloc q.1 q.2
  obtain ⟨B', hcover⟩ := hP_prod_comp.elim_finite_subcover
    (fun q : P_prod ↦ Metric.ball q.1 (r_Q q)) (fun _ ↦ Metric.isOpen_ball)
    (fun Q hQ ↦ Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, Metric.mem_ball_self (hr_Q ⟨Q, hQ⟩)⟩)
  obtain ⟨Q_ne, hQ_ne⟩ := hP_prod_ne
  obtain ⟨q_ne, hq_ne_B, -⟩ := Set.mem_iUnion₂.mp (hcover hQ_ne)
  have hB'_ne : B'.Nonempty := ⟨q_ne, hq_ne_B⟩
  let δ' : ℝ := B'.inf' hB'_ne δ_Q
  have hδ'_pos : 0 < δ' := (Finset.lt_inf'_iff hB'_ne).mpr fun q _ ↦ hδ_Q q
  refine ⟨2 * (Fintype.card S : ℝ) / δ', fun {γ v'} hγ₀ hγ₁ hv'_fix hv'_bds ↦ ?_⟩
  obtain ⟨Q_γ, hQ_γ_mem, hQ_γ_eq⟩ := exists_min_infSupDisc hState hComp hv'_fix
  have hQ_γ_ker : IsTransitionKernel Q_γ := fun s a ↦ hState.isProbDist (hQ_γ_mem s) a
  obtain ⟨q_k, hq_k_mem, hQ_in_ball⟩ := Set.mem_iUnion₂.mp (hcover fun s _ ↦ hQ_γ_mem s)
  obtain ⟨hesc_y, hesc_C⟩ :=
    hball_Q q_k Q_γ (fun s _ ↦ hQ_γ_mem s) (Metric.mem_ball.mp hQ_in_ball)
  have hδ'_le : δ' ≤ δ_Q q_k := inf'_le_of_mem hB'_ne δ_Q hq_k_mem
  have hC_k_fin : (Finset.univ.filter (· ∈ C_Q q_k)).Nonempty :=
    ⟨(hC_Q q_k).some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hC_Q q_k).some_mem⟩⟩
  obtain ⟨y_max, hy_max_mem, hy_max_eq⟩ := Finset.exists_mem_eq_sup' hC_k_fin v'
  have hy_max_C : y_max ∈ C_Q q_k := (Finset.mem_filter.mp hy_max_mem).2
  have hξ₁ : ∀ s_min : S, v' y_max - v' s_min ≤ (Fintype.card S : ℝ) / δ' := fun s_min ↦ by
    have hst := isStochasticMatrix_inducedMatrix hQ_γ_ker (hπ_Q q_k)
    refine taboo_upper_bound {y_max} hst hγ₀.le hγ₁.le (fun x ↦ v' y_max - v' x)
      (fun c hc ↦ by rw [Set.mem_singleton_iff.mp hc, sub_self]) (fun x _ ↦ ?_) hδ'_pos
      (fun w ↦ hδ'_le.trans (hesc_y w y_max hy_max_C)) s_min
    have hsuper : ∑ a : A, π_Q q_k x a * expect (Q_γ x a) (stagePayoff r γ v' x a) ≤ v' x :=
      hQ_γ_eq x ▸ expect_le_sup_of_isProbDist (hπ_Q q_k x) _
    have hmat_v : γ * ∑ z : S, inducedMatrix Q_γ (π_Q q_k) x z * v' z ≤ v' x := by
      refine le_trans ?_ hsuper
      simp only [inducedMatrix_apply, expect_def, stagePayoff_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun z _ ↦ by
        linarith [mul_nonneg (mul_nonneg ((hπ_Q q_k x).nonneg a) ((hQ_γ_ker x a).nonneg z))
          (hr.nonneg x a z)]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have h1γ_vy : (1 - γ) * v' y_max ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hv'_bds y_max).2 h1γ.le).trans_eq (mul_inv_cancel₀ h1γ.ne')
    have heq : ∑ z : S, inducedMatrix Q_γ (π_Q q_k) x z * (v' y_max - v' z) =
        v' y_max - ∑ z : S, inducedMatrix Q_γ (π_Q q_k) x z * v' z := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hst.2 x, one_mul]
    rw [heq]; linarith
  have hξ₂ : ∀ s_max : S, v' s_max - v' y_max ≤ (Fintype.card S : ℝ) / δ' := fun s_max ↦ by
    choose d_γ _ hd_γ using fun s : S ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ expect (Q_γ s a) (stagePayoff r γ v' s a))
    let π_d := detPolicy d_γ; have hπ_d : IsStationaryPolicy π_d := isStationaryPolicy_detPolicy d_γ
    have hst := isStochasticMatrix_inducedMatrix hQ_γ_ker hπ_d
    refine taboo_upper_bound (C_Q q_k) hst hγ₀.le hγ₁.le (fun x ↦ v' x - v' y_max)
      (fun c hc ↦ by
        linarith [hy_max_eq ▸ Finset.le_sup' v' (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)])
      (fun x _ ↦ ?_) hδ'_pos (fun w ↦ hδ'_le.trans (hesc_C π_d hπ_d w)) s_max
    have hvx_eq : v' x = ∑ z : S, Q_γ x (d_γ x) z * (r x (d_γ x) z + γ * v' z) :=
      (hQ_γ_eq x).symm.trans (hd_γ x)
    have hmat : ∀ z : S, Q_γ x (d_γ x) z * v' z = inducedMatrix Q_γ π_d x z * v' z := fun z ↦ by
      simp [π_d, inducedMatrix_apply, detPolicy_apply]
    have hr1 : ∑ z : S, Q_γ x (d_γ x) z * r x (d_γ x) z ≤ 1 :=
      (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hr.le_one x (d_γ x) z)
        ((hQ_γ_ker x (d_γ x)).nonneg z)).trans_eq (by simp [(hQ_γ_ker x (d_γ x)).sum_eq_one])
    have hv_eq : ∑ z : S, Q_γ x (d_γ x) z * (γ * v' z) =
        γ * ∑ z : S, inducedMatrix Q_γ π_d x z * v' z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by rw [← hmat z]; ring
    simp only [mul_add, Finset.sum_add_distrib] at hvx_eq
    have heq : ∑ z : S, inducedMatrix Q_γ π_d x z * (v' z - v' y_max) =
        ∑ z : S, inducedMatrix Q_γ π_d x z * v' z - v' y_max := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hst.2 x, one_mul]
    rw [heq]; linarith [mul_nonneg (sub_nonneg.mpr hγ₁.le) (hv'_bds y_max).1]
  rw [spanNorm_le_iff]; intro s_max s_min
  linarith [hξ₁ s_min, hξ₂ s_max, show (Fintype.card S : ℝ) / δ' + (Fintype.card S : ℝ) / δ' =
    2 * (Fintype.card S : ℝ) / δ' by ring]

/-- If `P_set` is a statewise uncertainty family whose members are compact and under which the
adversary is weakly communicating, and `r` takes values in `[0, 1]`, then the inf-sup
average-reward equation `infSupAvgOp P_set r α' u' = u'` admits a solution `(u', α')` with
`α' ∈ [0, 1]`. -/
theorem lem_inf_sup_constant_gain_existence [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hAdv : IsAdversaryWeaklyCommunicating P_set) (hComp : ∀ s, IsCompact (P_set s))
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) :
    ∃ (u' : S → ℝ) (α' : ℝ), α' ∈ Set.Icc 0 1 ∧ infSupAvgOp P_set r α' u' = u' := by
  obtain ⟨B_span, hspan_unif⟩ := uniform_span_bound_infSupDisc hState hAdv hComp hr
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let γ_seq : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hγ_pos : ∀ m, 0 < γ_seq m := fun m ↦ by
    linarith [inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 < (m : ℝ) + 2)]
  have hγ_lt : ∀ m, γ_seq m < 1 := fun m ↦ by
    linarith [inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < (m : ℝ) + 2)]
  have hγ_tendsto : Tendsto γ_seq atTop (𝓝 1) := by
    simpa [γ_seq] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  choose v_seq hv_fix hv_bds using fun m : ℕ ↦
    exists_infSupDisc_fixedPoint hState hr (hγ_pos m).le (hγ_lt m)
  let h_seq : ℕ → S → ℝ := fun m ↦ v_seq m - Function.const S (v_seq m s₀)
  let α_seq : ℕ → ℝ := fun m ↦ (1 - γ_seq m) * v_seq m s₀
  let K_box : Set ((S → ℝ) × ℝ) :=
    (Set.univ.pi fun _ : S ↦ Set.Icc (-B_span) B_span) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K_box := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hmem_K : ∀ m : ℕ, (h_seq m, α_seq m) ∈ K_box := fun m ↦ by
    have hsp := hspan_unif (hγ_pos m) (hγ_lt m) (hv_fix m) (hv_bds m)
    have h1γ : 0 < 1 - γ_seq m := sub_pos.mpr (hγ_lt m)
    exact ⟨fun s _ ↦ ⟨by simp [h_seq]; linarith [sub_le_spanNorm (v_seq m) s₀ s],
      by simp [h_seq]; linarith [sub_le_spanNorm (v_seq m) s s₀]⟩,
      ⟨mul_nonneg h1γ.le (hv_bds m s₀).1,
        (mul_le_mul_of_nonneg_left (hv_bds m s₀).2 h1γ.le).trans_eq (mul_inv_cancel₀ h1γ.ne')⟩⟩
  obtain ⟨⟨u', α'⟩, hlim_mem, φ, hφ_mono, hφ_conv⟩ :=
    hK_comp.tendsto_subseq (x := fun m ↦ (h_seq m, α_seq m)) hmem_K
  refine ⟨u', α', hlim_mem.2, ?_⟩
  have hnorm_eq : ∀ m : ℕ, h_seq m = infSupAvgOp P_set r (α_seq m) (γ_seq m • h_seq m) := fun m ↦ by
    have harg : γ_seq m • v_seq m =
        γ_seq m • h_seq m + Function.const S (γ_seq m * v_seq m s₀) := by ext; simp [h_seq, mul_sub]
    have hsh := infSupAvgOp_shift hState r (α_seq m) (-α_seq m) (γ_seq m * v_seq m s₀)
      (γ_seq m • h_seq m)
    rw [add_neg_cancel, ← harg, ← infSupDiscOp_eq_infSupAvgOp, hv_fix m] at hsh
    ext s; have hs := congr_fun hsh s
    simp only [h_seq, α_seq, Pi.sub_apply, Pi.add_apply, Function.const_apply] at hs ⊢; linarith
  have hh_conv : Tendsto (h_seq ∘ φ) atTop (𝓝 u') := (continuous_fst.tendsto _).comp hφ_conv
  have hα_conv : Tendsto (α_seq ∘ φ) atTop (𝓝 α') := (continuous_snd.tendsto _).comp hφ_conv
  have hγh_conv : Tendsto (fun m ↦ γ_seq (φ m) • h_seq (φ m)) atTop (𝓝 u') := by
    simpa using (hγ_tendsto.comp hφ_mono.tendsto_atTop).smul hh_conv
  have hop_conv : Tendsto (fun m ↦ infSupAvgOp P_set r (α_seq (φ m)) (γ_seq (φ m) • h_seq (φ m)))
      atTop (𝓝 (infSupAvgOp P_set r α' u')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_infSupAvgOp_sub_le hState r (α_seq (φ m)) α' (γ_seq (φ m) • h_seq (φ m)) u') ?_
    have h1 : Tendsto (fun m ↦ |α_seq (φ m) - α'|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hα_conv
    simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp hγh_conv)
  have heq_seq : (fun m ↦ infSupAvgOp P_set r (α_seq (φ m)) (γ_seq (φ m) • h_seq (φ m))) =
      h_seq ∘ φ := funext fun m ↦ (hnorm_eq (φ m)).symm
  exact (tendsto_nhds_unique (heq_seq ▸ hh_conv) hop_conv).symm

end Lemma1

/-! ### 3. Minimax Exchange (Lemma 2) and Gain Uniqueness (Lemma 3) -/

section Lemma2AndLemma3

variable {S A : Type*}

/-- Under convexity of every `P_set s`, any solution `(u', α')` of the inf-sup equation
`infSupAvgOp P_set r α' u' = u'` satisfies `IsConstantGainSolution P_set r u' α'`. -/
theorem lem_inf_sup_to_optimal_bellman [Fintype S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    (hConv : ∀ s, Convex ℝ (P_set s)) {r : S → A → S → ℝ} {u' : S → ℝ} {α' : ℝ}
    (hIS : infSupAvgOp P_set r α' u' = u') :
    IsConstantGainSolution P_set r u' α' := by
  rw [isConstantGainSolution_iff]; ext s
  let X : Set (A → S → ℝ) := P_set s; let Y : Set (A → ℝ) := {φ | IsProbDist φ}
  let L₀ : (A → S → ℝ) → (A → ℝ) → ℝ := fun q_s φ ↦
    ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x + u' x)
  have hY_ne : Y.Nonempty := by
    classical obtain ⟨a₀⟩ := ‹Nonempty A›; exact ⟨_, isProbDist_ite_eq a₀⟩
  have hbdd_below : ∀ φ ∈ Y, BddBelow ((fun q_s ↦ L₀ q_s φ) '' X) := fun φ hφ ↦ by
    refine ⟨-∑ a : A, φ a * ‖fun x ↦ r s a x + u' x‖, fun _ ⟨q_s, hq, h⟩ ↦ h ▸ ?_⟩
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
    have habs := abs_expect_le_norm (hState.isProbDist hq a) (fun x ↦ r s a x + u' x)
    linarith [mul_le_mul_of_nonneg_left (neg_le.mp ((neg_le_abs _).trans habs)) (hφ.nonneg a)]
  have hcont_x : ∀ φ ∈ Y, ContinuousOn (fun q_s ↦ L₀ q_s φ) X := fun _ _ ↦
    (continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun x _ ↦
        ((continuous_apply x).comp
          (continuous_apply a : Continuous fun q_s : A → S → ℝ ↦ q_s a)).mul
          continuous_const)).continuousOn
  have hconv_x : ∀ φ ∈ Y, ConvexOn ℝ X (fun q_s ↦ L₀ q_s φ) := fun _ _ ↦
    ⟨hConv s, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
      simp only [L₀, expect_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring⟩
  have hcont_y : ∀ q_s ∈ X, ContinuousOn (fun φ ↦ L₀ q_s φ) Y := fun _ _ ↦
    (continuous_finsetSum Finset.univ fun a _ ↦
      (continuous_apply a).mul continuous_const).continuousOn
  have hconc_y : ∀ q_s ∈ X, ConcaveOn ℝ Y (fun φ ↦ L₀ q_s φ) := fun _ _ ↦
    ⟨convex_setOf_isProbDist, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
      simp only [L₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  have hsion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    (hState.nonempty s) hY_ne isCompact_setOf_isProbDist hbdd_below hcont_x hconv_x hcont_y hconc_y
  have hmax : GameTheory.maximinValue X Y L₀ = optAvgBellmanOp P_set r u' s := rfl
  have hmin : GameTheory.minimaxValue X Y L₀ = infSupAvgOp P_set r 0 u' s := by
    rw [GameTheory.minimaxValue_def, infSupAvgOp_apply]; simp_rw [sub_zero]; rfl
  have hsh := congr_fun (infSupAvgOp_shift hState r 0 α' 0 u') s
  rw [zero_add, show u' + Function.const S 0 = u' by ext; simp, hIS] at hsh
  simp only [Pi.add_apply, Function.const_apply, zero_sub] at hsh ⊢; linarith

/-- Any two solutions `(u, α)` and `(v, β)` of `IsConstantGainSolution P_set r` have equal constant
gain `α = β`. -/
theorem lem_constant_gain_uniqueness [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_set : S → Set (A → S → ℝ)} (hState : IsStateUncertaintySet P_set)
    {r : S → A → S → ℝ} {u v : S → ℝ} {α β : ℝ}
    (hu : IsConstantGainSolution P_set r u α) (hv : IsConstantGainSolution P_set r v β) :
    α = β := by
  have hle : ∀ {u₁ u₂ : S → ℝ} {α₁ α₂ : ℝ},
      IsConstantGainSolution P_set r u₁ α₁ → IsConstantGainSolution P_set r u₂ α₂ → α₁ ≤ α₂ := by
    intro u₁ u₂ α₁ α₂ h₁ h₂
    obtain ⟨s_bar, -, hs_bar⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ u₁ s - u₂ s)
    let c := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ u₁ s - u₂ s)
    have hu_le : u₁ ≤ u₂ + Function.const S c := fun s ↦ by
      change u₁ s ≤ u₂ s + c; linarith [Finset.le_sup' (fun x ↦ u₁ x - u₂ x) (Finset.mem_univ s)]
    have hmono := optAvgBellmanOp_mono hState r hu_le s_bar
    rw [optAvgBellmanOp_add_const hState r u₂ c, isConstantGainSolution_iff.mp h₁,
      isConstantGainSolution_iff.mp h₂] at hmono
    simp only [Pi.add_apply, Function.const_apply] at hmono; linarith [hs_bar]
  exact le_antisymm (hle hu hv) (hle hv hu)

end Lemma2AndLemma3

/-! ### 4. Divergence Nonnegativity, Support Preservation, and Adversarial Weak Communication -/

section Lemma4

variable {S A : Type*}

private lemma sum_filter_pos_eq_one [Fintype S] {q p : S → ℝ} [DecidablePred (0 < p ·)]
    (hq : IsProbDist q) (hp : ∀ x, 0 ≤ p x) (hac : AbsCont q p) :
    ∑ x ∈ Finset.univ.filter (0 < p ·), q x = 1 := by
  have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (0 < p ·) q
  have hz : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x), q x = 0 := Finset.sum_eq_zero fun x hx ↦
    hac x (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp x))
  linarith [hq.sum_eq_one]

/-- Discrete KL divergence is nonnegative for probability distributions satisfying `AbsCont q p`. -/
lemma klDivDist_nonneg [Fintype S] {q p : S → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hac : AbsCont q p) : 0 ≤ klDivDist q p := by
  classical
  have hterm : ∀ x ∈ Finset.univ.filter (0 < p ·), q x * Real.log (q x / p x) =
      p x * InformationTheory.klFun (q x / p x) - p x + q x := fun x hx ↦ by
    have hpx : p x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    rw [InformationTheory.klFun_apply]; field_simp [hpx]; ring
  rw [klDivDist_eq_sum_filter, Finset.sum_congr rfl hterm]
  simp only [sub_add, Finset.sum_sub_distrib, sum_filter_pos_eq_one hp hp.nonneg (absCont_refl p),
    sum_filter_pos_eq_one hq hp.nonneg hac, sub_self, sub_zero]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x)
    (InformationTheory.klFun_nonneg (div_nonneg (hq.nonneg x) (hp.nonneg x)))

/-- Discrete `f_k`-divergence (`k > 1`) is nonnegative for nonnegative `q`. -/
lemma fkDivDist_nonneg [Fintype S] {k : ℝ} (hk : 1 < k) {q p : S → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ fkDivDist k q p := by
  classical rw [fkDivDist_eq_sum_filter]
  exact Finset.sum_nonneg fun x hx ↦ mul_nonneg (Finset.mem_filter.mp hx).2.le
    (fkGen_nonneg hk (div_nonneg (hq x) (Finset.mem_filter.mp hx).2.le))

/-- Under `IsDivergenceUncertainty`, every `Q ∈ U_map P` preserves exact transition support:
`0 < P s a s' ↔ 0 < Q s a s'`. -/
theorem pos_iff_pos_of_isDivergenceUncertainty [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {hP : IsTransitionKernel P} {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hDiv : IsDivergenceUncertainty P hP δ U_map)
    {Q : S → A → S → ℝ} (hQ : inUncertaintySet (U_map P) Q) (s : S) (a : A) (s' : S) :
    0 < P s a s' ↔ 0 < Q s a s' := by
  classical
  have : Nonempty S := ⟨s⟩; have : Nonempty A := ⟨a⟩
  have hState := isStateUncertaintySet_of_divergence_or_metric hP (Or.inl hDiv)
  have hq : IsProbDist (Q s a) := hState.isProbDist (hQ s) a
  have hp : IsProbDist (P s a) := hP s a
  obtain ⟨-, -, hcases⟩ := isDivergenceUncertainty_iff.mp hDiv
  have hac_all : ∀ b : A, AbsCont (Q s b) (P s b) := by
    rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, -, rfl, -⟩ | ⟨k, -, rfl, -⟩
    · exact fun b ↦ (hQ s b).2.1
    · exact fun b ↦ ((hQ s).1 b).2
    · exact fun b ↦ (hQ s b).2.1
    · exact fun b ↦ ((hQ s).1 b).2
  refine ⟨fun hp_pos ↦ ?_, fun hq_pos ↦ ?_⟩
  · by_contra hnq
    have hq0 : Q s a s' = 0 := le_antisymm (not_lt.mp hnq) (hq.nonneg s')
    rcases eq_or_lt_of_le (hp.le_one s') with hp1 | hp_lt1
    · have hp_er := Finset.add_sum_erase Finset.univ (P s a) (Finset.mem_univ s')
      rw [hp.sum_eq_one, hp1] at hp_er
      have hp0_ne : ∀ x : S, x ≠ s' → P s a x = 0 := fun x hx ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hp.nonneg y).mp (by linarith) x
          (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      have hq_all0 : ∀ x : S, Q s a x = 0 := fun x ↦
        if hx : x = s' then hx ▸ hq0 else hac_all a x (hp0_ne x hx)
      linarith [hq.sum_eq_one, Finset.sum_eq_zero (s := Finset.univ) fun x _ ↦ hq_all0 x]
    · have h1p_pos : 0 < 1 - P s a s' := sub_pos.mpr hp_lt1
      have hmin_le : minSupport P ≤ P s a s' := minSupport_le_of_pos hp_pos
      have h1min_pos : 0 < 1 - minSupport P := by linarith
      have hkl_lb : -Real.log (1 - minSupport P) ≤ klDivDist (Q s a) (P s a) := by
        let S_pos := Finset.univ.filter (0 < P s a ·)
        have hs'_mem : s' ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ s', hp_pos⟩
        have hp_rest : ∑ x ∈ S_pos.erase s', P s a x = 1 - P s a s' := by
          linarith [Finset.add_sum_erase S_pos (P s a) hs'_mem,
            sum_filter_pos_eq_one hp hp.nonneg (absCont_refl (P s a))]
        have hq_rest : ∑ x ∈ S_pos.erase s', Q s a x = 1 := by
          linarith [Finset.add_sum_erase S_pos (Q s a) hs'_mem, hq0,
            sum_filter_pos_eq_one hq hp.nonneg (hac_all a)]
        have hkl_er : klDivDist (Q s a) (P s a) =
            ∑ x ∈ S_pos.erase s', Q s a x * Real.log (Q s a x / P s a x) := by
          rw [klDivDist_eq_sum_filter]
          have her := Finset.add_sum_erase S_pos
            (fun x ↦ Q s a x * Real.log (Q s a x / P s a x)) hs'_mem
          rw [hq0, zero_mul, zero_add] at her; exact her.symm
        have hnn : 0 ≤ ∑ x ∈ S_pos.erase s', (P s a x / (1 - P s a s')) *
            InformationTheory.klFun (Q s a x * (1 - P s a s') / P s a x) :=
          Finset.sum_nonneg fun x hx ↦ mul_nonneg (div_nonneg (hp.nonneg x) h1p_pos.le)
            (InformationTheory.klFun_nonneg (div_nonneg (mul_nonneg (hq.nonneg x) h1p_pos.le)
              (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2.le))
        have hid : ∀ x ∈ S_pos.erase s', (P s a x / (1 - P s a s')) *
              InformationTheory.klFun (Q s a x * (1 - P s a s') / P s a x) =
            Q s a x * Real.log (Q s a x / P s a x) + Q s a x * Real.log (1 - P s a s') +
              P s a x / (1 - P s a s') - Q s a x := fun x hx ↦ by
          have hpx : 0 < P s a x := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
          rw [InformationTheory.klFun_apply]
          rcases eq_or_lt_of_le (hq.nonneg x) with hqx0 | hqx_pos
          · simp [← hqx0]
          · rw [show Q s a x * (1 - P s a s') / P s a x = (Q s a x / P s a x) * (1 - P s a s') by
              ring, Real.log_mul (div_pos hqx_pos hpx).ne' h1p_pos.ne']
            field_simp [hpx.ne', h1p_pos.ne']
        rw [Finset.sum_congr rfl hid] at hnn
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, hp_rest, hq_rest, div_self h1p_pos.ne', one_mul] at hnn
        linarith [Real.log_le_log h1p_pos (by linarith : 1 - P s a s' ≤ 1 - minSupport P)]
      have hfk_lb : ∀ {k : ℝ}, 1 < k → minSupport P / k ≤ fkDivDist k (Q s a) (P s a) := by
        intro k hk; rw [fkDivDist_eq_sum_filter]
        calc minSupport P / k ≤ P s a s' / k := div_le_div_of_nonneg_right hmin_le (by linarith)
          _ = P s a s' * fkGen k (Q s a s' / P s a s') := by
              rw [hq0, zero_div, fkGen_zero hk]; ring
          _ ≤ ∑ x ∈ Finset.univ.filter (0 < P s a ·), P s a x * fkGen k (Q s a x / P s a x) :=
              Finset.single_le_sum (fun x hx ↦ mul_nonneg (hp.nonneg x)
                (fkGen_nonneg hk (div_nonneg (hq.nonneg x) (Finset.mem_filter.mp hx).2.le)))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hp_pos⟩)
      rcases hcases with ⟨rfl, hrad⟩ | ⟨rfl, hrad⟩ | ⟨k, hk, rfl, hrad⟩ | ⟨k, hk, rfl, hrad⟩
      · have hexp : Real.exp (-δ) ≤ 1 - minSupport P := by
          rw [← Real.exp_log h1min_pos]
          exact Real.exp_le_exp.mpr (by linarith [hkl_lb.trans (hQ s a).2.2])
        linarith
      · have hle_sum := (Finset.single_le_sum
          (fun b _ ↦ klDivDist_nonneg (hState.isProbDist (hQ s) b) (hP s b) (hac_all b))
          (Finset.mem_univ a)).trans (hQ s).2
        have hexp : Real.exp (-(Fintype.card A : ℝ) * δ) ≤ 1 - minSupport P := by
          rw [← Real.exp_log h1min_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith
      · linarith [hfk_lb hk, (hQ s a).2.2]
      · have hle_sum := (Finset.single_le_sum
          (fun b _ ↦ fkDivDist_nonneg hk (hState.isProbDist (hQ s) b).nonneg)
          (Finset.mem_univ a)).trans (hQ s).2
        have hcard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hlt := mul_lt_mul_of_pos_left hrad hcard
        rw [show (Fintype.card A : ℝ) * (minSupport P / (k * (Fintype.card A : ℝ))) =
          minSupport P / k by field_simp [hcard.ne']] at hlt
        linarith [hfk_lb hk]
  · by_contra hnp
    exact hq_pos.ne' (hac_all a s' (le_antisymm (not_lt.mp hnp) (hp.nonneg s')))

/-- Under `IsDivergenceUncertainty`, every transition kernel `Q ∈ U_map P` induces a weakly
communicating MDP. -/
theorem lem_adversarial_weak_communication [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {hP : IsTransitionKernel P} {δ : ℝ}
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hDiv : IsDivergenceUncertainty P hP δ U_map) :
    IsAdversaryWeaklyCommunicating (U_map P) := by
  classical
  intro Q hQ
  have hState := isStateUncertaintySet_of_divergence_or_metric hP (Or.inl hDiv)
  have hQ_ker : IsTransitionKernel Q := fun s a ↦ hState.isProbDist (hQ s) a
  refine ⟨hQ_ker, ?_⟩
  obtain ⟨C, T, hdisj, huniv, hcomm, htrans⟩ := hDiv.1
  have hmat_pos : ∀ (π : S → A → ℝ), IsStationaryPolicy π → ∀ (m : ℕ) (x y : S),
      0 < ((inducedMatrix P π) ^ m) x y ↔ 0 < ((inducedMatrix Q π) ^ m) x y := by
    intro π hπ m x y
    have hrel_eq : (fun u z ↦ 0 < inducedMatrix P π u z) =
        (fun u z ↦ 0 < inducedMatrix Q π u z) := by
      ext u z; simp only [inducedMatrix_apply,
        finset_sum_pos_iff_of_nonneg fun a ↦ mul_nonneg ((hπ u).nonneg a) ((hP u a).nonneg z),
        finset_sum_pos_iff_of_nonneg fun a ↦ mul_nonneg ((hπ u).nonneg a) ((hQ_ker u a).nonneg z)]
      refine exists_congr fun a ↦ ?_
      have hpq := pos_iff_pos_of_isDivergenceUncertainty hDiv hQ u a z
      exact ⟨fun h ↦ mul_pos (pos_of_mul_pos_left h ((hP u a).nonneg z))
        (hpq.mp (pos_of_mul_pos_right h ((hπ u).nonneg a))),
        fun h ↦ mul_pos (pos_of_mul_pos_left h ((hQ_ker u a).nonneg z))
          (hpq.mpr (pos_of_mul_pos_right h ((hπ u).nonneg a)))⟩
    rw [matrix_pow_pos_iff_reachesExact (isStochasticMatrix_inducedMatrix hP hπ).1,
      matrix_pow_pos_iff_reachesExact (isStochasticMatrix_inducedMatrix hQ_ker hπ).1, hrel_eq]
  refine ⟨C, T, hdisj, huniv, fun x hx y hy ↦ ?_, fun w hw π hπ ↦ ?_⟩
  · obtain ⟨π, hπ, hxy⟩ := hcomm x hx y hy
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (inducedKernel_communicates_iff hP hπ x y).mp hxy
    exact ⟨π, hπ, (inducedKernel_communicates_iff hQ_ker hπ x y).mpr
      ⟨⟨m, (hmat_pos π hπ m x y).mp hm⟩, ⟨n, (hmat_pos π hπ n y x).mp hn⟩⟩⟩
  · obtain ⟨y, ⟨m, hm⟩, hnot⟩ := (inducedKernel_isTransient_iff hP hπ w).mp (htrans w hw π hπ)
    exact (inducedKernel_isTransient_iff hQ_ker hπ w).mpr
      ⟨y, ⟨m, (hmat_pos π hπ m w y).mp hm⟩, fun ⟨n, hn⟩ ↦ hnot ⟨n, (hmat_pos π hπ n y w).mpr hn⟩⟩

end Lemma4

end Papers.arxiv_2609_32727
