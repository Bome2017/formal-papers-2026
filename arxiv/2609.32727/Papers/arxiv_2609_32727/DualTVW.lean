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

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-!
# Total-Variation and Wasserstein Robust Bellman Dual Forms

This module formalizes the fixed-policy robust Bellman dual representations for SA- and
S-rectangular total-variation and `ℓ`-Wasserstein uncertainty sets, together with the
product-space Kantorovich transport-cost reduction on `A × S`, from Appendix B of
`arXiv:2609.32727v1`:

- **Lemmas 9 and 10 (`lem_sa_rec_tv_dual`, `lem_s_rec_tv_dual`)**: SA- and S-rectangular
  total-variation fixed-policy Bellman duality and dual optimizer attainment
  (`exists_tvLocalSet_dual_attained`, `exists_s_rec_tv_dual_attained`).
- **Lemmas 11 and 12 + Remark (`lem_sa_rec_wasserstein_dual`, `lem_s_rec_wasserstein_dual`,
  `prodKantorovichCost_prodActionDist`)**: SA- and S-rectangular `ℓ`-Wasserstein fixed-policy
  Bellman duality and the action-preserving product-space Kantorovich cost identity on `A × S`.

## Main declarations

- `Papers.arxiv_2609_32727.tvLocalSet_dual`,
  `Papers.arxiv_2609_32727.exists_tvLocalSet_dual_attained`,
  `Papers.arxiv_2609_32727.saPolicyBellmanOp_tvLocalSet_dual`,
  `Papers.arxiv_2609_32727.lem_sa_rec_tv_dual`,
  `Papers.arxiv_2609_32727.lem_s_rec_tv_dual`,
  `Papers.arxiv_2609_32727.exists_s_rec_tv_dual_attained`
- `Papers.arxiv_2609_32727.wassersteinLocalSet_dual`,
  `Papers.arxiv_2609_32727.saPolicyBellmanOp_wassersteinLocalSet_dual`,
  `Papers.arxiv_2609_32727.lem_sa_rec_wasserstein_dual`,
  `Papers.arxiv_2609_32727.lem_s_rec_wasserstein_dual`
- `Papers.arxiv_2609_32727.prodActionDist`,
  `Papers.arxiv_2609_32727.prodTransportCost`,
  `Papers.arxiv_2609_32727.prodKantorovichCost`,
  `Papers.arxiv_2609_32727.prodKantorovichCost_prodActionDist`

## Source correspondence

- `appendices/NotationsAndDualForms.tex` (`arXiv:2609.32727v1`):
  - `\label{lem:sa-rec-tv-dual}`: `lem_sa_rec_tv_dual`.
  - `\label{lem:s-rec-tv-dual}`: `lem_s_rec_tv_dual`.
  - `\label{lem:sa-rec-wasserstein-dual}`: `lem_sa_rec_wasserstein_dual`.
  - `\label{lem:s-rec-wasserstein-dual}` and Remark: `lem_s_rec_wasserstein_dual`,
    `prodKantorovichCost_prodActionDist`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_32727

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))


/-! ### 2. Lemmas 9 and 10: SA- and S-Rectangular Total-Variation Dual Forms -/

section DualTV

variable {S A : Type*}

private lemma abs_expect_sub_le_finTvDist_spanNorm [Fintype S] [Nonempty S]
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (h : S → ℝ) :
    |expect p h - expect q h| ≤ finTvDist p q * spanNorm h := by
  let M := Finset.univ.sup' Finset.univ_nonempty h
  let m := Finset.univ.inf' Finset.univ_nonempty h
  let mid := (M + m) / 2
  have hp_c := expect_const hp mid
  have hq_c := expect_const hq mid
  simp only [expect_def, Function.const_apply] at hp_c hq_c ⊢
  have hdiff : (∑ x : S, p x * h x) - ∑ x : S, q x * h x = ∑ x : S, (p x - q x) * (h x - mid) := by
    rw [show (∑ x : S, p x * h x) - ∑ x : S, q x * h x =
      ((∑ x : S, p x * h x) - ∑ x : S, p x * mid) - ((∑ x : S, q x * h x) - ∑ x : S, q x * mid) by
        linarith]
    simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have habs_mid : ∀ x : S, |h x - mid| ≤ spanNorm h / 2 := fun x ↦ by
    rw [spanNorm_def, abs_le]; dsimp only [mid, M, m]
    exact ⟨by linarith [Finset.le_sup' h (Finset.mem_univ x), Finset.inf'_le h (Finset.mem_univ x)],
      by linarith [Finset.le_sup' h (Finset.mem_univ x), Finset.inf'_le h (Finset.mem_univ x)]⟩
  rw [hdiff, finTvDist_apply]
  calc
    |∑ x : S, (p x - q x) * (h x - mid)|
      ≤ ∑ x : S, |(p x - q x) * (h x - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : S, |p x - q x| * (spanNorm h / 2) := Finset.sum_le_sum fun x _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_mid x) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * (∑ x : S, |p x - q x|) * spanNorm h := by rw [← Finset.sum_mul]; ring

private lemma simplex_tv_penalized_min [Fintype S] [Nonempty S]
    {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) (u : S → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let m := Finset.univ.inf' Finset.univ_nonempty u
    (∀ q : S → ℝ, IsProbDist q →
      expect p₀ (fun x ↦ min (u x) (m + lam)) ≤ expect q u + lam * finTvDist q p₀) ∧
    ∃ q_star : S → ℝ, IsProbDist q_star ∧
      expect q_star u + lam * finTvDist q_star p₀ = expect p₀ (fun x ↦ min (u x) (m + lam)) := by
  classical
  intro m
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · let g : S → ℝ := fun x ↦ min (u x) (m + lam)
    have hg_span : spanNorm g ≤ lam := spanNorm_le_iff.mpr fun x y ↦ by
      linarith [min_le_right (u x) (m + lam),
        le_min (Finset.inf'_le u (Finset.mem_univ y)) (by linarith : m ≤ m + lam)]
    have htv := (abs_le.mp (abs_expect_sub_le_finTvDist_spanNorm hp₀ hq g)).2
    rw [finTvDist_comm] at htv
    have hsp := mul_le_mul_of_nonneg_left hg_span (finTvDist_nonneg q p₀)
    have hq_le : expect q g ≤ expect q u := expect_mono hq.nonneg fun _ ↦ min_le_left _ _
    linarith
  · obtain ⟨y_min, -, hy_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    let H := Finset.univ.filter (fun x : S ↦ m + lam < u x)
    let α := ∑ x ∈ H, p₀ x
    have hα_nn : 0 ≤ α := Finset.sum_nonneg fun x _ ↦ hp₀.nonneg x
    have hy_not_H : y_min ∉ H := by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      dsimp only [m]; rw [hy_min]; linarith
    let q_star : S → ℝ := fun x ↦ (if x ∈ H then 0 else p₀ x) + (if x = y_min then α else 0)
    have hq_nn : ∀ x : S, 0 ≤ q_star x := fun x ↦ by
      dsimp only [q_star]
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact le_rfl
        · exact hp₀.nonneg x
      · split_ifs
        · exact hα_nn
        · exact le_rfl
    have hq_prob : IsProbDist q_star := by
      rw [isProbDist_iff]; refine ⟨hq_nn, ?_⟩
      dsimp only [q_star]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y_min,
        ite_eq_left (Finset.mem_univ y_min)]
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H) p₀
      have hfilt : (∑ x : S, if x ∈ H then (0 : ℝ) else p₀ x) =
          ∑ x ∈ Finset.univ.filter (· ∉ H), p₀ x := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      have hH_eq : Finset.univ.filter (· ∈ H) = H := by ext x; simp
      rw [hfilt]; rw [hH_eq] at hpart; linarith [hp₀.sum_eq_one]
    have htv_eq : finTvDist q_star p₀ = α := by
      rw [finTvDist_apply]
      have hdiff_x : ∀ x : S, |q_star x - p₀ x| =
          (if x ∈ H then p₀ x else 0) + (if x = y_min then α else 0) := fun x ↦ by
        dsimp only [q_star]
        by_cases hxy : x = y_min
        · subst hxy; simp [hy_not_H, abs_of_nonneg hα_nn]
        · by_cases hxH : x ∈ H <;> simp [hxy, hxH, abs_of_nonneg (hp₀.nonneg x)]
      simp_rw [hdiff_x]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y_min,
        ite_eq_left (Finset.mem_univ y_min), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      change (1 / 2 : ℝ) * (α + α) = α; ring
    refine ⟨q_star, hq_prob, ?_⟩
    rw [htv_eq, expect_def, expect_def]; dsimp only [q_star]
    simp_rw [add_mul]; rw [Finset.sum_add_distrib]
    have hy_sum : (∑ x : S, (if x = y_min then α else 0) * u x) = α * m := by
      have hite : ∀ x : S, (if x = y_min then α else 0) * u x =
          if x = y_min then α * m else 0 := fun x ↦ by
        rcases eq_or_ne x y_min with rfl | hne
        · simp [show u x = m from hy_min.symm]
        · simp [hne]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ y_min, ite_eq_left (Finset.mem_univ y_min)]
    have hα_eq : α * m + lam * α = ∑ x ∈ H, p₀ x * (m + lam) := by
      dsimp only [α]; rw [← Finset.sum_mul]; ring
    have hcompl : (∑ x : S, (if x ∈ H then (0 : ℝ) else p₀ x) * u x) +
        ∑ x ∈ H, p₀ x * (m + lam) = ∑ x : S, p₀ x * min (u x) (m + lam) := by
      rw [show (∑ x ∈ H, p₀ x * (m + lam)) = ∑ x : S, if x ∈ H then p₀ x * (m + lam) else 0 by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter],
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxH : x ∈ H
      · simp [hxH, min_eq_right (Finset.mem_filter.mp hxH).2.le]
      · simp [hxH, min_eq_left (not_lt.mp fun hgt ↦
          hxH (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgt⟩))]
    linarith

private lemma s_rec_tv_dual_core [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {δ : ℝ} (hδ : 0 < δ) {p : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (w : A → S → ℝ) :
    let primal := sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) ''
      {q_s | (∀ a, IsProbDist (q_s a)) ∧
        ∑ a : A, finTvDist (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ})
    let dualObj : (A → S → ℝ) → ℝ := fun μ ↦
      (∑ a : A, expect (p a) (w a - μ a)) -
        (Fintype.card A : ℝ) * δ *
          Finset.univ.sup' Finset.univ_nonempty (fun a ↦ spanNorm (w a - μ a))
    primal = sSup (dualObj '' {μ : A → S → ℝ | ∀ a x, 0 ≤ μ a x}) ∧
      ∃ μ_star : A → S → ℝ, (∀ a x, 0 ≤ μ_star a x) ∧
        (∀ a, spanNorm (w a - μ_star a) ≤ spanNorm (w a)) ∧
        dualObj μ_star = primal := by
  intro primal dualObj
  let U : Set (A → S → ℝ) := {q_s | (∀ a, IsProbDist (q_s a)) ∧
    ∑ a : A, finTvDist (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ}
  have hp_mem : p ∈ U := ⟨hp, by simp only [finTvDist_self, Finset.sum_const_zero]; positivity⟩
  have hweak : ∀ μ : A → S → ℝ, (∀ a x, 0 ≤ μ a x) → ∀ q_s ∈ U,
      dualObj μ ≤ ∑ a : A, expect (q_s a) (w a) := fun μ hμ q_s hq ↦ by
    let M_sp := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ spanNorm (w a - μ a))
    have hM_nn : 0 ≤ M_sp := (spanNorm_nonneg _).trans
      (Finset.le_sup' (fun a ↦ spanNorm (w a - μ a)) (Finset.mem_univ (Classical.arbitrary A)))
    have ha_le : ∀ a : A, expect (p a) (w a - μ a) - finTvDist (q_s a) (p a) * M_sp ≤
        expect (q_s a) (w a) := fun a ↦ by
      have htv := (abs_le.mp (abs_expect_sub_le_finTvDist_spanNorm (hp a) (hq.1 a) (w a - μ a))).2
      rw [finTvDist_comm] at htv
      have hsp := mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b ↦ spanNorm (w b - μ b)) (Finset.mem_univ a))
        (finTvDist_nonneg (q_s a) (p a))
      have hmo := expect_mono (f := w a - μ a) (g := w a) (hq.1 a).nonneg
        fun x ↦ sub_le_self (w a x) (hμ a x)
      linarith
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ha_le a
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    dsimp only [dualObj]; linarith [mul_le_mul_of_nonneg_right hq.2 hM_nn]
  have hbdd_U : BddBelow ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) '' U) :=
    ⟨dualObj 0, by rintro _ ⟨q_s, hq, rfl⟩; exact hweak 0 (fun _ _ ↦ le_rfl) q_s hq⟩
  have hbdd_D : BddAbove (dualObj '' {μ : A → S → ℝ | ∀ a x, 0 ≤ μ a x}) :=
    ⟨∑ a : A, expect (p a) (w a), by rintro _ ⟨μ, hμ, rfl⟩; exact hweak μ hμ p hp_mem⟩
  let X : Set ℝ := Set.Ici 0
  let Y : Set (A → S → ℝ) := {q_s | ∀ a, IsProbDist (q_s a)}
  have hcoord : ∀ (a : A) (x : S), Continuous (fun q_s : A → S → ℝ ↦ q_s a x) := fun a x ↦
    (continuous_apply x).comp (continuous_apply a : Continuous fun q_s : A → S → ℝ ↦ q_s a)
  have hY_conv : Convex ℝ Y := fun q1 hq1 q2 hq2 c1 c2 hc1 hc2 hsum a ↦ by
    rw [isProbDist_iff]
    refine ⟨fun x ↦ add_nonneg (mul_nonneg hc1 ((hq1 a).nonneg x))
      (mul_nonneg hc2 ((hq2 a).nonneg x)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (hq1 a).sum_eq_one, (hq2 a).sum_eq_one]
    linarith
  have hY_comp : IsCompact Y := by
    have hclosed : IsClosed Y := by
      rw [show Y = (⋂ a : A, ⋂ x : S, {q_s : A → S → ℝ | 0 ≤ q_s a x}) ∩
          ⋂ a : A, {q_s : A → S → ℝ | ∑ x : S, q_s a x = 1} by
        ext q_s; simp [Y, isProbDist_iff, forall_and]]
      exact (isClosed_iInter fun a ↦ isClosed_iInter fun x ↦
        isClosed_le continuous_const (hcoord a x)).inter
        (isClosed_iInter fun a ↦ isClosed_eq
          (continuous_sum_finset Finset.univ fun x _ ↦ hcoord a x) continuous_const)
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hclosed fun q_s hq a _ x _ ↦ (hq a).mem_Icc x
  let L : ℝ → (A → S → ℝ) → ℝ := fun lam q_s ↦
    -((∑ a : A, expect (q_s a) (w a)) +
      lam * ((∑ a : A, finTvDist (q_s a) (p a)) - (Fintype.card A : ℝ) * δ))
  have hcont_x : ∀ q_s ∈ Y, ContinuousOn (fun lam ↦ L lam q_s) X := fun _ _ ↦ by
    dsimp only [L]; fun_prop
  have hconv_x : ∀ q_s ∈ Y, ConvexOn ℝ X (fun lam ↦ L lam q_s) := fun q_s _ ↦
    ⟨convex_Ici 0, fun _ _ _ _ u v _ _ huv ↦ by
      dsimp only [L]; simp only [smul_eq_mul]
      linarith [show u * (-∑ a, expect (q_s a) (w a)) + v * (-∑ a, expect (q_s a) (w a)) =
        -(∑ a, expect (q_s a) (w a)) by linear_combination -(∑ a, expect (q_s a) (w a)) * huv]⟩
  have hcont_y : ∀ lam ∈ X, ContinuousOn (fun q_s ↦ L lam q_s) Y := fun _ _ ↦ by
    dsimp only [L]; simp only [expect_def, finTvDist_apply]
    refine Continuous.continuousOn (Continuous.neg (Continuous.add ?_
      (continuous_const.mul (Continuous.sub ?_ continuous_const))))
    · exact continuous_sum_finset Finset.univ fun a _ ↦ continuous_sum_finset Finset.univ fun x _ ↦
        (hcoord a x).mul continuous_const
    · exact continuous_sum_finset Finset.univ fun a _ ↦ continuous_const.mul
        (continuous_sum_finset Finset.univ fun x _ ↦ ((hcoord a x).sub continuous_const).abs)
  have hconc_y : ∀ lam ∈ X, ConcaveOn ℝ Y (fun q_s ↦ L lam q_s) := fun lam (hlam : 0 ≤ lam) ↦ by
    refine ⟨hY_conv, fun q1 _ q2 _ u v hu hv huv ↦ ?_⟩
    dsimp only [L]; simp only [expect_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hexp_lin : ∑ a : A, ∑ x : S, (u * q1 a x + v * q2 a x) * w a x =
        u * (∑ a : A, ∑ x : S, q1 a x * w a x) + v * (∑ a : A, ∑ x : S, q2 a x * w a x) := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htv_a : ∀ a : A, finTvDist (u • q1 a + v • q2 a) (p a) ≤
        u * finTvDist (q1 a) (p a) + v * finTvDist (q2 a) (p a) := fun a ↦ by
      simp only [finTvDist_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_abs : ∑ x : S, |(u * q1 a x + v * q2 a x) - p a x| ≤
          u * (∑ x : S, |q1 a x - p a x|) + v * (∑ x : S, |q2 a x - p a x|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [show (u * q1 a x + v * q2 a x) - p a x =
          u * (q1 a x - p a x) + v * (q2 a x - p a x) by linear_combination p a x * huv]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu,
          abs_of_nonneg hv])
      linarith
    have htv_sum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ htv_a a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htv_sum
    have hmul_cvx := mul_le_mul_of_nonneg_left htv_sum hlam
    have hconst : lam * ((Fintype.card A : ℝ) * δ) =
        u * (lam * ((Fintype.card A : ℝ) * δ)) + v * (lam * ((Fintype.card A : ℝ) * δ)) := by
      linear_combination -(lam * ((Fintype.card A : ℝ) * δ)) * huv
    exact (by simpa only [Pi.add_apply, Pi.smul_apply] using
      show -(∑ a, ∑ x, (u * q1 a x + v * q2 a x) * w a x +
          lam * (∑ a, finTvDist (u • q1 a + v • q2 a) (p a) - (Fintype.card A : ℝ) * δ)) ≥
        u * -(∑ a, ∑ x, q1 a x * w a x +
          lam * (∑ a, finTvDist (q1 a) (p a) - (Fintype.card A : ℝ) * δ)) +
        v * -(∑ a, ∑ x, q2 a x * w a x +
          lam * (∑ a, finTvDist (q2 a) (p a) - (Fintype.card A : ℝ) * δ)) by linarith)
  have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    ⟨p, hp⟩ hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y
  let m_w : A → ℝ := fun a ↦ Finset.univ.inf' Finset.univ_nonempty (w a)
  let phi : ℝ → ℝ := fun lam ↦
    (∑ a : A, expect (p a) (fun x ↦ min (w a x) (m_w a + lam))) -
      lam * ((Fintype.card A : ℝ) * δ)
  have hinner_Y : ∀ lam ∈ X, (⨆ q_s ∈ Y, (L lam q_s : EReal)) = (-phi lam : ℝ) :=
    fun lam (hlam : 0 ≤ lam) ↦ by
      have hmin_a := fun a : A ↦ simplex_tv_penalized_min (hp a) (w a) hlam
      apply le_antisymm
      · refine iSup₂_le fun q_s hq_Y ↦ EReal.coe_le_coe_iff.mpr ?_
        have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (hmin_a a).1 (q_s a) (hq_Y a)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; dsimp only [L, phi]; linarith
      · choose q_opt hq_opt_prob hq_opt_eq using fun a ↦ (hmin_a a).2
        refine le_iSup₂_of_le q_opt hq_opt_prob (EReal.coe_le_coe_iff.mpr ?_)
        have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ hq_opt_eq a
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; dsimp only [L, phi]; linarith
  have hlhs_ereal : (⨆ q_s ∈ Y, ⨅ lam ∈ X, (L lam q_s : EReal)) = (-primal : ℝ) := by
    apply le_antisymm
    · refine iSup₂_le fun q_s hq_Y ↦ ?_
      by_cases hbud : ∑ a : A, finTvDist (q_s a) (p a) ≤ (Fintype.card A : ℝ) * δ
      · refine (iInf₂_le (0 : ℝ) (le_rfl : (0 : ℝ) ∈ X)).trans (EReal.coe_le_coe_iff.mpr ?_)
        dsimp only [L]; linarith [csInf_le hbdd_U ⟨q_s, ⟨hq_Y, hbud⟩, rfl⟩]
      · push Not at hbud
        let d := (∑ a : A, finTvDist (q_s a) (p a)) - (Fintype.card A : ℝ) * δ
        have hd_pos : 0 < d := sub_pos.mpr hbud
        let lam_c := max ((primal - ∑ a : A, expect (q_s a) (w a)) / d) 0
        refine (iInf₂_le lam_c (le_max_right _ _)).trans (EReal.coe_le_coe_iff.mpr ?_)
        have h1 : (primal - ∑ a : A, expect (q_s a) (w a)) / d * d =
            primal - ∑ a : A, expect (q_s a) (w a) := div_mul_cancel₀ _ hd_pos.ne'
        have hge : primal - (∑ a : A, expect (q_s a) (w a)) ≤ lam_c * d := by
          nlinarith [le_max_left ((primal - ∑ a : A, expect (q_s a) (w a)) / d) 0]
        dsimp only [L, d] at hge ⊢; linarith
    · have hle_all : ∀ q_s ∈ U, ((-(∑ a : A, expect (q_s a) (w a)) : ℝ) : EReal) ≤
          ⨆ q' ∈ Y, ⨅ lam ∈ X, (L lam q' : EReal) := fun q_s hq ↦
        le_iSup₂_of_le q_s hq.1 (le_iInf₂ fun lam (hlam : 0 ≤ lam) ↦ EReal.coe_le_coe_iff.mpr (by
          dsimp only [L]
          linarith [mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hq.2)]))
      by_contra hlt; push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      have hlb : ∀ q_s ∈ U, -r ≤ ∑ a : A, expect (q_s a) (w a) := fun q_s hq ↦ by
        have h1 := EReal.coe_lt_coe_iff.mp ((hle_all q_s hq).trans_lt hr1)
        linarith
      have hpr_ge : -r ≤ primal :=
        le_csInf ⟨_, p, hp_mem, rfl⟩ (by rintro _ ⟨q_s, hq, rfl⟩; exact hlb q_s hq)
      linarith [EReal.coe_lt_coe_iff.mp hr2]
  let M_span := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ spanNorm (w a))
  have hM_span_nn : 0 ≤ M_span := (spanNorm_nonneg _).trans
    (Finset.le_sup' (fun a ↦ spanNorm (w a)) (Finset.mem_univ (Classical.arbitrary A)))
  have hphi_cont : Continuous phi := by
    dsimp only [phi]
    refine (continuous_sum_finset Finset.univ fun a _ ↦ ?_).sub
      (continuous_id.mul continuous_const)
    simp only [expect_def]
    exact continuous_sum_finset Finset.univ fun x _ ↦
      continuous_const.mul (continuous_const.min (continuous_const.add continuous_id))
  obtain ⟨lam_star, hlam_mem_Icc, hlam_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hM_span_nn⟩ hphi_cont.continuousOn
  have hphi_global : ∀ lam ∈ X, phi lam ≤ phi lam_star := fun lam (hlam : 0 ≤ lam) ↦ by
    rcases le_or_gt lam M_span with hle | hgt
    · exact isMaxOn_iff.mp hlam_max lam ⟨hlam, hle⟩
    · refine (?_ : phi lam ≤ phi M_span).trans (isMaxOn_iff.mp hlam_max M_span ⟨hM_span_nn, le_rfl⟩)
      dsimp only [phi]
      have heq_a : ∀ (a : A) (x : S),
          min (w a x) (m_w a + lam) = w a x ∧ min (w a x) (m_w a + M_span) = w a x := fun a x ↦ by
        obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (w a)
        have hsp : w a x - m_w a ≤ M_span := by
          dsimp only [m_w]; rw [hy₀]
          exact (sub_le_spanNorm (w a) x y₀).trans
            (Finset.le_sup' (fun b ↦ spanNorm (w b)) (Finset.mem_univ a))
        exact ⟨min_eq_left (by linarith), min_eq_left (by linarith)⟩
      rw [show (∑ a : A, expect (p a) (fun x ↦ min (w a x) (m_w a + lam))) =
          ∑ a : A, expect (p a) (fun x ↦ min (w a x) (m_w a + M_span)) from
        Finset.sum_congr rfl fun a _ ↦ by
          simp only [expect_def]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [(heq_a a x).1, (heq_a a x).2]]
      nlinarith [mul_pos (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card A : ℝ)) hδ]
  have hprimal_le_phi : primal ≤ phi lam_star := by
    have hrhs_ge : ((-phi lam_star : ℝ) : EReal) ≤ ⨅ lam ∈ X, ⨆ q_s ∈ Y, (L lam q_s : EReal) :=
      le_iInf₂ fun lam hlam ↦
        (EReal.coe_le_coe_iff.mpr (neg_le_neg (hphi_global lam hlam))).trans_eq
          (hinner_Y lam hlam).symm
    rw [← hsion, hlhs_ereal] at hrhs_ge; linarith [EReal.coe_le_coe_iff.mp hrhs_ge]
  let μ_star : A → S → ℝ := fun a x ↦ max (w a x - (m_w a + lam_star)) 0
  have hμ_nn : ∀ a x, 0 ≤ μ_star a x := fun _ _ ↦ le_max_right _ _
  have hw_sub_μ : ∀ a : A, w a - μ_star a = fun x ↦ min (w a x) (m_w a + lam_star) := fun a ↦ by
    ext x; simp only [Pi.sub_apply, μ_star]
    rcases le_or_gt (w a x) (m_w a + lam_star) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_left (by linarith), min_eq_right h.le]; ring
  have hsp_le_lam : ∀ a : A, spanNorm (w a - μ_star a) ≤ lam_star := fun a ↦ by
    rw [hw_sub_μ a, spanNorm_le_iff]; intro x y
    linarith [min_le_right (w a x) (m_w a + lam_star),
      le_min (Finset.inf'_le (w a) (Finset.mem_univ y))
        (by linarith [hlam_mem_Icc.1] : m_w a ≤ m_w a + lam_star)]
  have hsp_le_w : ∀ a : A, spanNorm (w a - μ_star a) ≤ spanNorm (w a) := fun a ↦ by
    rw [hw_sub_μ a, spanNorm_le_iff]; intro x y
    have hx := (min_le_left (w a x) (m_w a + lam_star)).trans
      (Finset.le_sup' (w a) (Finset.mem_univ x))
    have hy : m_w a ≤ min (w a y) (m_w a + lam_star) :=
      le_min (Finset.inf'_le (w a) (Finset.mem_univ y)) (by linarith [hlam_mem_Icc.1])
    rw [spanNorm_def]; dsimp only [m_w] at hy; linarith
  have hphi_le_dual : phi lam_star ≤ dualObj μ_star := by
    dsimp only [phi, dualObj]; simp_rw [hw_sub_μ]
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ spanNorm (fun x ↦ min (w a x) (m_w a + lam_star))) ≤ lam_star :=
      Finset.sup'_le _ _ fun a _ ↦ by simpa [hw_sub_μ a] using hsp_le_lam a
    nlinarith [mul_pos (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card A : ℝ)) hδ]
  have heq_att : dualObj μ_star = primal := le_antisymm
    (le_csInf ⟨_, p, hp_mem, rfl⟩ (by rintro _ ⟨q_s, hq, rfl⟩; exact hweak μ_star hμ_nn q_s hq))
    (hprimal_le_phi.trans hphi_le_dual)
  refine ⟨le_antisymm (heq_att ▸ le_csSup hbdd_D ⟨μ_star, Set.mem_ofPred.mpr hμ_nn, rfl⟩) ?_,
    μ_star, hμ_nn, hsp_le_w, heq_att⟩
  refine csSup_le ⟨dualObj 0, 0, Set.mem_ofPred.mpr fun _ _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact le_csInf ⟨_, p, hp_mem, rfl⟩ (by rintro _ ⟨q_s, hq, rfl⟩; exact hweak μ hμ q_s hq)

private lemma tv_unit_image_eq [Fintype S] (p z : S → ℝ) (δ : ℝ) :
    ((fun q_s : Unit → S → ℝ ↦ ∑ a : Unit, expect (q_s a) z) ''
      {q_s | (∀ a : Unit, IsProbDist (q_s a)) ∧
        ∑ a : Unit, finTvDist (q_s a) p ≤ (Fintype.card Unit : ℝ) * δ}) =
      (fun q : S → ℝ ↦ expect q z) '' tvLocalSet p δ := by
  ext y; constructor
  · rintro ⟨q_s, ⟨h1, h2⟩, rfl⟩
    simp only [Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one,
      one_mul] at h2 ⊢
    exact ⟨q_s (), mem_tvLocalSet_iff.mpr ⟨h1 (), h2⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := mem_tvLocalSet_iff.mp hq
    exact ⟨fun _ ↦ q, ⟨fun _ ↦ hq1, by simpa using hq2⟩, by simp⟩

/-- Local total-variation worst-case expectation duality for `δ > 0`. -/
theorem tvLocalSet_dual [Fintype S] [Nonempty S] {δ : ℝ} (hδ : 0 < δ)
    {p : S → ℝ} (hp : IsProbDist p) (z : S → ℝ) :
    sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p δ) =
      sSup ((fun μ : S → ℝ ↦ expect p (z - μ) - δ * spanNorm (z - μ)) ''
        {μ : S → ℝ | ∀ x, 0 ≤ μ x}) := by
  have hunit := (s_rec_tv_dual_core (A := Unit) hδ (fun _ ↦ hp) (fun _ ↦ z)).1
  have himg_r : ((fun μ : Unit → S → ℝ ↦ (∑ a : Unit, expect p (z - μ a)) -
      (Fintype.card Unit : ℝ) * δ * Finset.univ.sup' Finset.univ_nonempty
        (fun a : Unit ↦ spanNorm (z - μ a))) '' {μ : Unit → S → ℝ | ∀ a x, 0 ≤ μ a x}) =
      ((fun μ : S → ℝ ↦ expect p (z - μ) - δ * spanNorm (z - μ)) ''
        {μ : S → ℝ | ∀ x, 0 ≤ μ x}) := by
    ext y; constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one,
        one_mul, Finset.sup'_singleton]
      exact ⟨μ (), hμ (), rfl⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨fun _ ↦ μ, fun _ ↦ hμ, by simp⟩
  rw [← tv_unit_image_eq p z δ, hunit, himg_r]

/-- Attainment of the local TV dual supremum by a nonnegative vector `μ ≥ 0` that also does not
increase span (`spanNorm (z - μ) ≤ spanNorm z`). -/
theorem exists_tvLocalSet_dual_attained [Fintype S] [Nonempty S] {δ : ℝ} (hδ : 0 < δ)
    {p : S → ℝ} (hp : IsProbDist p) (z : S → ℝ) :
    ∃ μ : S → ℝ, (∀ x, 0 ≤ μ x) ∧ spanNorm (z - μ) ≤ spanNorm z ∧
      expect p (z - μ) - δ * spanNorm (z - μ) =
        sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p δ) := by
  obtain ⟨μ_u, hμ_nn, hμ_sp, hμ_eq⟩ :=
    (s_rec_tv_dual_core (A := Unit) hδ (fun _ ↦ hp) (fun _ ↦ z)).2
  refine ⟨μ_u (), hμ_nn (), hμ_sp (), ?_⟩
  rw [← tv_unit_image_eq p z δ, ← hμ_eq]
  simp

/-- SA-rectangular total-variation fixed-policy Bellman duality on `saPolicyBellmanOp`
(Lemma `\ref{lem:sa-rec-tv-dual}`). -/
theorem saPolicyBellmanOp_tvLocalSet_dual [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ)
    (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    saPolicyBellmanOp (fun s' a ↦ tvLocalSet (P s' a) δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun μ : S → ℝ ↦
        expect (P s a) (stagePayoff r γ v s a - μ) -
          δ * spanNorm (stagePayoff r γ v s a - μ)) '' {μ : S → ℝ | ∀ x, 0 ≤ μ x}) := by
  rw [saPolicyBellmanOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [tvLocalSet_dual hδ (isTransitionKernel_iff.mp hP s a)]

/-- **Lemma 9**: SA-rectangular total-variation fixed-policy
Bellman dual representation (`NotationsAndDualForms.tex`, lines 257–267). -/
theorem lem_sa_rec_tv_dual [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (tvSASet P δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun μ : S → ℝ ↦
        expect (P s a) (stagePayoff r γ v s a - μ) -
          δ * spanNorm (stagePayoff r γ v s a - μ)) '' {μ : S → ℝ | ∀ x, 0 ≤ μ x}) := by
  rw [tvSASet_eq_saLift, sPolicyBellmanOp_saLift
    (fun s' a ↦ ⟨P s' a, center_mem_tvLocalSet (isTransitionKernel_iff.mp hP s' a) hδ.le⟩)
    (fun _ _ _ hq ↦ (mem_tvLocalSet_iff.mp hq).1) r γ hπ v]
  exact saPolicyBellmanOp_tvLocalSet_dual hP hδ r γ π v s

private lemma tvSSet_image_eq [Fintype S] [Fintype A] (P r : S → A → S → ℝ) (δ γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    ((fun q_s : A → S → ℝ ↦
      ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) '' tvSSet P δ s) =
      ((fun q_s : A → S → ℝ ↦
        ∑ a : A, expect (q_s a) (fun x ↦ π s a * stagePayoff r γ v s a x)) ''
      {q_s | (∀ a, IsProbDist (q_s a)) ∧
        ∑ a : A, finTvDist (q_s a) (P s a) ≤ (Fintype.card A : ℝ) * δ}) := by
  ext y; simp only [Set.mem_image, mem_tvSSet_iff, Set.mem_ofPred]
  refine exists_congr fun q_s ↦ and_congr_right fun _ ↦ ?_
  rw [show (∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) =
    ∑ a : A, expect (q_s a) (fun x ↦ π s a * stagePayoff r γ v s a x) from
    Finset.sum_congr rfl fun a _ ↦ (expect_smul (q_s a) (π s a) (stagePayoff r γ v s a)).symm]

/-- **Lemma 10**: S-rectangular total-variation fixed-policy Bellman
dual representation (`NotationsAndDualForms.tex`, lines 271–282 and 347–456). -/
theorem lem_s_rec_tv_dual [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (_hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (tvSSet P δ) r γ π v s =
      sSup ((fun μ : A → S → ℝ ↦
        (∑ a : A, expect (P s a) (fun x ↦ π s a * stagePayoff r γ v s a x - μ a x)) -
          (Fintype.card A : ℝ) * δ * Finset.univ.sup' Finset.univ_nonempty
            (fun a ↦ spanNorm (fun x ↦ π s a * stagePayoff r γ v s a x - μ a x))) ''
        {μ : A → S → ℝ | ∀ a x, 0 ≤ μ a x}) := by
  rw [sPolicyBellmanOp_apply, tvSSet_image_eq]
  exact (s_rec_tv_dual_core hδ (fun a ↦ isTransitionKernel_iff.mp hP s a)
    (fun a x ↦ π s a * stagePayoff r γ v s a x)).1

/-- Attainment of the S-rectangular TV dual supremum in Lemma `\ref{lem:s-rec-tv-dual}` by a
nonnegative family `μ ≥ 0` satisfying actionwise span contraction. -/
theorem exists_s_rec_tv_dual_attained [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 < δ)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (_hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    ∃ μ : A → S → ℝ, (∀ a x, 0 ≤ μ a x) ∧
      (∀ a, spanNorm (fun x ↦ π s a * stagePayoff r γ v s a x - μ a x) ≤
        spanNorm (fun x ↦ π s a * stagePayoff r γ v s a x)) ∧
      (∑ a : A, expect (P s a) (fun x ↦ π s a * stagePayoff r γ v s a x - μ a x)) -
        (Fintype.card A : ℝ) * δ * Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ spanNorm (fun x ↦ π s a * stagePayoff r γ v s a x - μ a x)) =
        sPolicyBellmanOp (tvSSet P δ) r γ π v s := by
  obtain ⟨μ, hμ_nn, hμ_sp, hμ_eq⟩ :=
    (s_rec_tv_dual_core hδ (fun a ↦ isTransitionKernel_iff.mp hP s a)
      (fun a x ↦ π s a * stagePayoff r γ v s a x)).2
  exact ⟨μ, hμ_nn, hμ_sp, by rw [sPolicyBellmanOp_apply, tvSSet_image_eq]; exact hμ_eq⟩

end DualTV

/-! ### 3. Lemmas 11 and 12 + Remark: SA- and S-Rectangular Wasserstein Dual Forms -/

section DualWasserstein

variable {S A : Type*}

private lemma exists_coupling_wassersteinDist_rpow_eq [Fintype S] [PseudoMetricSpace S]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {q p : S → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    (∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧
      wassersteinDist ℓ q p ^ ℓ = ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ y x) ∧
    ∀ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ →
      wassersteinDist ℓ q p ^ ℓ ≤ ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ y x := by
  have hℓ_pos : 0 < ℓ := by linarith
  let C : Set (S → S → ℝ) := {ξ | IsDiscreteCoupling q p ξ}
  have hC_ne : C.Nonempty := ⟨fun y x ↦ q y * p x,
    isDiscreteCoupling_mul ((isWeightVec_iff q).mpr (isProbDist_iff.mp hq))
      ((isWeightVec_iff p).mpr (isProbDist_iff.mp hp))⟩
  let cost : (S → S → ℝ) → ℝ := fun ξ ↦ ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ y x
  have hcost_cont : Continuous cost :=
    continuous_sum_finset Finset.univ fun y _ ↦ continuous_sum_finset Finset.univ fun x _ ↦
      continuous_const.mul ((continuous_apply x).comp
        (continuous_apply y : Continuous fun ξ : S → S → ℝ ↦ ξ y))
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
    (isCompact_setOf_isDiscreteCoupling q p).exists_isMinOn hC_ne hcost_cont.continuousOn
  have hcost_nn : ∀ ξ ∈ C, 0 ≤ cost ξ := fun ξ hξ ↦
    Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg y x)
  have hsInf_eq : sInf {c : ℝ | ∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧ c = cost ξ} =
      cost ξ₀ := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨ξ, hξ, rfl⟩; exact hcost_nn ξ hξ⟩ ⟨ξ₀, hξ₀_mem, rfl⟩)
    (le_csInf ⟨cost ξ₀, ξ₀, hξ₀_mem, rfl⟩ fun _ ⟨ξ, hξ, hc⟩ ↦ hc ▸ isMinOn_iff.mp hξ₀_min ξ hξ)
  have hw_rpow : wassersteinDist ℓ q p ^ ℓ = cost ξ₀ := by
    rw [wassersteinDist_def]
    change (sInf {c : ℝ | ∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧ c = cost ξ} ^ (1 / ℓ)) ^ ℓ =
      cost ξ₀
    rw [hsInf_eq, ← Real.rpow_mul (hcost_nn ξ₀ hξ₀_mem), one_div_mul_cancel hℓ_pos.ne',
      Real.rpow_one]
  exact ⟨⟨ξ₀, hξ₀_mem, hw_rpow⟩, fun ξ hξ ↦ hw_rpow ▸ isMinOn_iff.mp hξ₀_min ξ hξ⟩

private lemma s_rec_wasserstein_dual_core [Fintype S] [PseudoMetricSpace S]
    [Fintype A] [Nonempty A] {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 < δ)
    {p : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (w : A → S → ℝ) :
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) ''
      {q_s | (∀ a, IsProbDist (q_s a)) ∧
        ∑ a : A, wassersteinDist ℓ (q_s a) (p a) ^ ℓ ≤ (Fintype.card A : ℝ) * δ ^ ℓ}) =
      sSup ((fun lam : ℝ ↦ -lam * (Fintype.card A : ℝ) * δ ^ ℓ +
        ∑ a : A, expect (p a)
          (fun x ↦ sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ))) ''
        {lam : ℝ | 0 ≤ lam}) := by
  classical
  have hS_ne : Nonempty S := (hp (Classical.arbitrary A)).nonempty
  let U : Set (A → S → ℝ) := {q_s | (∀ a, IsProbDist (q_s a)) ∧
    ∑ a : A, wassersteinDist ℓ (q_s a) (p a) ^ ℓ ≤ (Fintype.card A : ℝ) * δ ^ ℓ}
  let D : ℝ → ℝ := fun lam ↦ -lam * (Fintype.card A : ℝ) * δ ^ ℓ +
    ∑ a : A, expect (p a) (fun x ↦ sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ))
  have hp_mem : p ∈ U := ⟨hp, by
    rw [Finset.sum_eq_zero fun a _ ↦ by
      rw [wassersteinDist_self hℓ (hp a), Real.zero_rpow (by linarith)]]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hδ.le _)⟩
  let Y : Set (A → S → S → ℝ) :=
    {ξ | (∀ a y x, 0 ≤ ξ a y x) ∧ ∀ a x, ∑ y : S, ξ a y x = p a x}
  let ξ_diag : A → S → S → ℝ := fun a y x ↦ if y = x then p a x else 0
  have hξ_diag_nn : ∀ a y x, 0 ≤ ξ_diag a y x := fun a y x ↦ by
    dsimp only [ξ_diag]; split_ifs
    · exact (hp a).nonneg x
    · exact le_rfl
  have hξ_diag_mem : ξ_diag ∈ Y := ⟨hξ_diag_nn, fun a x ↦ by simp [ξ_diag]⟩
  have hweak : ∀ lam ≥ (0 : ℝ), ∀ q_s ∈ U, D lam ≤ ∑ a : A, expect (q_s a) (w a) := by
    intro lam hlam q_s hq
    choose ξ hξ_coup hξ_eq using fun a ↦
      (exists_coupling_wassersteinDist_rpow_eq hℓ (hq.1 a) (hp a)).1
    have ha_le : ∀ a : A, -lam * wassersteinDist ℓ (q_s a) (p a) ^ ℓ +
        expect (p a) (fun x ↦ sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ)) ≤
        expect (q_s a) (w a) := fun a ↦ by
      rw [hξ_eq a, expect_def, expect_def]
      have hq_eq : (∑ y : S, q_s a y * w a y) = ∑ x : S, ∑ y : S, ξ a y x * w a y := by
        simp_rw [← (hξ_coup a).sum_snd, Finset.sum_mul]; exact Finset.sum_comm
      have hp_eq : (∑ x : S, p a x *
          sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ)) =
          ∑ x : S, ∑ y : S, ξ a y x *
            sInf ((fun y' : S ↦ w a y' + lam * dist x y' ^ ℓ) '' Set.univ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, (hξ_coup a).sum_fst x]
      have hcost_eq : -lam * (∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ a y x) =
          -∑ x : S, ∑ y : S, ξ a y x * (lam * dist x y ^ ℓ) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [dist_comm]; ring
      rw [hq_eq, hp_eq, hcost_eq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hinf_le : sInf ((fun y' : S ↦ w a y' + lam * dist x y' ^ ℓ) '' Set.univ) ≤
          w a y + lam * dist x y ^ ℓ :=
        csInf_le (Set.toFinite _).bddBelow ⟨y, Set.mem_univ y, rfl⟩
      nlinarith [(hξ_coup a).nonneg y x]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ha_le a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; dsimp only [D]; nlinarith [hq.2]
  have hbdd_U : BddBelow ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) '' U) :=
    ⟨D 0, by rintro _ ⟨q_s, hq, rfl⟩; exact hweak 0 le_rfl q_s hq⟩
  have hbdd_D : BddAbove (D '' {lam : ℝ | 0 ≤ lam}) :=
    ⟨∑ a : A, expect (p a) (w a), by rintro _ ⟨lam, hlam, rfl⟩; exact hweak lam hlam p hp_mem⟩
  apply le_antisymm
  · let X : Set ℝ := Set.Ici 0
    have hcoord : ∀ (a : A) (y x : S), Continuous (fun ξ : A → S → S → ℝ ↦ ξ a y x) :=
      fun a y x ↦ (continuous_apply x).comp
        ((continuous_apply y).comp (continuous_apply a : Continuous fun ξ : A → S → S → ℝ ↦ ξ a))
    have hY_conv : Convex ℝ Y := fun ξ1 h1 ξ2 h2 u v hu hv huv ↦
      ⟨fun a y x ↦ add_nonneg (mul_nonneg hu (h1.1 a y x)) (mul_nonneg hv (h2.1 a y x)),
        fun a x ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.2 a x, h2.2 a x]
          linear_combination p a x * huv⟩
    have hY_comp : IsCompact Y := by
      have hclosed : IsClosed Y := by
        rw [show Y = (⋂ a : A, ⋂ y : S, ⋂ x : S, {ξ : A → S → S → ℝ | 0 ≤ ξ a y x}) ∩
            ⋂ a : A, ⋂ x : S, {ξ : A → S → S → ℝ | ∑ y : S, ξ a y x = p a x} by ext ξ; simp [Y]]
        exact (isClosed_iInter fun a ↦ isClosed_iInter fun y ↦ isClosed_iInter fun x ↦
          isClosed_le continuous_const (hcoord a y x)).inter
          (isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_eq
            (continuous_sum_finset Finset.univ fun y _ ↦ hcoord a y x) continuous_const)
      refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hclosed
        fun ξ hξ a _ y _ x _ ↦ ⟨hξ.1 a y x, ?_⟩
      exact (Finset.single_le_sum (fun y' _ ↦ hξ.1 a y' x) (Finset.mem_univ y)).trans
        ((hξ.2 a x).trans_le ((hp a).le_one x))
    let L : ℝ → (A → S → S → ℝ) → ℝ := fun lam ξ ↦
      -((∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y) +
        lam * ((∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ a y x) -
          (Fintype.card A : ℝ) * δ ^ ℓ))
    have hcont_x : ∀ ξ ∈ Y, ContinuousOn (fun lam ↦ L lam ξ) X := fun _ _ ↦ by
      dsimp only [L]; fun_prop
    have hconv_x : ∀ ξ ∈ Y, ConvexOn ℝ X (fun lam ↦ L lam ξ) := fun ξ _ ↦
      ⟨convex_Ici 0, fun _ _ _ _ u v _ _ huv ↦ by
        dsimp only [L]; simp only [smul_eq_mul]
        linarith [show u * (-∑ a, ∑ y, ∑ x, ξ a y x * w a y) +
          v * (-∑ a, ∑ y, ∑ x, ξ a y x * w a y) = -∑ a, ∑ y, ∑ x, ξ a y x * w a y by
            linear_combination -(∑ a, ∑ y, ∑ x, ξ a y x * w a y) * huv]⟩
    have hcont_y : ∀ lam ∈ X, ContinuousOn (fun ξ ↦ L lam ξ) Y := fun _ _ ↦ by
      dsimp only [L]
      refine Continuous.continuousOn (Continuous.neg (Continuous.add ?_
        (continuous_const.mul (Continuous.sub ?_ continuous_const))))
      · exact continuous_sum_finset Finset.univ fun a _ ↦
          continuous_sum_finset Finset.univ fun y _ ↦
            continuous_sum_finset Finset.univ fun x _ ↦ (hcoord a y x).mul continuous_const
      · exact continuous_sum_finset Finset.univ fun a _ ↦
          continuous_sum_finset Finset.univ fun y _ ↦
            continuous_sum_finset Finset.univ fun x _ ↦ continuous_const.mul (hcoord a y x)
    have hconc_y : ∀ lam ∈ X, ConcaveOn ℝ Y (fun ξ ↦ L lam ξ) := fun lam _ ↦
      ⟨hY_conv, fun ξ1 _ ξ2 _ u v _ _ huv ↦ by
        dsimp only [L]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ a : A, ∑ y : S, ∑ x : S, (u * ξ1 a y x + v * ξ2 a y x) * w a y =
            u * (∑ a : A, ∑ y : S, ∑ x : S, ξ1 a y x * w a y) +
            v * (∑ a : A, ∑ y : S, ∑ x : S, ξ2 a y x * w a y) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2 : ∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * (u * ξ1 a y x + v * ξ2 a y x) =
            u * (∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ1 a y x) +
            v * (∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ2 a y x) := by
          simp_rw [show ∀ a y x, dist y x ^ ℓ * (u * ξ1 a y x + v * ξ2 a y x) =
            u * (dist y x ^ ℓ * ξ1 a y x) + v * (dist y x ^ ℓ * ξ2 a y x) from fun _ _ _ ↦ by ring,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1, h2]
        exact le_of_eq (by linear_combination lam * ((Fintype.card A : ℝ) * δ ^ ℓ) * huv)⟩
    have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      ⟨ξ_diag, hξ_diag_mem⟩ hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y
    have hinner : ∀ lam ∈ X, (⨆ ξ ∈ Y, (L lam ξ : EReal)) = (-D lam : ℝ) := fun lam _ ↦ by
      have hrew : ∀ ξ : A → S → S → ℝ, -L lam ξ = -lam * (Fintype.card A : ℝ) * δ ^ ℓ +
          ∑ a : A, ∑ x : S, ∑ y : S, ξ a y x * (w a y + lam * dist x y ^ ℓ) := fun ξ ↦ by
        dsimp only [L]
        have hc1 : (∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y) =
            ∑ a : A, ∑ x : S, ∑ y : S, ξ a y x * w a y :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        have hc2 : lam * (∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ a y x) =
            ∑ a : A, ∑ x : S, ∑ y : S, ξ a y x * (lam * dist x y ^ ℓ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [dist_comm]; ring
        have hadd : (∑ a : A, ∑ x : S, ∑ y : S, ξ a y x * w a y) +
            (∑ a : A, ∑ x : S, ∑ y : S, ξ a y x * (lam * dist x y ^ ℓ)) =
            ∑ a : A, ∑ x : S, ∑ y : S, ξ a y x * (w a y + lam * dist x y ^ ℓ) := by
          simp_rw [← Finset.sum_add_distrib, mul_add]
        linarith
      apply le_antisymm
      · refine iSup₂_le fun ξ hξ ↦ EReal.coe_le_coe_iff.mpr ?_
        have hge : D lam ≤ -L lam ξ := by
          rw [hrew ξ]; dsimp only [D]
          refine add_le_add_right (Finset.sum_le_sum fun a _ ↦ ?_) _
          rw [expect_def]; refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← hξ.2 a x, Finset.sum_mul]
          exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (csInf_le (Set.toFinite _).bddBelow ⟨y, Set.mem_univ y, rfl⟩) (hξ.1 a y x)
        linarith
      · have hex_y : ∀ (a : A) (x : S), ∃ y_star : S,
            w a y_star + lam * dist x y_star ^ ℓ =
              sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ) := fun a x ↦ by
          obtain ⟨y_star, -, hy_eq⟩ := (Set.toFinite
            ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ)).isCompact.sInf_mem
            ⟨_, Classical.arbitrary S, Set.mem_univ _, rfl⟩
          exact ⟨y_star, hy_eq⟩
        choose y_opt hy_opt using hex_y
        let ξ_opt : A → S → S → ℝ := fun a y x ↦ if y = y_opt a x then p a x else 0
        have hξ_opt_nn : ∀ a y x, 0 ≤ ξ_opt a y x := fun a y x ↦ by
          dsimp only [ξ_opt]; split_ifs
          · exact (hp a).nonneg x
          · exact le_rfl
        refine le_iSup₂_of_le ξ_opt ⟨hξ_opt_nn, fun a x ↦ by simp [ξ_opt]⟩
          (EReal.coe_le_coe_iff.mpr ?_)
        have heq_opt : -L lam ξ_opt = D lam := by
          rw [hrew ξ_opt]; dsimp only [D]; congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [expect_def]; exact Finset.sum_congr rfl fun x _ ↦ by simp [ξ_opt, hy_opt a x]
        linarith
    set primal := sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, expect (q_s a) (w a)) '' U)
    have hlhs_le : (⨆ ξ ∈ Y, ⨅ lam ∈ X, (L lam ξ : EReal)) ≤ (-primal : ℝ) := by
      refine iSup₂_le fun ξ hξ ↦ ?_
      by_cases hbud : ∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ a y x ≤
          (Fintype.card A : ℝ) * δ ^ ℓ
      · let q_ξ : A → S → ℝ := fun a y ↦ ∑ x : S, ξ a y x
        have hq_ξ_coup : ∀ a : A, IsDiscreteCoupling (q_ξ a) (p a) (ξ a) :=
          fun a ↦ ⟨hξ.1 a, fun _ ↦ rfl, hξ.2 a⟩
        have hq_ξ_prob : ∀ a : A, IsProbDist (q_ξ a) := fun a ↦ isProbDist_iff.mpr
          ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ hξ.1 a y x, by
            dsimp only [q_ξ]; rw [Finset.sum_comm]; simp_rw [hξ.2 a, (hp a).sum_eq_one]⟩
        have hq_ξ_mem : q_ξ ∈ U := ⟨hq_ξ_prob, (Finset.sum_le_sum fun a _ ↦
          (exists_coupling_wassersteinDist_rpow_eq hℓ (hq_ξ_prob a) (hp a)).2 (ξ a)
            (hq_ξ_coup a)).trans hbud⟩
        have heq_w : (∑ a : A, expect (q_ξ a) (w a)) =
            ∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [expect_def]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        refine (iInf₂_le (0 : ℝ) (le_rfl : (0 : ℝ) ∈ X)).trans (EReal.coe_le_coe_iff.mpr ?_)
        have hle_pr : primal ≤ ∑ a : A, expect (q_ξ a) (w a) :=
          csInf_le hbdd_U ⟨q_ξ, hq_ξ_mem, rfl⟩
        dsimp only [L]; linarith [heq_w, hle_pr]
      · push Not at hbud
        let d := (∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * ξ a y x) -
          (Fintype.card A : ℝ) * δ ^ ℓ
        have hd_pos : 0 < d := sub_pos.mpr hbud
        let lam_c := max ((primal - ∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y) / d) 0
        refine (iInf₂_le lam_c (le_max_right _ _)).trans (EReal.coe_le_coe_iff.mpr ?_)
        have h1 : (primal - ∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y) / d * d =
            primal - ∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y := div_mul_cancel₀ _ hd_pos.ne'
        have hge : primal - (∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y) ≤ lam_c * d := by
          nlinarith [le_max_left ((primal - ∑ a : A, ∑ y : S, ∑ x : S, ξ a y x * w a y) / d) 0]
        dsimp only [L, d] at hge ⊢; linarith
    have hrhs_ge : ((-sSup (D '' {lam : ℝ | 0 ≤ lam}) : ℝ) : EReal) ≤
        ⨅ lam ∈ X, ⨆ ξ ∈ Y, (L lam ξ : EReal) :=
      le_iInf₂ fun lam (hlam : 0 ≤ lam) ↦
        (EReal.coe_le_coe_iff.mpr (neg_le_neg (le_csSup hbdd_D
          ⟨lam, Set.mem_ofPred.mpr hlam, rfl⟩))).trans_eq (hinner lam hlam).symm
    linarith [EReal.coe_le_coe_iff.mp (hrhs_ge.trans (hsion.symm.le.trans hlhs_le))]
  · refine csSup_le ⟨D 0, 0, Set.mem_ofPred.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨lam, hlam : 0 ≤ lam, rfl⟩
    exact le_csInf ⟨_, p, hp_mem, rfl⟩ (by rintro _ ⟨q_s, hq, rfl⟩; exact hweak lam hlam q_s hq)

/-- Local `ℓ`-Wasserstein worst-case expectation duality for `ℓ ≥ 1` and `δ > 0`. -/
theorem wassersteinLocalSet_dual [Fintype S] [PseudoMetricSpace S]
    {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 < δ) {p : S → ℝ} (hp : IsProbDist p) (z : S → ℝ) :
    sInf ((fun q : S → ℝ ↦ expect q z) '' wassersteinLocalSet ℓ p δ) =
      sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ +
        expect p (fun x ↦ sInf ((fun y : S ↦ z y + lam * dist x y ^ ℓ) '' Set.univ))) ''
        {lam : ℝ | 0 ≤ lam}) := by
  have hℓ_pos : 0 < ℓ := by linarith
  have hunit := s_rec_wasserstein_dual_core (A := Unit) hℓ hδ (fun _ ↦ hp) (fun _ ↦ z)
  have hw_nn : ∀ q : S → ℝ, 0 ≤ wassersteinDist ℓ q p := fun q ↦ by
    rw [wassersteinDist_def]
    refine Real.rpow_nonneg (Real.sInf_nonneg ?_) _
    rintro _ ⟨ξ, hξ, rfl⟩
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)
  have hrpow_iff : ∀ q : S → ℝ, wassersteinDist ℓ q p ^ ℓ ≤ δ ^ ℓ ↔
      wassersteinDist ℓ q p ≤ δ := fun q ↦
    ⟨fun h ↦ by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hw_nn q) _) h (by positivity : 0 ≤ 1 / ℓ)
      rwa [← Real.rpow_mul (hw_nn q), ← Real.rpow_mul hδ.le, mul_one_div_cancel hℓ_pos.ne',
        Real.rpow_one, Real.rpow_one] at h1,
    fun h ↦ Real.rpow_le_rpow (hw_nn q) h hℓ_pos.le⟩
  have himg_l : ((fun q_s : Unit → S → ℝ ↦ ∑ a : Unit, expect (q_s a) z) ''
      {q_s | (∀ a : Unit, IsProbDist (q_s a)) ∧
        ∑ a : Unit, wassersteinDist ℓ (q_s a) p ^ ℓ ≤ (Fintype.card Unit : ℝ) * δ ^ ℓ}) =
      (fun q : S → ℝ ↦ expect q z) '' wassersteinLocalSet ℓ p δ := by
    ext y; constructor
    · rintro ⟨q_s, ⟨h1, h2⟩, rfl⟩
      simp only [Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one,
        one_mul, hrpow_iff] at h2 ⊢
      exact ⟨q_s (), mem_wassersteinLocalSet_iff.mpr ⟨h1 (), h2⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq1, hq2⟩ := mem_wassersteinLocalSet_iff.mp hq
      exact ⟨fun _ ↦ q, ⟨fun _ ↦ hq1, by simpa [hrpow_iff] using hq2⟩, by simp⟩
  rw [← himg_l, hunit]; simp

/-- SA-rectangular `ℓ`-Wasserstein fixed-policy Bellman duality on `saPolicyBellmanOp`
(Lemma `\ref{lem:sa-rec-wasserstein-dual}`). -/
theorem saPolicyBellmanOp_wassersteinLocalSet_dual [Fintype S] [PseudoMetricSpace S] [Fintype A]
    {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 < δ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    saPolicyBellmanOp (fun s' a ↦ wassersteinLocalSet ℓ (P s' a) δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ +
        expect (P s a) (fun x ↦
          sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) '' Set.univ))) ''
        {lam : ℝ | 0 ≤ lam}) := by
  rw [saPolicyBellmanOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [wassersteinLocalSet_dual hℓ hδ (isTransitionKernel_iff.mp hP s a)]

/-- **Lemma 11**: SA-rectangular `ℓ`-Wasserstein
fixed-policy Bellman dual representation (`NotationsAndDualForms.tex`, lines 286–295). -/
theorem lem_sa_rec_wasserstein_dual [Fintype S] [PseudoMetricSpace S] [Fintype A]
    {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 < δ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (wassersteinSASet ℓ P δ) r γ π v s =
      ∑ a : A, π s a * sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ +
        expect (P s a) (fun x ↦
          sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) '' Set.univ))) ''
        {lam : ℝ | 0 ≤ lam}) := by
  rw [wassersteinSASet_eq_saLift, sPolicyBellmanOp_saLift
    (fun s' a ↦ ⟨P s' a,
      center_mem_wassersteinLocalSet hℓ (isTransitionKernel_iff.mp hP s' a) hδ.le⟩)
    (fun _ _ _ hq ↦ (mem_wassersteinLocalSet_iff.mp hq).1) r γ hπ v]
  exact saPolicyBellmanOp_wassersteinLocalSet_dual hℓ hδ hP r γ π v s

/-- **Lemma 12**: S-rectangular `ℓ`-Wasserstein
fixed-policy Bellman dual representation (`NotationsAndDualForms.tex`, lines 299–309 and
458–549). -/
theorem lem_s_rec_wasserstein_dual [Fintype S] [PseudoMetricSpace S] [Fintype A] [Nonempty A]
    {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 < δ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (_hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (wassersteinSSet ℓ P δ) r γ π v s =
      sSup ((fun lam : ℝ ↦ -lam * (Fintype.card A : ℝ) * δ ^ ℓ +
        ∑ a : A, expect (P s a) (fun x ↦
          sInf ((fun y : S ↦ π s a * stagePayoff r γ v s a y + lam * dist x y ^ ℓ) ''
            Set.univ))) '' {lam : ℝ | 0 ≤ lam}) := by
  rw [sPolicyBellmanOp_apply]
  have himg : ((fun q_s : A → S → ℝ ↦
      ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) '' wassersteinSSet ℓ P δ s) =
      ((fun q_s : A → S → ℝ ↦
        ∑ a : A, expect (q_s a) (fun x ↦ π s a * stagePayoff r γ v s a x)) ''
      {q_s | (∀ a, IsProbDist (q_s a)) ∧
        ∑ a : A, wassersteinDist ℓ (q_s a) (P s a) ^ ℓ ≤ (Fintype.card A : ℝ) * δ ^ ℓ}) := by
    ext y; simp only [Set.mem_image, mem_wassersteinSSet_iff, Set.mem_ofPred]
    refine exists_congr fun q_s ↦ and_congr_right fun _ ↦ ?_
    rw [show (∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) =
      ∑ a : A, expect (q_s a) (fun x ↦ π s a * stagePayoff r γ v s a x) from
      Finset.sum_congr rfl fun a _ ↦ (expect_smul (q_s a) (π s a) (stagePayoff r γ v s a)).symm]
  rw [himg]
  exact s_rec_wasserstein_dual_core hℓ hδ (fun a ↦ isTransitionKernel_iff.mp hP s a)
    (fun a x ↦ π s a * stagePayoff r γ v s a x)

/-- Product-space distribution `p̄_s(a, x) := |A|⁻¹ p_{s,a}(x)` on `A × S` with uniform action
marginal (`NotationsAndDualForms.tex`, lines 474–475 and 558–560). -/
def prodActionDist [Fintype A] (p_s : A → S → ℝ) (ax : A × S) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * p_s ax.1 ax.2

lemma prodActionDist_def [Fintype A] (p_s : A → S → ℝ) (ax : A × S) :
    prodActionDist p_s ax = (Fintype.card A : ℝ)⁻¹ * p_s ax.1 ax.2 :=
  rfl

@[simp]
lemma prodActionDist_apply [Fintype A] (p_s : A → S → ℝ) (a : A) (x : S) :
    prodActionDist p_s (a, x) = (Fintype.card A : ℝ)⁻¹ * p_s a x :=
  rfl

/-- Extended-real action-preserving transportation cost on `A × S`: equal to `ρ(x, y)^ℓ` when
`a = b` and `+∞` (`⊤`) when `a ≠ b` (`NotationsAndDualForms.tex`, lines 479–483 and 554–558). -/
def prodTransportCost [PseudoMetricSpace S] (ℓ : ℝ) (u v : A × S) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (u.1 = v.1) (Classical.propDecidable _) (ENNReal.ofReal (dist u.2 v.2 ^ ℓ)) ⊤

lemma prodTransportCost_def [PseudoMetricSpace S] (ℓ : ℝ) (u v : A × S) :
    prodTransportCost ℓ u v =
      @ite ℝ≥0∞ (u.1 = v.1) (Classical.propDecidable _) (ENNReal.ofReal (dist u.2 v.2 ^ ℓ)) ⊤ :=
  rfl

/-- Kantorovich optimal transport cost `K_c(p̄, q̄)` on `A × S` under `prodTransportCost ℓ`
(`NotationsAndDualForms.tex`, lines 486–490 and 560). -/
def prodKantorovichCost [Fintype S] [PseudoMetricSpace S] [Fintype A] (ℓ : ℝ)
    (p_bar q_bar : A × S → ℝ) : ℝ≥0∞ :=
  ⨅ (Ξ : (A × S) → (A × S) → ℝ) (_ : IsDiscreteCoupling p_bar q_bar Ξ),
    ∑ u : A × S, ∑ v : A × S, prodTransportCost ℓ u v * ENNReal.ofReal (Ξ u v)

lemma prodKantorovichCost_def [Fintype S] [PseudoMetricSpace S] [Fintype A] (ℓ : ℝ)
    (p_bar q_bar : A × S → ℝ) :
    prodKantorovichCost ℓ p_bar q_bar =
      ⨅ (Ξ : (A × S) → (A × S) → ℝ) (_ : IsDiscreteCoupling p_bar q_bar Ξ),
        ∑ u : A × S, ∑ v : A × S, prodTransportCost ℓ u v * ENNReal.ofReal (Ξ u v) :=
  rfl

private lemma sum_prodTransportCost_of_diag [Fintype S] [PseudoMetricSpace S] [Fintype A]
    (ℓ : ℝ) {Ξ : (A × S) → (A × S) → ℝ} (hnn : ∀ u v, 0 ≤ Ξ u v)
    (hdiag : ∀ u v : A × S, u.1 ≠ v.1 → Ξ u v = 0) :
    (∑ u : A × S, ∑ v : A × S, prodTransportCost ℓ u v * ENNReal.ofReal (Ξ u v)) =
      ENNReal.ofReal (∑ a : A, ∑ y : S, ∑ x : S, dist y x ^ ℓ * Ξ (a, x) (a, y)) := by
  classical
  rw [Fintype.sum_prod_type]
  have ha : ∀ a : A, (∑ x : S, ∑ v : A × S,
      prodTransportCost ℓ (a, x) v * ENNReal.ofReal (Ξ (a, x) v)) =
      ENNReal.ofReal (∑ y : S, ∑ x : S, dist y x ^ ℓ * Ξ (a, x) (a, y)) := fun a ↦ by
    have hx : ∀ x : S, (∑ v : A × S,
        prodTransportCost ℓ (a, x) v * ENNReal.ofReal (Ξ (a, x) v)) =
        ENNReal.ofReal (∑ y : S, dist y x ^ ℓ * Ξ (a, x) (a, y)) := fun x ↦ by
      rw [Fintype.sum_prod_type]
      have hb : ∀ b : A, (∑ y : S,
          prodTransportCost ℓ (a, x) (b, y) * ENNReal.ofReal (Ξ (a, x) (b, y))) =
          if a = b then ENNReal.ofReal (∑ y : S, dist y x ^ ℓ * Ξ (a, x) (a, y)) else 0 :=
        fun b ↦ by
          by_cases hab : a = b
          · subst hab
            rw [ite_eq_left rfl, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
              mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hnn _ _)]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [prodTransportCost_def, ite_eq_left rfl, dist_comm,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg _)]
          · rw [ite_eq_right hab]
            exact Finset.sum_eq_zero fun y _ ↦ by
              rw [hdiag (a, x) (b, y) hab, ENNReal.ofReal_zero, mul_zero]
      rw [Finset.sum_congr rfl fun b _ ↦ hb b, Finset.sum_ite_eq Finset.univ a,
        ite_eq_left (Finset.mem_univ a)]
    simp_rw [hx]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hnn _ _), Finset.sum_comm]
  simp_rw [ha]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Finset.sum_nonneg fun y _ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hnn _ _)]

/-- **Product-space Kantorovich cost identity (`NotationsAndDualForms.tex`, lines 486–490 and
Remark lines 550–573)**: under uniform action marginals `prodActionDist`, infinite cross-action
cost forces finite-cost couplings to preserve actions and yields
`K_c(p̄_s, q̄_s) = |A|⁻¹ ∑_{a ∈ A} W_ℓ(q_{s,a}, p_{s,a})^ℓ`. -/
theorem prodKantorovichCost_prodActionDist [Fintype S] [PseudoMetricSpace S]
    [Fintype A] [Nonempty A] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {p_s q_s : A → S → ℝ} (hp : ∀ a, IsProbDist (p_s a)) (hq : ∀ a, IsProbDist (q_s a)) :
    prodKantorovichCost ℓ (prodActionDist p_s) (prodActionDist q_s) =
      ENNReal.ofReal ((Fintype.card A : ℝ)⁻¹ *
        ∑ a : A, wassersteinDist ℓ (q_s a) (p_s a) ^ ℓ) := by
  classical
  have hcard_pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [prodKantorovichCost_def]
  apply le_antisymm
  · choose ξ hξ_coup hξ_eq using fun a ↦
      (exists_coupling_wassersteinDist_rpow_eq hℓ (hq a) (hp a)).1
    let Ξ₀ : (A × S) → (A × S) → ℝ := fun u v ↦
      if u.1 = v.1 then (Fintype.card A : ℝ)⁻¹ * ξ u.1 v.2 u.2 else 0
    have hΞ₀_nn : ∀ u v, 0 ≤ Ξ₀ u v := fun u v ↦ by
      dsimp only [Ξ₀]; split_ifs
      · exact mul_nonneg (inv_nonneg.mpr hcard_pos.le) ((hξ_coup u.1).nonneg v.2 u.2)
      · exact le_rfl
    have hΞ₀_coup : IsDiscreteCoupling (prodActionDist p_s) (prodActionDist q_s) Ξ₀ := by
      rw [isDiscreteCoupling_iff]
      refine ⟨hΞ₀_nn, fun ⟨a, x⟩ ↦ ?_, fun ⟨b, y⟩ ↦ ?_⟩
      · rw [Fintype.sum_prod_type]
        have hb : ∀ b : A, (∑ y : S, Ξ₀ (a, x) (b, y)) =
            if a = b then (Fintype.card A : ℝ)⁻¹ * ∑ y : S, ξ a y x else 0 := fun b ↦ by
          by_cases hab : a = b
          · subst hab; rw [ite_eq_left rfl, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [Ξ₀]; rw [ite_eq_left rfl]
          · rw [ite_eq_right hab]; exact Finset.sum_eq_zero fun y _ ↦ by
              dsimp only [Ξ₀]; rw [ite_eq_right hab]
        rw [Finset.sum_congr rfl fun b _ ↦ hb b, Finset.sum_ite_eq Finset.univ a,
          ite_eq_left (Finset.mem_univ a), (hξ_coup a).sum_fst x, prodActionDist_apply]
      · rw [Fintype.sum_prod_type]
        have ha : ∀ a : A, (∑ x : S, Ξ₀ (a, x) (b, y)) =
            if a = b then (Fintype.card A : ℝ)⁻¹ * ∑ x : S, ξ b y x else 0 := fun a ↦ by
          by_cases hab : a = b
          · subst hab; rw [ite_eq_left rfl, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [Ξ₀]; rw [ite_eq_left rfl]
          · rw [ite_eq_right hab]; exact Finset.sum_eq_zero fun x _ ↦ by
              dsimp only [Ξ₀]; rw [ite_eq_right hab]
        rw [Finset.sum_congr rfl fun a _ ↦ ha a, Finset.sum_ite_eq' Finset.univ b,
          ite_eq_left (Finset.mem_univ b), (hξ_coup b).sum_snd y, prodActionDist_apply]
    refine iInf₂_le_of_le Ξ₀ hΞ₀_coup (le_of_eq ?_)
    rw [sum_prodTransportCost_of_diag ℓ hΞ₀_nn fun u v hne ↦ by
      dsimp only [Ξ₀]; rw [ite_eq_right hne]]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hξ_eq a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [Ξ₀]; rw [ite_eq_left rfl]; ring
  · refine le_iInf₂ fun Ξ hΞ ↦ ?_
    by_cases hcross : ∃ u v : A × S, u.1 ≠ v.1 ∧ 0 < Ξ u v
    · obtain ⟨u₀, v₀, hne, hpos⟩ := hcross
      have htop_uv : prodTransportCost ℓ u₀ v₀ * ENNReal.ofReal (Ξ u₀ v₀) = ⊤ := by
        rw [prodTransportCost_def, ite_eq_right hne,
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne']
      have htop_u : (∑ v : A × S, prodTransportCost ℓ u₀ v * ENNReal.ofReal (Ξ u₀ v)) = ⊤ :=
        eq_top_iff.mpr (htop_uv ▸ Finset.single_le_sum
          (f := fun v : A × S ↦ prodTransportCost ℓ u₀ v * ENNReal.ofReal (Ξ u₀ v))
          (fun _ _ ↦ zero_le) (Finset.mem_univ v₀))
      have htop : (∑ u : A × S, ∑ v : A × S,
          prodTransportCost ℓ u v * ENNReal.ofReal (Ξ u v)) = ⊤ :=
        eq_top_iff.mpr (htop_u ▸ Finset.single_le_sum
          (f := fun u : A × S ↦ ∑ v : A × S, prodTransportCost ℓ u v * ENNReal.ofReal (Ξ u v))
          (fun _ _ ↦ zero_le) (Finset.mem_univ u₀))
      rw [htop]; exact le_top
    · push Not at hcross
      have hzero : ∀ u v : A × S, u.1 ≠ v.1 → Ξ u v = 0 := fun u v hne ↦
        le_antisymm (hcross u v hne) (hΞ.nonneg u v)
      let ξ : A → S → S → ℝ := fun a y x ↦ (Fintype.card A : ℝ) * Ξ (a, x) (a, y)
      have hξ_coup : ∀ a : A, IsDiscreteCoupling (q_s a) (p_s a) (ξ a) := fun a ↦ by
        rw [isDiscreteCoupling_iff]
        refine ⟨fun y x ↦ mul_nonneg hcard_pos.le (hΞ.nonneg _ _), fun y ↦ ?_, fun x ↦ ?_⟩
        · dsimp only [ξ]; rw [← Finset.mul_sum]
          have hcol := hΞ.sum_fst (a, y)
          rw [Fintype.sum_prod_type] at hcol
          have hb : ∀ b : A, (∑ x : S, Ξ (b, x) (a, y)) =
              if b = a then ∑ x : S, Ξ (a, x) (a, y) else 0 := fun b ↦ by
            by_cases hba : b = a
            · subst hba; rw [ite_eq_left rfl]
            · rw [ite_eq_right hba]; exact Finset.sum_eq_zero fun x _ ↦ hzero (b, x) (a, y) hba
          rw [Finset.sum_congr rfl fun b _ ↦ hb b, Finset.sum_ite_eq' Finset.univ a,
            ite_eq_left (Finset.mem_univ a), prodActionDist_apply] at hcol
          rw [hcol, mul_inv_cancel_left₀ hcard_pos.ne']
        · dsimp only [ξ]; rw [← Finset.mul_sum]
          have hrow := hΞ.sum_snd (a, x)
          rw [Fintype.sum_prod_type] at hrow
          have hb : ∀ b : A, (∑ y : S, Ξ (a, x) (b, y)) =
              if a = b then ∑ y : S, Ξ (a, x) (a, y) else 0 := fun b ↦ by
            by_cases hab : a = b
            · subst hab; rw [ite_eq_left rfl]
            · rw [ite_eq_right hab]; exact Finset.sum_eq_zero fun y _ ↦ hzero (a, x) (b, y) hab
          rw [Finset.sum_congr rfl fun b _ ↦ hb b, Finset.sum_ite_eq Finset.univ a,
            ite_eq_left (Finset.mem_univ a), prodActionDist_apply] at hrow
          rw [hrow, mul_inv_cancel_left₀ hcard_pos.ne']
      rw [sum_prodTransportCost_of_diag ℓ hΞ.nonneg hzero]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hle_a := mul_le_mul_of_nonneg_left
        ((exists_coupling_wassersteinDist_rpow_eq hℓ (hq a) (hp a)).2 (ξ a) (hξ_coup a))
        (inv_nonneg.mpr hcard_pos.le)
      refine hle_a.trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [ξ]; field_simp [hcard_pos.ne']

end DualWasserstein

end Papers.arxiv_2609_32727
