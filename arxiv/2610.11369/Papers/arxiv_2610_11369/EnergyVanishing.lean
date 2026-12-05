module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11369.Defs
public import Papers.arxiv_2610_11369.CutoffPhi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2610_11369.Caccioppoli
import Papers.arxiv_2610_11369.EnergyEstimates
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Integrability and Vanishing of the Weighted Hessian Energy

This module establishes global `L¹(ℝⁿ)` integrability and everywhere pointwise vanishing of the
weighted Hessian energy `(∑_i f_i''(∂_i u) (∂_i ∂_n u)^2) Φ(∂_n u)` under monotone exponents
and critical asymptotic growth.

## Main declarations

* `Papers.«arxiv-2610.11369».weightedHessianEnergy_integrable_of_monotone`: under monotone
  exponents `p_0 ≤ ⋯ ≤ p_{n-1}`, `p_{n-1} ≤ (m + 1) p_0`, and critical asymptotic growth, the
  weighted Hessian energy `(∑_i f_i''(∂_i u) (∂_i ∂_n u)^2) Φ(∂_n u)` is globally
  `L¹(ℝⁿ)`-integrable.
* `Papers.«arxiv-2610.11369».weightedHessianEnergy_eq_zero_of_monotone`: returning to the
  square-root Caccioppoli inequality and letting `R → ∞` via dominated convergence shows that the
  weighted Hessian energy vanishes identically on `ℝⁿ`.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:164-209, 233-250`): Section 2 estimates `(2.6)`, `(2.8)`,
  `(2.10)` (`weightedHessianEnergy_integrable_of_monotone`), and `(2.11)`
  (`weightedHessianEnergy_eq_zero_of_monotone`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

section EnergyVanishing

private lemma abs_partialDeriv_le_norm_gradient {n : ℕ} (i : Fin n)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |partialDeriv n i η x| ≤ ‖∇ η x‖ := by
  rw [← inner_gradient_single]
  calc |⟪∇ η x, EuclideanSpace.single i 1⟫_ℝ|
      ≤ ‖∇ η x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖∇ η x‖ * 1 := by simp [PiLp.norm_single]
    _ = ‖∇ η x‖ := mul_one _

private lemma weightedHessianEnergy_nonneg {n : ℕ} (hn2 : 2 ≤ n)
    {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ} {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
      (partialDeriv n i (partialDeriv n ⟨n - 1, by omega⟩ u) x) ^ 2) *
      Φ (partialDeriv n ⟨n - 1, by omega⟩ u x) := by
  rw [isAnisotropicElliptic_iff] at hf
  refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (hΦ.nonneg _)
  exact mul_nonneg ((hf i).second_deriv_nonneg _) (sq_nonneg _)

private lemma continuous_sum_univ {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i : Fin n, Continuous (g i)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, g i x) := by
  suffices h : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ s, g i x) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert a t, g i x) =
        fun x ↦ g a x + ∑ i ∈ t, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a).add ih

private lemma weightedHessianEnergy_continuous {n : ℕ} (hn2 : 2 ≤ n)
    {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    {m : ℕ} {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
        (partialDeriv n i (partialDeriv n ⟨n - 1, by omega⟩ u) x) ^ 2) *
        Φ (partialDeriv n ⟨n - 1, by omega⟩ u x)) := by
  rw [isAnisotropicElliptic_iff] at hf
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hlast_cd : ContDiff ℝ 1 (partialDeriv n lastIdx u) :=
    contDiff_partialDeriv n lastIdx (m := 1) hu
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
        (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2) := by
    refine continuous_sum_univ _ fun i ↦ ?_
    have hf_cd1 : ContDiff ℝ 1 (deriv (f i)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp
        ((isAnisotropicElliptic1D_iff _ _ _ _).mp (hf i)).1).2.2
    have hf_cont2 : Continuous (deriv (deriv (f i))) :=
      (contDiff_one_iff_deriv.mp hf_cd1).2
    have hp1 : Continuous (partialDeriv n i u) :=
      (contDiff_partialDeriv n i (m := 0) hu1).continuous
    have hp2 : Continuous (partialDeriv n i (partialDeriv n lastIdx u)) :=
      (contDiff_partialDeriv n i (m := 0) hlast_cd).continuous
    exact (hf_cont2.comp hp1).mul (hp2.pow 2)
  have hΦ_cont : Continuous Φ := ((isCutoffPowPhi_iff m Φ).mp hΦ).1.continuous
  exact hsum_cont.mul (hΦ_cont.comp hlast_cd.continuous)

private lemma weightedHessianEnergy_uniform_ball_and_rhs_bound {n : ℕ} (hn2 : 2 ≤ n)
    {p lam Lam : Fin n → ℝ} (hp_mono : Monotone p)
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n (by omega) p))
    {m : ℕ} (hm : p ⟨n - 1, by omega⟩ ≤ ((m : ℝ) + 1) * p ⟨0, by omega⟩)
    {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) :
    ∃ R₀ ≥ 1, ∃ C₀ ≥ 0, ∀ {R : ℝ}, R₀ ≤ R →
      ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ (∀ x, η x ∈ Set.Icc 0 1) ∧
        Set.EqOn η 1 (Metric.ball 0 R) ∧
        tsupport (∇ η) ⊆ Metric.ball 0 (2 * R) \ Metric.ball 0 R ∧
        ∫ x in Metric.ball 0 R,
          (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
            (partialDeriv n i (partialDeriv n ⟨n - 1, by omega⟩ u) x) ^ 2) *
            Φ (partialDeriv n ⟨n - 1, by omega⟩ u x) ≤ C₀ ∧
        ∫ x in tsupport (∇ η),
          bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
            |partialDeriv n ⟨n - 1, by omega⟩ u x| ^ 2 *
            Φ (partialDeriv n ⟨n - 1, by omega⟩ u x) ≤ C₀ := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfi : ∀ i : Fin n, IsAnisotropicElliptic1D (p i) (lam i) (Lam i) (f i) :=
    (isAnisotropicElliptic_iff n p lam Lam f).mp hf
  have hfis : ∀ i : Fin n, ContDiff ℝ 2 (f i) ∧ 2 ≤ p i ∧ 0 < lam i ∧ lam i ≤ Lam i ∧
      deriv (f i) 0 = 0 ∧ ∀ t : ℝ, lam i * |t| ^ (p i - 2) ≤ deriv (deriv (f i)) t ∧
        deriv (deriv (f i)) t ≤ Lam i * |t| ^ (p i - 2) :=
    fun i ↦ (isAnisotropicElliptic1D_iff (p i) (lam i) (Lam i) (f i)).mp (hfi i)
  have hu_cd2 : ContDiff ℝ 2 u := ((isEntireSeparableSolution_iff n f u).mp hu).1
  have hu_cd1 : ContDiff ℝ 1 u := hu_cd2.of_le (by norm_num)
  let Lam_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Lam
  have hLam_pos : 0 < Lam_max := by
    have h0 : 0 < Lam ⟨0, by omega⟩ :=
      lt_of_lt_of_le (hfis ⟨0, by omega⟩).2.2.1 (hfis ⟨0, by omega⟩).2.2.2.1
    exact lt_of_lt_of_le h0 (Finset.le_sup' Lam (Finset.mem_univ _))
  obtain ⟨cη, hcη_pos, hball_cut⟩ := exists_ball_cutoff n
  obtain ⟨R₁, hR₁_pos, C₁, hC₁_pos, hann⟩ :=
    annular_energy_growth_bound (by omega : 1 ≤ n) hf hu hgrowth
  set R₀ : ℝ := max R₁ 1
  have hR₀_ge : 1 ≤ R₀ := le_max_right R₁ 1
  set K_rhs : ℝ := 2 * Lam_max * ((n : ℝ) + 1) * cη ^ 2 * C₁ * (n : ℝ)
  have hK_nn : 0 ≤ K_rhs := by positivity
  set C₀ : ℝ := 4 * K_rhs + K_rhs
  refine ⟨R₀, hR₀_ge, C₀, by positivity, fun {R} hR ↦ ?_⟩
  have hR_ge_one : 1 ≤ R := hR₀_ge.trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hR₁_le : R₁ ≤ R := (le_max_left R₁ 1).trans hR
  obtain ⟨η, hη_cd, hη_cpt, hη_rng, hη_one, hη_supp, hgrad_supp, hη_grad⟩ :=
    hball_cut hR_pos
  have hη_cd1 : ContDiff ℝ 1 η := hη_cd.of_le (by norm_num)
  have hcacc := caccioppoli_ineq (hf.toIsEntireConvexDivSolution hu) hΦ lastIdx
    hη_cd1 hη_cpt hη_rng
  let E : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
      (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2) *
      Φ (partialDeriv n lastIdx u x)
  have hE_cont : Continuous E := weightedHessianEnergy_continuous hn2 hf hu_cd2 hΦ
  have hE_nn : ∀ x, 0 ≤ E x := weightedHessianEnergy_nonneg hn2 hf hΦ
  have hE_eq_bilin : ∀ x,
      bilinHessian n (separableDensity n f) (∇ u x) (∇ (partialDeriv n lastIdx u) x)
        (∇ (partialDeriv n lastIdx u) x) * Φ (partialDeriv n lastIdx u x) * η x ^ 2 =
        E x * η x ^ 2 := by
    intro x
    rw [bilinHessian_separableDensity hf]
    simp only [gradient_apply_coord, E]
  have hball_sub_supp : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ tsupport η := by
    intro x hx
    exact subset_closure (by simp [Function.mem_support, hη_one hx])
  have hint_Eη : IntegrableOn (fun x ↦ E x * η x ^ 2) (tsupport η) :=
    (hE_cont.mul (hη_cd1.continuous.pow 2)).continuousOn.integrableOn_compact hη_cpt
  have hlhs_ball : ∫ x in Metric.ball 0 R, E x ≤
      ∫ x in tsupport η,
        bilinHessian n (separableDensity n f) (∇ u x) (∇ (partialDeriv n lastIdx u) x)
          (∇ (partialDeriv n lastIdx u) x) * Φ (partialDeriv n lastIdx u x) * η x ^ 2 := by
    simp_rw [hE_eq_bilin]
    have heq_on : Set.EqOn E (fun x ↦ E x * η x ^ 2) (Metric.ball 0 R) := by
      intro x hx
      simp [hη_one hx]
    rw [setIntegral_congr_fun measurableSet_ball heq_on]
    exact setIntegral_mono_set hint_Eη
      (Eventually.of_forall fun x ↦ mul_nonneg (hE_nn x) (sq_nonneg _))
      hball_sub_supp.eventuallySubset
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ k : Fin n, |partialDeriv n k u x| ^ p k
  have hG_cont : Continuous G := by
    refine continuous_sum_univ _ fun k ↦ ?_
    exact (contDiff_partialDeriv n k (m := 0) hu_cd1).continuous.abs.rpow_const
      fun _ ↦ Or.inr (by linarith [(hfis k).2.1])
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpt_rhs : ∀ x,
      bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
        |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x) ≤
        2 * Lam_max * ((n : ℝ) + 1) * (cη / R) ^ 2 * G x := by
    intro x
    rw [bilinHessian_separableDensity hf]
    simp only [gradient_apply_coord, Finset.sum_mul]
    have hterm : ∀ k : Fin n,
        deriv (deriv (f k)) (partialDeriv n k u x) * (partialDeriv n k η x) ^ 2 *
          |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x) ≤
          2 * Lam_max * (cη / R) ^ 2 *
            (|partialDeriv n k u x| ^ p k + |partialDeriv n lastIdx u x| ^ p lastIdx) := by
      intro k
      have hk_le_last : k ≤ lastIdx := by simp [Fin.le_def, lastIdx]; omega
      have hp_le : p k ≤ p lastIdx := hp_mono hk_le_last
      have hp0_le : p ⟨0, by omega⟩ ≤ p k := hp_mono (by simp [Fin.le_def])
      have hm_k : p lastIdx ≤ ((m : ℝ) + 1) * p k :=
        hm.trans (mul_le_mul_of_nonneg_left hp0_le (by positivity))
      have hak := ak_pointwise_bound (hfis k).2.1 hp_le hm_k hΦ
        (partialDeriv n k u x) (partialDeriv n lastIdx u x)
      have hfd := (hfis k).2.2.2.2.2 (partialDeriv n k u x)
      have hLam_k : Lam k ≤ Lam_max := Finset.le_sup' Lam (Finset.mem_univ k)
      have hfd_max : deriv (deriv (f k)) (partialDeriv n k u x) ≤
          Lam_max * |partialDeriv n k u x| ^ (p k - 2) :=
        hfd.2.trans (mul_le_mul_of_nonneg_right hLam_k (Real.rpow_nonneg (abs_nonneg _) _))
      have hgrad_k : (partialDeriv n k η x) ^ 2 ≤ (cη / R) ^ 2 := by
        rw [← sq_abs]
        have h1 : |partialDeriv n k η x| ≤ cη / R :=
          (abs_partialDeriv_le_norm_gradient k η x).trans (hη_grad x)
        exact sq_le_sq' (by linarith [abs_nonneg (partialDeriv n k η x),
          show (0 : ℝ) ≤ cη / R from by positivity]) h1
      have hfd_nn : 0 ≤ deriv (deriv (f k)) (partialDeriv n k u x) :=
        (hfi k).second_deriv_nonneg _
      have hgrad_nn : 0 ≤ (partialDeriv n k η x) ^ 2 := sq_nonneg _
      have hmid_nn : 0 ≤ |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x) :=
        mul_nonneg (sq_nonneg _) (hΦ.nonneg _)
      calc deriv (deriv (f k)) (partialDeriv n k u x) * (partialDeriv n k η x) ^ 2 *
              |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x)
          ≤ (Lam_max * |partialDeriv n k u x| ^ (p k - 2)) * (cη / R) ^ 2 *
              (|partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x)) := by
            rw [mul_assoc (deriv (deriv (f k)) _ * _)]
            exact mul_le_mul (mul_le_mul hfd_max hgrad_k hgrad_nn (by positivity))
              le_rfl hmid_nn (by positivity)
        _ = Lam_max * (cη / R) ^ 2 *
              (|partialDeriv n k u x| ^ (p k - 2) * |partialDeriv n lastIdx u x| ^ 2 *
                Φ (partialDeriv n lastIdx u x)) := by ring
        _ ≤ Lam_max * (cη / R) ^ 2 *
              (2 * (|partialDeriv n k u x| ^ p k + |partialDeriv n lastIdx u x| ^ p lastIdx)) :=
            mul_le_mul_of_nonneg_left hak (by positivity)
        _ = 2 * Lam_max * (cη / R) ^ 2 *
              (|partialDeriv n k u x| ^ p k + |partialDeriv n lastIdx u x| ^ p lastIdx) := by ring
    have hsum_terms : ∑ k : Fin n,
        (|partialDeriv n k u x| ^ p k + |partialDeriv n lastIdx u x| ^ p lastIdx) ≤
        ((n : ℝ) + 1) * G x := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hlast_le : |partialDeriv n lastIdx u x| ^ p lastIdx ≤ G x := by
        dsimp [G]
        exact Finset.single_le_sum (f := fun k ↦ |partialDeriv n k u x| ^ p k)
          (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ lastIdx)
      nlinarith
    calc ∑ k : Fin n, deriv (deriv (f k)) (partialDeriv n k u x) * (partialDeriv n k η x) ^ 2 *
            |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x)
        ≤ ∑ k : Fin n, 2 * Lam_max * (cη / R) ^ 2 *
            (|partialDeriv n k u x| ^ p k + |partialDeriv n lastIdx u x| ^ p lastIdx) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * Lam_max * (cη / R) ^ 2 * ∑ k : Fin n,
            (|partialDeriv n k u x| ^ p k + |partialDeriv n lastIdx u x| ^ p lastIdx) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Lam_max * (cη / R) ^ 2 * (((n : ℝ) + 1) * G x) :=
          mul_le_mul_of_nonneg_left hsum_terms (by positivity)
      _ = 2 * Lam_max * ((n : ℝ) + 1) * (cη / R) ^ 2 * G x := by ring
  have hgrad_cpt : IsCompact (tsupport (∇ η)) := by
    have hsub : tsupport (∇ η) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) :=
      hgrad_supp.trans (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
    exact (isCompact_closedBall 0 (2 * R)).of_isClosed_subset (isClosed_tsupport _) hsub
  have hint_rhs : IntegrableOn (fun x ↦
      bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
        |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x))
      (tsupport (∇ η)) := by
    have h2F_cont : Continuous (fderiv ℝ (fderiv ℝ (separableDensity n f))) :=
      ((hf.contDiff_separableDensity).fderiv_right le_rfl).continuous_fderiv one_ne_zero
    have hgv_cont : Continuous (∇ u) :=
      (hu_cd2.gradient_right (m := 0) (by norm_num)).continuous
    have hgη_cont : Continuous (∇ η) := (hη_cd1.gradient_right (m := 0) (by simp)).continuous
    have hΦ_cont : Continuous Φ := ((isCutoffPowPhi_iff m Φ).mp hΦ).1.continuous
    have hw_cont : Continuous (partialDeriv n lastIdx u) :=
      (contDiff_partialDeriv n lastIdx (m := 0) hu_cd1).continuous
    have hcont : Continuous (fun x ↦
        bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
          |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x)) := by
      have hbil : Continuous (fun x ↦
          bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x)) := by
        change Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (separableDensity n f)) (∇ u x) (∇ η x)
          (∇ η x))
        exact ((h2F_cont.comp hgv_cont).clm_apply hgη_cont).clm_apply hgη_cont
      exact (hbil.mul (hw_cont.abs.pow 2)).mul (hΦ_cont.comp hw_cont)
    exact hcont.continuousOn.integrableOn_compact hgrad_cpt
  have hint_G_ann : IntegrableOn G (Metric.ball 0 (2 * R) \ Metric.ball 0 R) := by
    have hint_ball : IntegrableOn G (Metric.closedBall 0 (2 * R)) :=
      hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))
    exact hint_ball.mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hI_rhs_bound : ∫ x in tsupport (∇ η),
      bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
        |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x) ≤ K_rhs := by
    have h1 : ∫ x in tsupport (∇ η),
        bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
          |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x) ≤
        ∫ x in tsupport (∇ η), 2 * Lam_max * ((n : ℝ) + 1) * (cη / R) ^ 2 * G x :=
      setIntegral_mono_on hint_rhs
        ((hint_G_ann.mono_set hgrad_supp).const_mul _)
        (isClosed_tsupport _).measurableSet fun x _ ↦ hpt_rhs x
    have h2 : ∫ x in tsupport (∇ η), 2 * Lam_max * ((n : ℝ) + 1) * (cη / R) ^ 2 * G x ≤
        ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
          2 * Lam_max * ((n : ℝ) + 1) * (cη / R) ^ 2 * G x :=
      setIntegral_mono_set (hint_G_ann.const_mul _)
        (Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (hG_nn x))
        hgrad_supp.eventuallySubset
    have h3 : ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
          2 * Lam_max * ((n : ℝ) + 1) * (cη / R) ^ 2 * G x =
        2 * Lam_max * ((n : ℝ) + 1) * cη ^ 2 *
          (R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, G x) := by
      rw [integral_const_mul]
      have hpow : (cη / R) ^ 2 = cη ^ 2 * R ^ (-2 : ℝ) := by
        rw [div_pow, Real.rpow_neg hR_pos.le, Real.rpow_two, div_eq_mul_inv]
      rw [hpow]
      ring
    have hann_R := hann hR₁_le
    have hpow_sum : R ^ (-2 : ℝ) *
        ∑ i : Fin n, R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n (by omega) p) ≤ (n : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, R ^ (-2 : ℝ) *
            R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n (by omega) p)
          = ∑ i : Fin n,
              R ^ ((n : ℝ) - 2 + p i * (criticalGrowthExp n (by omega) p - 1)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_add hR_pos]
            congr 1
            ring
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Real.rpow_le_one_of_one_le_of_nonpos hR_ge_one
              (criticalGrowthExp_exponent_bound n (by omega) (fun j ↦ (hfis j).2.1) hn2 i)
        _ = (n : ℝ) := by simp
    have h4 : 2 * Lam_max * ((n : ℝ) + 1) * cη ^ 2 *
        (R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, G x) ≤ K_rhs := by
      have hmul1 : R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, G x ≤
          R ^ (-2 : ℝ) * (C₁ * ∑ i : Fin n,
            R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n (by omega) p)) :=
        mul_le_mul_of_nonneg_left hann_R (Real.rpow_nonneg hR_pos.le _)
      have hmul2 : R ^ (-2 : ℝ) * (C₁ * ∑ i : Fin n,
            R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n (by omega) p)) ≤ C₁ * (n : ℝ) := by
        calc R ^ (-2 : ℝ) * (C₁ * ∑ i : Fin n,
                R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n (by omega) p))
            = C₁ * (R ^ (-2 : ℝ) * ∑ i : Fin n,
                R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n (by omega) p)) := by ring
          _ ≤ C₁ * (n : ℝ) := mul_le_mul_of_nonneg_left hpow_sum hC₁_pos.le
      calc 2 * Lam_max * ((n : ℝ) + 1) * cη ^ 2 *
              (R ^ (-2 : ℝ) * ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, G x)
          ≤ 2 * Lam_max * ((n : ℝ) + 1) * cη ^ 2 * (C₁ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hmul1.trans hmul2) (by positivity)
        _ = K_rhs := by dsimp [K_rhs]; ring
    exact (h1.trans h2).trans (by rw [h3]; exact h4)
  refine ⟨η, hη_cd1, hη_cpt, hη_rng, hη_one, hgrad_supp, ?_, ?_⟩
  · calc ∫ x in Metric.ball 0 R, E x
        ≤ 4 * ∫ x in tsupport (∇ η),
            bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
              |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x) :=
          hlhs_ball.trans hcacc
      _ ≤ 4 * K_rhs := mul_le_mul_of_nonneg_left hI_rhs_bound (by norm_num)
      _ ≤ C₀ := by dsimp [C₀]; linarith
  · exact hI_rhs_bound.trans (by dsimp [C₀]; linarith)

/-- Global `L¹(ℝⁿ)` integrability of the weighted Hessian energy
`(∑_i f_i''(∂_i u) (∂_i ∂_n u)^2) Φ(∂_n u)` under monotone exponents and critical asymptotic
growth. -/
theorem weightedHessianEnergy_integrable_of_monotone {n : ℕ} (hn2 : 2 ≤ n)
    {p lam Lam : Fin n → ℝ} (hp_mono : Monotone p)
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n (by omega) p))
    {m : ℕ} (hm : p ⟨n - 1, by omega⟩ ≤ ((m : ℝ) + 1) * p ⟨0, by omega⟩)
    {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
        (partialDeriv n i (partialDeriv n ⟨n - 1, by omega⟩ u) x) ^ 2) *
        Φ (partialDeriv n ⟨n - 1, by omega⟩ u x)) volume := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let E : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
      (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2) *
      Φ (partialDeriv n lastIdx u x)
  have hu_cd2 : ContDiff ℝ 2 u := ((isEntireSeparableSolution_iff n f u).mp hu).1
  have hE_cont : Continuous E := weightedHessianEnergy_continuous hn2 hf hu_cd2 hΦ
  have hE_nn : ∀ x, 0 ≤ E x := weightedHessianEnergy_nonneg hn2 hf hΦ
  obtain ⟨R₀, hR₀_ge, C₀, hC₀_nn, hbd⟩ :=
    weightedHessianEnergy_uniform_ball_and_rhs_bound hn2 hp_mono hf hu hgrowth hm hΦ
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball 0 (R₀ + (k : ℝ))
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ENNReal :=
    fun k ↦ (B k).indicator (fun x ↦ ENNReal.ofReal (E x))
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦
    (hE_cont.measurable.ennreal_ofReal).indicator measurableSet_ball
  have hF_mono : Monotone F := by
    intro k l hkl x
    have hsub : B k ⊆ B l := Metric.ball_subset_ball (by gcongr)
    by_cases hx : x ∈ B k
    · simp [F, hx, hsub hx]
    · simp [F, hx]
  have hF_sup : (fun x ↦ ⨆ k : ℕ, F k x) = fun x ↦ ENNReal.ofReal (E x) := by
    ext x
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    have hx_mem : x ∈ B k := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    refine le_antisymm ?_ ?_
    · refine iSup_le fun j ↦ ?_
      by_cases hxj : x ∈ B j
      · simp [F, hxj]
      · simp [F, hxj]
    · exact le_iSup_of_le k (by simp [F, hx_mem])
  have hlint_bound : ∀ k : ℕ, ∫⁻ x, F k x ≤ ENNReal.ofReal C₀ := by
    intro k
    have hRk : R₀ ≤ R₀ + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨_, _, _, _, _, _, hball_le, _⟩ := hbd hRk
    have hE_int_ball : IntegrableOn E (B k) :=
      hE_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R₀ + (k : ℝ))) |>.mono_set Metric.ball_subset_closedBall
    have hset : ∫⁻ x, F k x = ∫⁻ x in B k, ENNReal.ofReal (E x) :=
      lintegral_indicator measurableSet_ball _
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hE_int_ball (Eventually.of_forall hE_nn)]
    exact ENNReal.ofReal_le_ofReal hball_le
  have hfin : HasFiniteIntegral E volume := by
    rw [HasFiniteIntegral]
    have heq_enorm : (fun x ↦ ‖E x‖ₑ) = fun x ↦ ENNReal.ofReal (E x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hE_nn x)]
    rw [heq_enorm, ← hF_sup, lintegral_iSup hF_meas hF_mono]
    exact lt_of_le_of_lt (iSup_le hlint_bound) ENNReal.ofReal_lt_top
  exact ⟨hE_cont.aestronglyMeasurable, hfin⟩

/-- Everywhere pointwise vanishing of the weighted Hessian energy
`(∑_i f_i''(∂_i u) (∂_i ∂_n u)^2) Φ(∂_n u)` on `ℝⁿ`, obtained by returning to the square-root
Caccioppoli inequality and passing to the limit `R → ∞`. -/
theorem weightedHessianEnergy_eq_zero_of_monotone {n : ℕ} (hn2 : 2 ≤ n)
    {p lam Lam : Fin n → ℝ} (hp_mono : Monotone p)
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n (by omega) p))
    {m : ℕ} (hm : p ⟨n - 1, by omega⟩ ≤ ((m : ℝ) + 1) * p ⟨0, by omega⟩)
    {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
        (partialDeriv n i (partialDeriv n ⟨n - 1, by omega⟩ u) x) ^ 2) *
        Φ (partialDeriv n ⟨n - 1, by omega⟩ u x) = 0 := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let E : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
      (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2) *
      Φ (partialDeriv n lastIdx u x)
  have hu_cd2 : ContDiff ℝ 2 u := ((isEntireSeparableSolution_iff n f u).mp hu).1
  have hE_cont : Continuous E := weightedHessianEnergy_continuous hn2 hf hu_cd2 hΦ
  have hE_nn : ∀ x, 0 ≤ E x := weightedHessianEnergy_nonneg hn2 hf hΦ
  have hE_int : Integrable E volume :=
    weightedHessianEnergy_integrable_of_monotone hn2 hp_mono hf hu hgrowth hm hΦ
  obtain ⟨R₀, hR₀_ge, C₀, hC₀_nn, hbd⟩ :=
    weightedHessianEnergy_uniform_ball_and_rhs_bound hn2 hp_mono hf hu hgrowth hm hΦ
  let Rseq : ℕ → ℝ := fun k ↦ R₀ + (k : ℝ) + 1
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball 0 (Rseq k)
  let tail : ℕ → ℝ := fun k ↦ ∫ x, ((B k)ᶜ).indicator E x
  let innerB : ℕ → ℝ := fun k ↦ ∫ x, (B k).indicator E x
  have hstep : ∀ k : ℕ, innerB k ≤ 2 * Real.sqrt (tail k) * Real.sqrt C₀ := by
    intro k
    have hRk : R₀ ≤ Rseq k := by
      dsimp [Rseq]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨η, hη_cd1, hη_cpt, hη_rng, hη_one, hgrad_supp, _, hrhs_le⟩ := hbd hRk
    have hsqrt := caccioppoli_ineq_sqrt (hf.toIsEntireConvexDivSolution hu) hΦ lastIdx
      hη_cd1 hη_cpt hη_rng
    have hE_eq_bilin : ∀ x,
        bilinHessian n (separableDensity n f) (∇ u x) (∇ (partialDeriv n lastIdx u) x)
          (∇ (partialDeriv n lastIdx u) x) * Φ (partialDeriv n lastIdx u x) * η x ^ 2 =
          E x * η x ^ 2 := by
      intro x
      rw [bilinHessian_separableDensity hf]
      simp only [gradient_apply_coord, E]
    simp_rw [hE_eq_bilin] at hsqrt
    have hball_sub_supp : B k ⊆ tsupport η := by
      intro x hx
      exact subset_closure (by simp [Function.mem_support, hη_one hx])
    have hint_Eη : IntegrableOn (fun x ↦ E x * η x ^ 2) (tsupport η) :=
      (hE_cont.mul (hη_cd1.continuous.pow 2)).continuousOn.integrableOn_compact hη_cpt
    have hlhs_le : innerB k ≤ ∫ x in tsupport η, E x * η x ^ 2 := by
      dsimp [innerB]
      rw [integral_indicator measurableSet_ball]
      have heq_on : Set.EqOn E (fun x ↦ E x * η x ^ 2) (B k) := by
        intro x hx
        simp [hη_one hx]
      rw [setIntegral_congr_fun measurableSet_ball heq_on]
      exact setIntegral_mono_set hint_Eη
        (Eventually.of_forall fun x ↦ mul_nonneg (hE_nn x) (sq_nonneg _))
        hball_sub_supp.eventuallySubset
    have hgrad_sub_compl : tsupport (∇ η) ⊆ (B k)ᶜ := by
      intro x hx hmem
      exact (hgrad_supp hx).2 hmem
    have hgrad_le_tail : ∫ x in tsupport (∇ η), E x * η x ^ 2 ≤ tail k := by
      dsimp [tail]
      rw [integral_indicator measurableSet_ball.compl]
      have h1 : ∫ x in tsupport (∇ η), E x * η x ^ 2 ≤ ∫ x in tsupport (∇ η), E x := by
        refine setIntegral_mono_on (hint_Eη.mono_set (by
          intro x hx
          by_contra hxη
          have hnear : ∀ᶠ y in 𝓝 x, ∇ η y = 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hxη] with y hy
            have hloc : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
            rw [TauCeti.gradient_eq_zero_iff, hloc.fderiv_eq, fderiv_zero]
            simp only [Pi.zero_apply]
          exact (notMem_tsupport_iff_eventuallyEq.mpr hnear) hx))
          hE_int.integrableOn (isClosed_tsupport _).measurableSet fun x _ ↦ ?_
        have hη_sq_le : η x ^ 2 ≤ 1 := by
          have h0 := (hη_rng x).1
          have h1' := (hη_rng x).2
          nlinarith
        exact mul_le_of_le_one_right (hE_nn x) hη_sq_le
      have h2 : ∫ x in tsupport (∇ η), E x ≤ ∫ x in (B k)ᶜ, E x :=
        setIntegral_mono_set hE_int.integrableOn (Eventually.of_forall hE_nn)
          hgrad_sub_compl.eventuallySubset
      exact h1.trans h2
    have hsqrt_mono : 2 * Real.sqrt (∫ x in tsupport (∇ η), E x * η x ^ 2) *
        Real.sqrt (∫ x in tsupport (∇ η),
          bilinHessian n (separableDensity n f) (∇ u x) (∇ η x) (∇ η x) *
            |partialDeriv n lastIdx u x| ^ 2 * Φ (partialDeriv n lastIdx u x)) ≤
        2 * Real.sqrt (tail k) * Real.sqrt C₀ := by
      gcongr
    exact (hlhs_le.trans hsqrt).trans hsqrt_mono
  have hinner_tendsto : Tendsto innerB atTop (𝓝 (∫ x, E x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence E ?_ hE_int ?_ ?_
    · exact fun k ↦ hE_cont.aestronglyMeasurable.indicator measurableSet_ball
    · intro k
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ B k
      · simp [hx, Real.norm_eq_abs, abs_of_nonneg (hE_nn x)]
      · simp [hx, hE_nn x]
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
      have hev : ∀ᶠ k in atTop, (B k).indicator E x = E x := by
        rw [eventually_atTop]
        refine ⟨k₀, fun k hk ↦ ?_⟩
        have hx_mem : x ∈ B k := by
          rw [Metric.mem_ball, dist_zero_right]
          have hk' : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          dsimp [Rseq]
          linarith
        simp [hx_mem]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hlim0 : Tendsto tail atTop (𝓝 (∫ _x : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence E ?_ hE_int ?_ ?_
      · exact fun k ↦ hE_cont.aestronglyMeasurable.indicator measurableSet_ball.compl
      · intro k
        refine Eventually.of_forall fun x ↦ ?_
        by_cases hx : x ∈ (B k)ᶜ
        · simp [hx, Real.norm_eq_abs, abs_of_nonneg (hE_nn x)]
        · simp [hx, hE_nn x]
      · refine Eventually.of_forall fun x ↦ ?_
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
        have hev : ∀ᶠ k in atTop, ((B k)ᶜ).indicator E x = 0 := by
          rw [eventually_atTop]
          refine ⟨k₀, fun k hk ↦ ?_⟩
          have hx_mem : x ∈ B k := by
            rw [Metric.mem_ball, dist_zero_right]
            have hk' : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            dsimp [Rseq]
            linarith
          simp [hx_mem]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    simpa using hlim0
  have hrhs_tendsto : Tendsto (fun k ↦ 2 * Real.sqrt (tail k) * Real.sqrt C₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 2 * Real.sqrt (tail k) * Real.sqrt C₀) atTop
        (𝓝 (2 * Real.sqrt 0 * Real.sqrt C₀)) :=
      ((tendsto_const_nhds.mul (htail_tendsto.sqrt)).mul tendsto_const_nhds)
    simpa using h1
  have hint_le_zero : ∫ x, E x ≤ 0 :=
    le_of_tendsto_of_tendsto hinner_tendsto hrhs_tendsto (Eventually.of_forall hstep)
  have hint_zero : ∫ x, E x = 0 :=
    le_antisymm hint_le_zero (integral_nonneg hE_nn)
  have hae_zero : E =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hE_nn hE_int).mp hint_zero
  have heq_zero : E = fun _ ↦ (0 : ℝ) :=
    (hE_cont.ae_eq_iff_eq volume continuous_const).mp hae_zero
  exact congrFun heq_zero

end EnergyVanishing

end Papers.arxiv_2610_11369

end
