module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239, https://arxiv.org/abs/2607.11239. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2607_11239.Defs
public import Papers.arxiv_2607_11239.Framework
public import Papers.arxiv_2607_11239.OuterMultipliers

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Papers.arxiv_2607_11239.OuterSetup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Global Convergence of the Outer Augmented Lagrangian Loop

Section 3.2 convergence theorems of Pierre Borie, Fabian Bastin, and Stéphane Dellacherie,
"An augmented Lagrangian algorithm for constrained nonlinear least-squares" (`arXiv:2607.11239`):
**Lemma 6**, the Case-1 counterexample (`0 < μ₀ ≤ 1`), repaired **Theorem 3** (`1 < μ₀`), and
a joint non-vacuity witness, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_11239.lemma_key_lemma`: **Lemma 6**.
- `Papers.arxiv_2607_11239.theorem3_mu0_le_one_counterexample`: Case-1 erratum (`0 < μ₀ ≤ 1`).
- `Papers.arxiv_2607_11239.OuterALTrace.eventually_norm_c_le_etaSeq_of_bddAbove`,
  `Papers.arxiv_2607_11239.OuterALTrace.tendsto_etaSeq_zero_of_bddAbove`,
  `Papers.arxiv_2607_11239.OuterALTrace.tendsto_omegaSeq_zero`: outer tolerance convergence.
- `Papers.arxiv_2607_11239.theo_global_convergence_traulls`: repaired **Theorem 3** (`1 < μ₀`).
- `Papers.arxiv_2607_11239.outer_convergence_nonvacuous`: joint non-vacuity witness.

## Source correspondence & errata

- `main.tex`: `\label{lemma:key_lemma}` and
  `\label{theo:global_convergence_traulls}`.
- Case-1 erratum on Theorem 3 (`README.md#formalization-notes`): `1 < μ₀` is required for
  `ω_K → 0` and `η_K → 0` when `μ_K` stays bounded (`theorem3_mu0_le_one_counterexample`).
-/

public section

open Filter Matrix Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2607_11239

/-! ### 1. Lemma 6 -/

section Lemma6

/-- Helper: `atTop ⊓ 𝓟 KSet` is nontrivial whenever `KSet` is infinite. -/
private lemma neBot_atTop_inf_principal_of_infinite {KSet : Set ℕ} (hKInf : KSet.Infinite) :
    (atTop ⊓ 𝓟 KSet).NeBot := by
  rw [Filter.inf_principal_neBot_iff]; intro U hU
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU
  obtain ⟨k, hkK, hkne⟩ := hKInf.exists_notMem_finset (Finset.range N)
  exact ⟨k, hN k (Nat.le_of_not_lt fun h ↦ hkne (Finset.mem_range.mpr h)), hkK⟩

/-- Helper: algebraic identity relating `λ̄_K - λ(x_K)` and `N_*ᵀ ∇Φ_K` when
`(C(x_K) N_*)(C(x_K) N_*)ᵀ` is invertible. -/
private lemma firstOrderMult_sub_leastSquaresMult_eq {n nR nC p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)}
    (NStar : Matrix (Fin n) (Fin p) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hr : DifferentiableAt ℝ r x) (hc : DifferentiableAt ℝ c x)
    (lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ)
    (hu : IsUnit ((jacobianMatrix c x * NStar) * (jacobianMatrix c x * NStar)ᵀ)) :
    firstOrderMult c x lam μ - leastSquaresMult r c NStar x =
      WithLp.toLp 2 ((rightPseudoinv (jacobianMatrix c x * NStar))ᵀ *ᵥ
        (NStarᵀ *ᵥ (gradient (fun z ↦ augLagrangian r c z lam μ) x).ofLp)) := by
  let M := jacobianMatrix c x * NStar
  have hNM : NStarᵀ *ᵥ ((jacobianMatrix c x)ᵀ *ᵥ (firstOrderMult c x lam μ).ofLp) =
      Mᵀ *ᵥ (firstOrderMult c x lam μ).ofLp := by rw [mulVec_mulVec, ← Matrix.transpose_mul]
  have h1 : (rightPseudoinv M)ᵀ *ᵥ
      (NStarᵀ *ᵥ ((jacobianMatrix c x)ᵀ *ᵥ (firstOrderMult c x lam μ).ofLp)) =
      (firstOrderMult c x lam μ).ofLp := by
    rw [hNM, mulVec_mulVec, rightPseudoinv_transpose_mul_transpose_of_isUnit hu, one_mulVec]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, leastSquaresMult_def, WithLp.ofLp_neg, sub_neg_eq_add,
    gradient_augLagrangian hr hc lam μ, gradient_lsObj hr, mulVec_add, mulVec_add, h1, add_comm]

/-- Helper: entrywise-to-Euclidean operator norm bound for `Matrix (Fin nC) (Fin p) ℝ`. -/
private lemma norm_toLp_mulVec_le_entry_sum {nC p : ℕ} (B : Matrix (Fin nC) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ≤ (∑ i : Fin nC, ∑ j : Fin p, |B i j|) * ‖v‖ := by
  have hcoord : ∀ i : Fin nC, |(B *ᵥ v.ofLp) i| ≤ (∑ j : Fin p, |B i j|) * ‖v‖ := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    calc |∑ j : Fin p, B i j * v.ofLp j|
        ≤ ∑ j : Fin p, |B i j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin p, |B i j| * |v.ofLp j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin p, |B i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le v j) (abs_nonneg _)
  have hl1 : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ≤ ∑ i : Fin nC, |(B *ᵥ v.ofLp) i| := by
    have hsum : WithLp.toLp 2 (B *ᵥ v.ofLp) =
        ∑ i : Fin nC, PiLp.single (2 : ENNReal) i ((B *ᵥ v.ofLp) i) := by
      apply WithLp.ofLp_injective 2; ext j; simp [WithLp.ofLp_sum]
    rw [hsum]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs])
  calc ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖
      ≤ ∑ i : Fin nC, |(B *ᵥ v.ofLp) i| := hl1
    _ ≤ ∑ i : Fin nC, (∑ j : Fin p, |B i j|) * ‖v‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin nC, ∑ j : Fin p, |B i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- Helper: tail multiplier bounds for `K ≥ K₀` with abstract column dimension `p`. -/
private lemma key_lemma_tail_mult_bound {n nR nC p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nR)}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nC)}
    (hr : ContDiff ℝ 2 r) (hc : ContDiff ℝ 2 c)
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (NStar : Matrix (Fin n) (Fin p) ℝ)
    (hiso : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (NStarᵀ *ᵥ v.ofLp)‖ = ‖T.starProjection v‖)
    {KSet : Set ℕ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin nC)} {muSeq omegaSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxLim : Tendsto xSeq (atTop ⊓ 𝓟 KSet) (𝓝 xStar))
    (hfull : IsFullRowRank (jacobianMatrix c xStar * NStar))
    (hlem4 : ∃ K₁ : ℕ, ∀ K ∈ KSet, K₁ ≤ K →
      ‖T.starProjection
        (gradient (fun z ↦ augLagrangian r c z (lamSeq K) (muSeq K)) (xSeq K))‖ ≤
        omegaSeq K) :
    ∃ K₀ : ℕ, ∃ κ₂₀ κ₃₀ : ℝ, 0 < κ₂₀ ∧ 0 < κ₃₀ ∧
      (∀ᶠ K in atTop ⊓ 𝓟 KSet,
        IsUnit ((jacobianMatrix c (xSeq K) * NStar) * (jacobianMatrix c (xSeq K) * NStar)ᵀ)) ∧
      (∀ K ∈ KSet, K₀ ≤ K →
        ‖leastSquaresMult r c NStar (xSeq K) - leastSquaresMult r c NStar xStar‖ ≤
          κ₃₀ * ‖xSeq K - xStar‖) ∧
      (∀ K ∈ KSet, K₀ ≤ K →
        ‖firstOrderMult c (xSeq K) (lamSeq K) (muSeq K) -
          leastSquaresMult r c NStar xStar‖ ≤
          κ₂₀ * omegaSeq K + κ₃₀ * ‖xSeq K - xStar‖) := by
  let F : Filter ℕ := atTop ⊓ 𝓟 KSet
  have hunit_ev : ∀ᶠ K in F,
      IsUnit ((jacobianMatrix c (xSeq K) * NStar) * (jacobianMatrix c (xSeq K) * NStar)ᵀ) :=
    hxLim.eventually (contDiffAt_leastSquaresMult hr hc NStar hfull).1
  let pinvBound : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    ∑ i : Fin nC, ∑ j : Fin p, |(rightPseudoinv (jacobianMatrix c z * NStar))ᵀ i j|
  have hpinv_cont : ContinuousAt pinvBound xStar :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (contDiffAt_rightPseudoinv_transpose_entry hc NStar hfull i j).continuousAt.abs
  let κ₂₀ : ℝ := pinvBound xStar + 1
  have hκ₂₀_pos : 0 < κ₂₀ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hpinv_ev : ∀ᶠ K in F, pinvBound (xSeq K) ≤ κ₂₀ :=
    (hxLim.eventually (hpinv_cont.eventually (gt_mem_nhds (lt_add_one _)))).mono fun _ h ↦ h.le
  obtain ⟨K₁, hK₁⟩ := hlem4
  have hlem4_ev : ∀ᶠ K in F,
      ‖T.starProjection
        (gradient (fun z ↦ augLagrangian r c z (lamSeq K) (muSeq K)) (xSeq K))‖ ≤
        omegaSeq K := by
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    exact ⟨K₁, fun K hge hK ↦ hK₁ K hK hge⟩
  obtain ⟨δ, hδ_pos, κ₃₀, hκ₃₀_pos, hlip⟩ := exists_lipschitz_leastSquaresMult hr hc NStar hfull
  have hall_ev := hunit_ev.and (hpinv_ev.and (hlem4_ev.and
    (hxLim.eventually (Metric.closedBall_mem_nhds xStar hδ_pos))))
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hall_ev
  obtain ⟨K₀, hK₀⟩ := hall_ev
  refine ⟨K₀, κ₂₀, κ₃₀, hκ₂₀_pos, hκ₃₀_pos, hunit_ev,
    fun K hK hKge ↦ hlip (xSeq K) (hK₀ K hKge hK).2.2.2, fun K hK hKge ↦ ?_⟩
  obtain ⟨huK, hpinvK, hprojK, hballK⟩ := hK₀ K hKge hK
  let gK := gradient (fun z ↦ augLagrangian r c z (lamSeq K) (muSeq K)) (xSeq K)
  have hdiff_eq := firstOrderMult_sub_leastSquaresMult_eq NStar
    (hr.differentiable two_ne_zero _) (hc.differentiable two_ne_zero _) (lamSeq K) (muSeq K) huK
  let BK : Matrix (Fin nC) (Fin p) ℝ := (rightPseudoinv (jacobianMatrix c (xSeq K) * NStar))ᵀ
  let wK : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (NStarᵀ *ᵥ gK.ofLp)
  have h1 : ‖firstOrderMult c (xSeq K) (lamSeq K) (muSeq K) -
      leastSquaresMult r c NStar (xSeq K)‖ ≤ κ₂₀ * omegaSeq K := by
    rw [hdiff_eq]
    calc ‖WithLp.toLp 2 (BK *ᵥ wK.ofLp)‖
        ≤ pinvBound (xSeq K) * ‖wK‖ := norm_toLp_mulVec_le_entry_sum BK wK
      _ = pinvBound (xSeq K) * ‖T.starProjection gK‖ := by rw [hiso gK]
      _ ≤ κ₂₀ * omegaSeq K := mul_le_mul hpinvK hprojK (norm_nonneg _) hκ₂₀_pos.le
  calc ‖firstOrderMult c (xSeq K) (lamSeq K) (muSeq K) - leastSquaresMult r c NStar xStar‖
      = ‖(firstOrderMult c (xSeq K) (lamSeq K) (muSeq K) - leastSquaresMult r c NStar (xSeq K)) +
          (leastSquaresMult r c NStar (xSeq K) - leastSquaresMult r c NStar xStar)‖ := by abel_nf
    _ ≤ ‖firstOrderMult c (xSeq K) (lamSeq K) (muSeq K) - leastSquaresMult r c NStar (xSeq K)‖ +
          ‖leastSquaresMult r c NStar (xSeq K) - leastSquaresMult r c NStar xStar‖ :=
          norm_add_le _ _
    _ ≤ κ₂₀ * omegaSeq K + κ₃₀ * ‖xSeq K - xStar‖ := add_le_add h1 (hlip (xSeq K) hballK)

/-- Helper: extend a tail ratio bound `a K ≤ C * b K` (`K₀ ≤ K`) over `K < K₀`. -/
private lemma prefix_ratio_bound {K₀ : ℕ} {KSet : Set ℕ} {a b : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (ha : ∀ K ∈ KSet, 0 ≤ a K) (hb : ∀ K ∈ KSet, 0 ≤ b K)
    (hzero : ∀ K ∈ KSet, b K = 0 → a K = 0) (htail : ∀ K ∈ KSet, K₀ ≤ K → a K ≤ C * b K) :
    ∃ κ : ℝ, C ≤ κ ∧ ∀ K ∈ KSet, a K ≤ κ * b K := by
  classical
  let S : Finset ℕ := (Finset.range K₀).filter (fun K ↦ K ∈ KSet)
  let ratio : ℕ → ℝ := fun K ↦ if b K = 0 then 0 else a K / b K
  have hr_nn : ∀ K ∈ KSet, 0 ≤ ratio K := fun K hK ↦ by
    dsimp only [ratio]; split_ifs <;> [exact le_rfl; exact div_nonneg (ha K hK) (hb K hK)]
  let κ : ℝ := C + ∑ K ∈ S, ratio K
  have hsum_nn : 0 ≤ ∑ K ∈ S, ratio K :=
    Finset.sum_nonneg fun K hKS ↦ hr_nn K (Finset.mem_filter.mp hKS).2
  refine ⟨κ, le_add_of_nonneg_right hsum_nn, fun K hK ↦ ?_⟩
  by_cases hKge : K₀ ≤ K
  · exact le_trans (htail K hK hKge)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) (hb K hK))
  · have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hKge), hK⟩
    by_cases hb0 : b K = 0
    · simp [hb0, hzero K hK hb0]
    · have hle_κ : ratio K ≤ κ := le_trans
        (Finset.single_le_sum (fun j hj ↦ hr_nn j (Finset.mem_filter.mp hj).2) hKS)
        (le_add_of_nonneg_left hC.le)
      have hr : ratio K = a K / b K := ite_eq_right_iff.mpr fun h ↦ absurd h hb0
      rwa [hr, div_le_iff₀ (lt_of_le_of_ne (hb K hK) (Ne.symm hb0))] at hle_κ

/-- Helper: enlarge tail constants `(κ₂₀, κ₃₀)` over the finite prefix `K < K₀` and deduce the
constraint-violation bound `(48)`. -/
private lemma key_lemma_prefix_extend {n nR nC m p : ℕ} (P : CNLSProblem n nR nC m)
    (NStar : Matrix (Fin n) (Fin p) ℝ)
    {KSet : Set ℕ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin nC)} {muSeq omegaSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmuPos : ∀ K ∈ KSet, 0 < muSeq K) (hω_nonneg : ∀ K ∈ KSet, 0 ≤ omegaSeq K)
    (hzero_imp : ∀ K ∈ KSet, omegaSeq K = 0 → xSeq K = xStar →
      firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) = leastSquaresMult P.r P.c NStar xStar)
    {K₀ : ℕ} {κ₂₀ κ₃₀ : ℝ} (hκ₂₀_pos : 0 < κ₂₀)
    (htail_ls : ∀ K ∈ KSet, K₀ ≤ K →
      ‖leastSquaresMult P.r P.c NStar (xSeq K) - leastSquaresMult P.r P.c NStar xStar‖ ≤
        κ₃₀ * ‖xSeq K - xStar‖)
    (htail_mult : ∀ K ∈ KSet, K₀ ≤ K →
      ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) -
        leastSquaresMult P.r P.c NStar xStar‖ ≤
        κ₂₀ * omegaSeq K + κ₃₀ * ‖xSeq K - xStar‖) :
    let lamStar := leastSquaresMult P.r P.c NStar xStar
    ∃ κ : ℝ, 0 < κ ∧
      (∀ K ∈ KSet, ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamStar‖ ≤
        κ * omegaSeq K + κ * ‖xSeq K - xStar‖) ∧
      (∀ K ∈ KSet,
        ‖leastSquaresMult P.r P.c NStar (xSeq K) - lamStar‖ ≤ κ * ‖xSeq K - xStar‖) ∧
      (∀ K ∈ KSet, ‖P.c (xSeq K)‖ ≤
        κ * (omegaSeq K / muSeq K) + κ * (‖xSeq K - xStar‖ / muSeq K) +
          ‖lamSeq K - lamStar‖ / muSeq K) := by
  let lamStar := leastSquaresMult P.r P.c NStar xStar
  have hC_pos : 0 < max κ₂₀ κ₃₀ := lt_of_lt_of_le hκ₂₀_pos (le_max_left _ _)
  obtain ⟨κ₁, hκ₁C, h1⟩ := prefix_ratio_bound (K₀ := K₀) hC_pos
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (fun K _ h0 ↦ by simp [sub_eq_zero.mp (norm_eq_zero.mp h0)])
    (fun K hK hKge ↦ le_trans (htail_ls K hK hKge)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  obtain ⟨κ₂, hκ₂C, h2⟩ := prefix_ratio_bound (K₀ := K₀) hC_pos
    (fun _ _ ↦ norm_nonneg _) (fun K hK ↦ add_nonneg (hω_nonneg K hK) (norm_nonneg _))
    (fun K hK h0 ↦ by
      have hω0 : omegaSeq K = 0 := by linarith [hω_nonneg K hK, norm_nonneg (xSeq K - xStar)]
      have hx0 : xSeq K = xStar := sub_eq_zero.mp (norm_eq_zero.mp (by linarith [hω0]))
      rw [hzero_imp K hK hω0 hx0, sub_self, norm_zero])
    (fun K hK hKge ↦ le_trans (htail_mult K hK hKge) (by
      rw [mul_add]; exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω_nonneg K hK))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
  let κ : ℝ := max κ₁ κ₂
  have hb46 : ∀ K ∈ KSet, ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamStar‖ ≤
      κ * omegaSeq K + κ * ‖xSeq K - xStar‖ := fun K hK ↦ by
    calc ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamStar‖
        ≤ κ₂ * (omegaSeq K + ‖xSeq K - xStar‖) := h2 K hK
      _ ≤ κ * (omegaSeq K + ‖xSeq K - xStar‖) := mul_le_mul_of_nonneg_right
          (le_max_right _ _) (add_nonneg (hω_nonneg K hK) (norm_nonneg _))
      _ = κ * omegaSeq K + κ * ‖xSeq K - xStar‖ := mul_add _ _ _
  refine ⟨κ, lt_of_lt_of_le hC_pos (le_trans hκ₁C (le_max_left _ _)), hb46,
    fun K hK ↦ le_trans (h1 K hK) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun K hK ↦ ?_⟩
  have hμ_pos := hmuPos K hK
  have hc_eq : P.c (xSeq K) =
      (muSeq K)⁻¹ • (firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamSeq K) := by
    rw [firstOrderMult_apply, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hμ_pos)]
  have htri : ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamSeq K‖ ≤
      ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamStar‖ + ‖lamSeq K - lamStar‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le
      (firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamStar) (lamSeq K - lamStar)
  calc ‖P.c (xSeq K)‖
      = ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamSeq K‖ / muSeq K := by
        rw [hc_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), inv_mul_eq_div]
    _ ≤ ((κ * omegaSeq K + κ * ‖xSeq K - xStar‖) + ‖lamSeq K - lamStar‖) / muSeq K :=
        div_le_div_of_nonneg_right (htri.trans (add_le_add (hb46 K hK) le_rfl)) hμ_pos.le
    _ = κ * (omegaSeq K / muSeq K) + κ * (‖xSeq K - xStar‖ / muSeq K) +
          ‖lamSeq K - lamStar‖ / muSeq K := by ring

/-- Helper: when `c(x_*) = 0`, pass to the limit along `atTop ⊓ 𝓟 KSet` to obtain multiplier
convergence and first-order criticality of `(x_*, λ_*)`. -/
private lemma key_lemma_limit_criticality {n nR nC m p : ℕ} (P : CNLSProblem n nR nC m)
    (NStar : Matrix (Fin n) (Fin p) ℝ)
    {KSet : Set ℕ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin nC)} {muSeq omegaSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {κ : ℝ}
    (hc2 : FunctionsC2 P.r P.c)
    (hxStarMem : xStar ∈ linearPolyhedron P.A P.b P.l P.u)
    (hxLim : Tendsto xSeq (atTop ⊓ 𝓟 KSet) (𝓝 xStar)) (hKInf : KSet.Infinite)
    (hcrit : ∀ K ∈ KSet,
      ‖Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
          (xSeq K - gradient (fun z ↦ augLagrangian P.r P.c z (lamSeq K) (muSeq K)) (xSeq K)) -
        xSeq K‖ ≤ omegaSeq K)
    (hωLim : Tendsto omegaSeq (atTop ⊓ 𝓟 KSet) (𝓝 0))
    (hbound46 : ∀ K ∈ KSet, ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) -
        leastSquaresMult P.r P.c NStar xStar‖ ≤ κ * omegaSeq K + κ * ‖xSeq K - xStar‖)
    (hbound47 : ∀ K ∈ KSet,
      ‖leastSquaresMult P.r P.c NStar (xSeq K) - leastSquaresMult P.r P.c NStar xStar‖ ≤
        κ * ‖xSeq K - xStar‖)
    (hcStar : P.c xStar = 0) :
    let lamStar := leastSquaresMult P.r P.c NStar xStar
    IsCriticalPoint P xStar lamStar ∧
      Tendsto (fun K ↦ firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K))
        (atTop ⊓ 𝓟 KSet) (𝓝 lamStar) ∧
      Tendsto (fun K ↦ leastSquaresMult P.r P.c NStar (xSeq K))
        (atTop ⊓ 𝓟 KSet) (𝓝 lamStar) := by
  let lamStar := leastSquaresMult P.r P.c NStar xStar
  let F : Filter ℕ := atTop ⊓ 𝓟 KSet
  have : F.NeBot := neBot_atTop_inf_principal_of_infinite hKInf
  have hrDiff : ∀ z, DifferentiableAt ℝ P.r z := hc2.1.differentiable two_ne_zero
  have hcDiff : ∀ z, DifferentiableAt ℝ P.c z := hc2.2.differentiable two_ne_zero
  have hmemK : ∀ᶠ K in F, K ∈ KSet := Filter.mem_inf_of_right (Filter.mem_principal_self KSet)
  have hlamBar_lim : Tendsto (fun K ↦ firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K))
      F (𝓝 lamStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum : Tendsto (fun K ↦ κ * omegaSeq K + κ * ‖xSeq K - xStar‖) F (𝓝 0) := by
      simpa using
        (hωLim.const_mul κ).add ((tendsto_iff_norm_sub_tendsto_zero.mp hxLim).const_mul κ)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [hmemK] with K hK; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound46 K hK
  have hlamLS_lim : Tendsto (fun K ↦ leastSquaresMult P.r P.c NStar (xSeq K)) F (𝓝 lamStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum : Tendsto (fun K ↦ κ * ‖xSeq K - xStar‖) F (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hxLim).const_mul κ
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [hmemK] with K hK; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound47 K hK
  let gSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun K ↦
    gradient (fun z ↦ augLagrangian P.r P.c z (lamSeq K) (muSeq K)) (xSeq K)
  have hgLim : Tendsto gSeq F
      (𝓝 (gradient (fun z ↦ lagrangian P.r P.c z lamStar) xStar)) := by
    have hcoordLim : ∀ j : Fin n, Tendsto (fun K ↦ gSeq K j) F
        (𝓝 (gradient (fun z ↦ lagrangian P.r P.c z lamStar) xStar j)) := fun j ↦ by
      have hrew : (fun K ↦ gSeq K j) = fun K ↦ gradient (lsObj P.r) (xSeq K) j +
          ∑ i : Fin nC, jacobianMatrix P.c (xSeq K) i j *
            firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) i := by
        ext K; dsimp only [gSeq]
        rw [gradient_augLagrangian (hrDiff _) (hcDiff _), gradient_lsObj (hrDiff _)]
        simp [Matrix.mulVec, dotProduct]
      have hstar : gradient (fun z ↦ lagrangian P.r P.c z lamStar) xStar j =
          gradient (lsObj P.r) xStar j +
            ∑ i : Fin nC, jacobianMatrix P.c xStar i j * lamStar i := by
        rw [gradient_lagrangian (hrDiff _) (hcDiff _), gradient_lsObj (hrDiff _)]
        simp [Matrix.mulVec, dotProduct]
      rw [hrew, hstar]
      refine Tendsto.add
        ((contDiffAt_gradient_lsObj_coord hc2.1 xStar j).continuousAt.tendsto.comp hxLim)
        (tendsto_finsetSum _ fun i _ ↦ Tendsto.mul
          ((contDiffAt_jacobianMatrix_entry hc2.2 xStar i j).continuousAt.tendsto.comp hxLim)
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin nC ↦ ℝ) i).continuous.tendsto _).comp
            hlamBar_lim))
    let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
    change Tendsto (fun K ↦ e (fun j ↦ gSeq K j)) F
      (𝓝 (e (fun j ↦ gradient (fun z ↦ lagrangian P.r P.c z lamStar) xStar j)))
    exact (e.continuous.tendsto _).comp (tendsto_pi_nhds.mpr hcoordLim)
  let Ω := linearPolyhedron P.A P.b P.l P.u
  have hprojLim := ((Optimization.continuous_metricProj Ω).continuousAt.tendsto.comp
    (hxLim.sub hgLim)).sub hxLim
  have hprojZero : Tendsto (fun K ↦ Optimization.metricProj Ω (xSeq K - gSeq K) - xSeq K) F
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero_norm' ?_ hωLim
    filter_upwards [hmemK] with K hK; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hcrit K hK
  exact ⟨⟨hxStarMem, hcStar, sub_eq_zero.mp (tendsto_nhds_unique hprojLim hprojZero)⟩,
    hlamBar_lim, hlamLS_lim⟩

/-- **Lemma 6**: uniform multiplier and constraint-violation bounds
for all `K ∈ KSet`, eventual invertibility of `(C(x_K) N_*)(C(x_K) N_*)ᵀ`, and first-order
criticality of `(x_*, λ_*)` whenever `c(x_*) = 0` (strictly generalizing the paper statement by
omitting the redundant `IteratesDomainBounded` and monotonicity of `(μ_K)` hypotheses once
`hxLim` and `hmuPos` are given). -/
theorem lemma_key_lemma {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    {KSet : Set ℕ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin nC)} {muSeq omegaSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hc2 : FunctionsC2 P.r P.c)
    (hfeas : FeasibleLinearCons P.A P.b P.l P.u)
    (hxMem : ∀ K ∈ KSet, xSeq K ∈ linearPolyhedron P.A P.b P.l P.u)
    (hxLim : Tendsto xSeq (atTop ⊓ 𝓟 KSet) (𝓝 xStar))
    (hKInf : KSet.Infinite)
    (hcq : CQNullSpaceJacobian P.c P.A P.l P.u xStar)
    (hmuPos : ∀ K ∈ KSet, 0 < muSeq K)
    (hcrit : ∀ K ∈ KSet,
      ‖Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
          (xSeq K - gradient (fun z ↦ augLagrangian P.r P.c z (lamSeq K) (muSeq K)) (xSeq K)) -
        xSeq K‖ ≤ omegaSeq K)
    (hωLim : Tendsto omegaSeq (atTop ⊓ 𝓟 KSet) (𝓝 0)) :
    let NStar := tangentOrthonormalMatrix P.A P.l P.u xStar
    let lamStar := leastSquaresMult P.r P.c NStar xStar
    (∃ κ₂ κ₃ : ℝ, 0 < κ₂ ∧ 0 < κ₃ ∧
      (∀ K ∈ KSet,
        ‖firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) - lamStar‖ ≤
          κ₂ * omegaSeq K + κ₃ * ‖xSeq K - xStar‖) ∧
      (∀ K ∈ KSet,
        ‖leastSquaresMult P.r P.c NStar (xSeq K) - lamStar‖ ≤ κ₃ * ‖xSeq K - xStar‖) ∧
      (∀ K ∈ KSet,
        ‖P.c (xSeq K)‖ ≤
          κ₂ * (omegaSeq K / muSeq K) + κ₃ * (‖xSeq K - xStar‖ / muSeq K) +
            ‖lamSeq K - lamStar‖ / muSeq K)) ∧
    (∀ᶠ K in atTop ⊓ 𝓟 KSet,
      IsUnit ((jacobianMatrix P.c (xSeq K) * NStar) * (jacobianMatrix P.c (xSeq K) * NStar)ᵀ)) ∧
    (P.c xStar = 0 →
      IsCriticalPoint P xStar lamStar ∧
      Tendsto (fun K ↦ firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K))
        (atTop ⊓ 𝓟 KSet) (𝓝 lamStar) ∧
      Tendsto (fun K ↦ leastSquaresMult P.r P.c NStar (xSeq K))
        (atTop ⊓ 𝓟 KSet) (𝓝 lamStar)) := by
  dsimp only
  let NStar := tangentOrthonormalMatrix P.A P.l P.u xStar
  let lamStar := leastSquaresMult P.r P.c NStar xStar
  have : (atTop ⊓ 𝓟 KSet).NeBot := neBot_atTop_inf_principal_of_infinite hKInf
  have hxStarMem : xStar ∈ linearPolyhedron P.A P.b P.l P.u :=
    (isClosed_linearPolyhedron P.A P.b P.l P.u).mem_of_tendsto hxLim
      (Filter.eventually_inf_principal.mpr (Eventually.of_forall hxMem))
  have hfull : IsFullRowRank (jacobianMatrix P.c xStar * NStar) :=
    (cqNullSpaceJacobian_iff_isFullRowRank P.c P.A P.l P.u xStar).mp hcq
  have huStar := Optimization.isUnit_mul_transpose_of_injective hfull
  obtain ⟨K₀, κ₂₀, κ₃₀, hκ₂₀_pos, _, hunit_ev, htail_ls, htail_mult⟩ :=
    key_lemma_tail_mult_bound hc2.1 hc2.2 (tangentSubspace P.A P.l P.u xStar) NStar
      (norm_transpose_tangentOrthonormalMatrix_mulVec P.A P.l P.u xStar) hxLim hfull
      (lemma_bound_proj_algrad_sol_nullspace hxMem hxLim hcrit hωLim)
  have hzero_imp : ∀ K ∈ KSet, omegaSeq K = 0 → xSeq K = xStar →
      firstOrderMult P.c (xSeq K) (lamSeq K) (muSeq K) = lamStar := by
    intro K hK hω0 hxEq
    let gK := gradient (fun z ↦ augLagrangian P.r P.c z (lamSeq K) (muSeq K)) xStar
    have hprojEq : Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
        (xStar - gK) = xStar := by
      have hle0 := hcrit K hK; rw [hω0, hxEq] at hle0
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
    have hnc : -gK ∈ Optimization.normalCone (linearPolyhedron P.A P.b P.l P.u) xStar := by
      have hvar := (Optimization.eq_metricProj_iff hfeas
        (isClosed_linearPolyhedron P.A P.b P.l P.u)
        (convex_linearPolyhedron P.A P.b P.l P.u)).mp hprojEq.symm
      rw [Optimization.mem_normalCone_iff]
      exact ⟨hvar.1, fun y hy ↦ by simpa only [sub_sub_cancel_left] using hvar.2 y hy⟩
    have horth : gK ∈ (tangentSubspace P.A P.l P.u xStar)ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
        have h0 := inner_eq_zero_of_mem_normalCone_of_mem_tangentSubspace hxStarMem hnc hw
        rwa [inner_neg_left, neg_eq_zero, real_inner_comm] at h0
    have hNtg0 : NStarᵀ *ᵥ gK.ofLp = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp (by
      rw [norm_transpose_tangentOrthonormalMatrix_mulVec,
        (Submodule.starProjection_apply_eq_zero_iff _).mpr horth, norm_zero]))
    have hdiff := firstOrderMult_sub_leastSquaresMult_eq NStar
      (hc2.1.differentiable two_ne_zero _) (hc2.2.differentiable two_ne_zero _)
      (lamSeq K) (muSeq K) huStar
    rw [hxEq]; apply sub_eq_zero.mp
    change firstOrderMult P.c xStar (lamSeq K) (muSeq K) - lamStar = 0
    rw [hdiff, hNtg0, mulVec_zero, WithLp.toLp_zero]
  obtain ⟨κ, hκ_pos, hbound46, hbound47, hbound48⟩ :=
    key_lemma_prefix_extend P NStar hmuPos (fun K hK ↦ le_trans (norm_nonneg _) (hcrit K hK))
      hzero_imp hκ₂₀_pos htail_ls htail_mult
  exact ⟨⟨κ, κ, hκ_pos, hκ_pos, hbound46, hbound47, hbound48⟩, hunit_ev,
    key_lemma_limit_criticality P NStar hc2 hxStarMem hxLim hKInf hcrit hωLim hbound46 hbound47⟩

end Lemma6

/-! ### 2. Theorem 3 Case-1 Counterexample (`0 < μ₀ ≤ 1`), Repaired Theorem 3, and Non-Vacuity -/

section Theorem3AndWitnesses

/-- **Case-1 Erratum on Theorem 3**: under the paper's
stated condition `0 < μ₀` (without `1 < μ₀`), there exists a concrete problem `P`, parameter bundle
`params` with `μ₀ = 1/2`, and Algorithm 1 trace `tr` satisfying all standing and local hypotheses
of Theorem 3 (including `FunctionsC2`, `FullRowRankA`, `FeasibleLinearCons`, `FullRankActive`,
`IteratesDomainBounded`, convergence to `x_*`, `CQNullSpaceJacobian`, and non-termination), yet
`c(x_*) ≠ 0` and `(x_*, λ_*)` fails to be a critical point. -/
theorem theorem3_mu0_le_one_counterexample :
    ∃ (P : CNLSProblem 1 1 1 0) (params : OuterALParams) (tr : OuterALTrace P params)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      params.mu0 = 1 / 2 ∧
      FunctionsC2 P.r P.c ∧
      FullRowRankA P.A ∧
      FeasibleLinearCons P.A P.b P.l P.u ∧
      FullRankActive P.A P.b P.l P.u ∧
      IteratesDomainBounded tr.xSeq ∧
      Tendsto tr.xSeq atTop (𝓝 xStar) ∧
      CQNullSpaceJacobian P.c P.A P.l P.u xStar ∧
      (∀ K : ℕ, ¬ tr.isStoppingIterate K) ∧
      P.c xStar ≠ 0 ∧
      ¬ IsCriticalPoint P xStar
        (leastSquaresMult P.r P.c (tangentOrthonormalMatrix P.A P.l P.u xStar) xStar) := by
  let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let P : CNLSProblem 1 1 1 0 :=
    { r := fun x ↦ x, c := fun x ↦ x - c₀, A := 0, b := 0
      l := fun _ ↦ ((-2 : ℝ) : EReal), u := fun _ ↦ ((2 : ℝ) : EReal) }
  let params : OuterALParams :=
    { mu0 := 1 / 2, tau := 2, omega := 1, eta := 1, kappaOmega := 1, kappaEta := 1, betaOmega := 1,
      betaEta := 1, omegaStar := (10 : ℝ) ^ (-5 : ℤ), etaStar := (10 : ℝ) ^ (-6 : ℤ),
      mu0_pos := by norm_num, one_lt_tau := by norm_num, omega_pos := by norm_num,
      eta_pos := by norm_num, kappaOmega_pos := by norm_num, kappaEta_pos := by norm_num,
      betaOmega_pos := by norm_num, betaEta_pos := by norm_num, omegaStar_pos := by positivity,
      etaStar_pos := by positivity }
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ linearPolyhedron P.A P.b P.l P.u :=
    ⟨funext fun i ↦ i.elim0, fun _ ↦ ⟨EReal.coe_le_coe_iff.mpr (by norm_num),
      EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩
  have hc0_norm : ‖P.c 0‖ = 1 / 2 := by rw [EuclideanSpace.norm_eq]; simp [P, c₀]
  have hpow_ge : ∀ K : ℕ, (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := fun K ↦ by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := K + 1)]
  have hlin_le_pow : ∀ K : ℕ, ((K + 1 : ℕ) : ℝ) / 4 ≤ (2 : ℝ) ^ (K + 1) := fun K ↦ by
    have hreal : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (K + 1)]
  have hr_diff : ∀ z, DifferentiableAt ℝ P.r z := fun _ ↦ differentiableAt_id
  have hc_c2 : ContDiff ℝ 2 P.c := contDiff_id.sub contDiff_const
  have hJc : ∀ z, jacobianMatrix P.c z = 1 := fun z ↦ by
    have h0 := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const c₀ z)
    have h : HasFDerivAt P.c (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) - 0) z :=
      h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hfd : fderiv ℝ P.c z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      simpa only [sub_zero] using h.fderiv
    ext i j; fin_cases i; fin_cases j; simp [jacobianMatrix_apply, hfd]
  let tr : OuterALTrace P params :=
    { xStartSeq := fun _ ↦ 0, xSeq := fun _ ↦ 0
      lamSeq := fun K ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -((K : ℝ) / 4))
      muSeq := fun _ ↦ 1 / 2, omegaSeq := fun K ↦ (2 : ℝ) ^ (K + 1)
      etaSeq := fun K ↦ (2 : ℝ) ^ (K + 1), xStartSeq_zero_mem := h0_mem, muSeq_zero := rfl
      omegaSeq_zero := by norm_num [params], etaSeq_zero := by norm_num [params]
      xSeq_mem := fun _ ↦ h0_mem
      criticality_test := fun K ↦ by
        let g := gradient (fun z ↦ augLagrangian P.r P.c z
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ -((K : ℝ) / 4))) (1 / 2)) 0
        have hproj : ‖Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u) (0 - g) - 0‖ ≤
            ‖g‖ := by
          have hlip := (Optimization.lipschitzWith_one_metricProj
            (linearPolyhedron P.A P.b P.l P.u)).norm_sub_le (0 - g) 0
          rw [Optimization.metricProj_eq_self h0_mem] at hlip; simpa using hlip
        have hg_eq : g = WithLp.toLp 2 (fun _ : Fin 1 ↦ -(((K + 1 : ℕ) : ℝ) / 4)) := by
          dsimp only [g]
          rw [gradient_augLagrangian (hr_diff 0) (hc_c2.differentiable two_ne_zero 0), hJc 0]
          apply WithLp.ofLp_injective 2; ext i; fin_cases i
          simp [P, c₀, firstOrderMult_apply]; ring
        have hg_norm : ‖g‖ = ((K + 1 : ℕ) : ℝ) / 4 := by
          rw [hg_eq, EuclideanSpace.norm_eq]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Real.norm_eq_abs, abs_neg]
          rw [abs_of_nonneg (by positivity), Real.sqrt_sq (by positivity)]
        exact le_trans hproj (hg_norm ▸ hlin_le_pow K)
      xStartSeq_succ := fun K ↦ by rw [hc0_norm, ite_eq_left_iff.mpr fun h ↦ absurd (hpow_ge K) h]
      lamSeq_succ := fun K ↦ by
        rw [hc0_norm, ite_eq_left_iff.mpr fun h ↦ absurd (hpow_ge K) h]
        apply WithLp.ofLp_injective 2; ext i; fin_cases i
        simp [P, c₀, firstOrderMult_apply]; ring
      muSeq_succ := fun K ↦ by rw [hc0_norm, ite_eq_left_iff.mpr fun h ↦ absurd (hpow_ge K) h]
      omegaSeq_succ := fun K ↦ by
        rw [hc0_norm, ite_eq_left_iff.mpr fun h ↦ absurd (hpow_ge K) h]
        simp only [params, Real.rpow_neg_one, inv_div, div_one, pow_succ]
      etaSeq_succ := fun K ↦ by
        rw [hc0_norm, ite_eq_left_iff.mpr fun h ↦ absurd (hpow_ge K) h]
        simp only [params, Real.rpow_neg_one, inv_div, div_one, pow_succ] }
  refine ⟨P, params, tr, 0, rfl, ⟨contDiff_id, hc_c2⟩, ?_, ⟨0, h0_mem⟩, ?_, ?_,
    tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; exact funext fun i ↦ i.elim0
  · intro x _ u₁ u₂ heq
    ext (i | k)
    · exact i.elim0
    · have h0 := congrFun heq k.1
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h0
      have huniq : ∀ j : {i : Fin 1 // i ∈ activeBounds P.l P.u x}, j = k := fun j ↦
        Subtype.ext (Subsingleton.elim j.1 k.1)
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at h0
      · simpa [augmentedConstraintMatrix_inr] using h0
      all_goals first
        | exact fun j _ hjk ↦ absurd (huniq j) hjk
        | exact fun hk ↦ absurd (Finset.mem_univ k) hk
  · exact (iteratesDomainBounded_iff _).mpr
      ⟨{0}, isClosed_singleton, Bornology.isBounded_singleton, fun _ ↦ rfl⟩
  · rw [cqNullSpaceJacobian_iff_isFullRowRank, hJc 0, Matrix.one_mul]
    intro u₁ u₂ heq
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (u₁ - u₂)
    have hvT : v ∈ tangentSubspace P.A P.l P.u (0 : EuclideanSpace ℝ (Fin 1)) := by
      refine mem_tangentSubspace_iff.mpr ⟨funext fun i ↦ i.elim0, fun i hi ↦ ?_⟩
      rw [mem_activeBounds_iff] at hi; rcases hi with h | h <;>
        (simp only [P, Pi.zero_apply, WithLp.ofLp_zero, EReal.coe_eq_coe_iff] at h
         norm_num at h)
    have hnorm0 : ‖v‖ = 0 := by
      rw [← Submodule.starProjection_eq_self_iff.mpr hvT,
        ← norm_transpose_tangentOrthonormalMatrix_mulVec, show v.ofLp = u₁ - u₂ from rfl,
        mulVec_sub, heq, sub_self, WithLp.toLp_zero, norm_zero]
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))
  · intro K hstop; rw [OuterALTrace.isStoppingIterate_iff] at hstop
    have hle : ‖P.c 0‖ ≤ (10 : ℝ) ^ (-6 : ℤ) := hstop.2
    rw [hc0_norm] at hle; norm_num at hle
  · intro hc0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc0; simp [P, c₀] at h0
  · intro hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc.2.1; simp [P, c₀] at h0

namespace OuterALTrace

/-- Helper: once `‖c(x_K)‖ ≤ η_K` holds for `K ≥ K₀`, `μ_K` remains constant. -/
private lemma muSeq_const_of_eventually_le {n nR nC m : ℕ} {P : CNLSProblem n nR nC m}
    {params : OuterALParams} (tr : OuterALTrace P params) {K₀ : ℕ}
    (hK₀ : ∀ K ≥ K₀, ‖P.c (tr.xSeq K)‖ ≤ tr.etaSeq K) (j : ℕ) :
    tr.muSeq (K₀ + j) = tr.muSeq K₀ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, tr.muSeq_succ (K₀ + j),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hK₀ _ (Nat.le_add_right K₀ j)) h), ih]

/-- Helper: geometric-tail convergence `s(K₀ + j + 1) = s(K₀ + j) * μ^(-β) → 0`. -/
private lemma tendsto_geom_tail {s : ℕ → ℝ} (K₀ : ℕ) {μ β : ℝ}
    (hμ : 1 < μ) (hβ : 0 < β) (hrec : ∀ j : ℕ, s (K₀ + j + 1) = s (K₀ + j) * μ ^ (-β)) :
    Tendsto s atTop (𝓝 0) := by
  let q : ℝ := μ ^ (-β)
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos (zero_lt_one.trans hμ) _).le
  have hq1 : q < 1 := by simpa [q] using Real.rpow_lt_rpow_of_exponent_lt hμ (neg_lt_zero.mpr hβ)
  have hpow : ∀ j : ℕ, s (K₀ + j) = s K₀ * q ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, hrec j, ih, pow_succ]; ring
  rw [← tendsto_add_atTop_iff_nat K₀]
  have hrew : (fun j ↦ s (j + K₀)) = fun j ↦ s K₀ * q ^ j := by ext j; rw [Nat.add_comm, hpow j]
  rw [hrew]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (s K₀)

/-- Helper: unbounded monotone `μ_K` diverges to `atTop`. -/
private lemma tendsto_muSeq_atTop_of_not_bddAbove {n nR nC m : ℕ} {P : CNLSProblem n nR nC m}
    {params : OuterALParams} (tr : OuterALTrace P params) (hnb : ¬ BddAbove (Set.range tr.muSeq)) :
    Tendsto tr.muSeq atTop atTop :=
  tr.monotone_muSeq.tendsto_atTop_atTop fun b ↦ by
    by_contra h; push Not at h; exact hnb ⟨b, by rintro _ ⟨K, rfl⟩; exact (h K).le⟩

/-- If the penalty sequence `(μ_K)` is bounded above, then eventually `‖c(x_K)‖ ≤ η_K`. -/
theorem eventually_norm_c_le_etaSeq_of_bddAbove {n nR nC m : ℕ}
    {P : CNLSProblem n nR nC m} {params : OuterALParams} (tr : OuterALTrace P params)
    (hbdd : BddAbove (Set.range tr.muSeq)) :
    ∀ᶠ K in atTop, ‖P.c (tr.xSeq K)‖ ≤ tr.etaSeq K := by
  obtain ⟨M, hM⟩ := hbdd
  let jCount : ℕ → ℕ := Nat.rec 0 fun K acc ↦
    if ‖P.c (tr.xSeq K)‖ ≤ tr.etaSeq K then acc else acc + 1
  have hmu_eq : ∀ K : ℕ, tr.muSeq K = params.tau ^ (jCount K) * params.mu0 := fun K ↦ by
    induction K with
    | zero => simp [jCount, tr.muSeq_zero]
    | succ K ih =>
      rw [tr.muSeq_succ K]
      change (if ‖P.c (tr.xSeq K)‖ ≤ tr.etaSeq K then tr.muSeq K else params.tau * tr.muSeq K) =
        params.tau ^ (if ‖P.c (tr.xSeq K)‖ ≤ tr.etaSeq K then jCount K else jCount K + 1) *
          params.mu0
      split_ifs <;> [exact ih; (rw [ih, pow_succ']; ring)]
  have hj_mono : Monotone jCount := monotone_nat_of_le_succ fun K ↦ by
    change jCount K ≤ if ‖P.c (tr.xSeq K)‖ ≤ tr.etaSeq K then jCount K else jCount K + 1
    split_ifs <;> omega
  by_contra hnot; rw [Filter.eventually_atTop] at hnot; push Not at hnot
  have hj_unbdd : ∀ N : ℕ, ∃ K : ℕ, N ≤ jCount K := fun N ↦ by
    induction N with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨K, hK⟩ := ih; obtain ⟨K', hKK', hfail⟩ := hnot K
      have hsucc : jCount (K' + 1) = jCount K' + 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hfail)
      exact ⟨K' + 1, by have hle := hj_mono hKK'; omega⟩
  have hpow_top : Tendsto (fun N : ℕ ↦ params.tau ^ N * params.mu0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt params.one_lt_tau).atTop_mul_const params.mu0_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow_top.eventually_gt_atTop M)
  obtain ⟨K, hK⟩ := hj_unbdd N
  have hle1 : params.tau ^ N * params.mu0 ≤ params.tau ^ (jCount K) * params.mu0 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ params.one_lt_tau.le hK) params.mu0_pos.le
  have hle2 : tr.muSeq K ≤ M := hM ⟨K, rfl⟩
  rw [hmu_eq K] at hle2; linarith [hN N le_rfl]

/-- If `1 < μ₀` and `(μ_K)` is bounded above, then `η_K → 0`. -/
theorem tendsto_etaSeq_zero_of_bddAbove {n nR nC m : ℕ}
    {P : CNLSProblem n nR nC m} {params : OuterALParams} (tr : OuterALTrace P params)
    (hmu0 : 1 < params.mu0) (hbdd : BddAbove (Set.range tr.muSeq)) :
    Tendsto tr.etaSeq atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (tr.eventually_norm_c_le_etaSeq_of_bddAbove hbdd)
  refine tendsto_geom_tail K₀
    (lt_of_lt_of_le hmu0 (tr.muSeq_zero ▸ tr.monotone_muSeq (Nat.zero_le K₀)))
    params.betaEta_pos fun j ↦ ?_
  rw [tr.etaSeq_succ (K₀ + j),
    ite_eq_left_iff.mpr (fun h ↦ absurd (hK₀ _ (Nat.le_add_right K₀ j)) h),
    show K₀ + j + 1 = K₀ + (j + 1) by omega, muSeq_const_of_eventually_le tr hK₀]

/-- If `1 < μ₀`, then the criticality tolerance sequence satisfies `ω_K → 0`. -/
theorem tendsto_omegaSeq_zero {n nR nC m : ℕ}
    {P : CNLSProblem n nR nC m} {params : OuterALParams} (tr : OuterALTrace P params)
    (hmu0 : 1 < params.mu0) :
    Tendsto tr.omegaSeq atTop (𝓝 0) := by
  by_cases hbdd : BddAbove (Set.range tr.muSeq)
  · obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (tr.eventually_norm_c_le_etaSeq_of_bddAbove hbdd)
    refine tendsto_geom_tail K₀
      (lt_of_lt_of_le hmu0 (tr.muSeq_zero ▸ tr.monotone_muSeq (Nat.zero_le K₀)))
      params.betaOmega_pos fun j ↦ ?_
    rw [tr.omegaSeq_succ (K₀ + j),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hK₀ _ (Nat.le_add_right K₀ j)) h),
      show K₀ + j + 1 = K₀ + (j + 1) by omega, muSeq_const_of_eventually_le tr hK₀]
  · have hmuTop := tendsto_muSeq_atTop_of_not_bddAbove tr hbdd
    have hreset_lim :
        Tendsto (fun K ↦ params.omega * (tr.muSeq K) ^ (-params.kappaOmega)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_rpow_neg_atTop params.kappaOmega_pos).comp hmuTop).const_mul params.omega
    let q : ℝ := params.mu0 ^ (-params.betaOmega)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos params.mu0_pos _
    have hq_lt : q < 1 := by
      simpa [q] using Real.rpow_lt_rpow_of_exponent_lt hmu0
        (show -params.betaOmega < 0 by linarith [params.betaOmega_pos])
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hreset_lim.eventually (gt_mem_nhds hε))
    have hgeom : Tendsto (fun k : ℕ ↦ tr.omegaSeq K₁ * q ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul (tr.omegaSeq K₁)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hgeom.eventually (gt_mem_nhds hε))
    have hind : ∀ k : ℕ,
        tr.omegaSeq (K₁ + k) ≤ tr.omegaSeq K₁ * q ^ k ∨ tr.omegaSeq (K₁ + k) < ε := fun k ↦ by
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [← Nat.add_assoc, tr.omegaSeq_succ (K₁ + k)]
        split_ifs
        · have hrpow_le : (tr.muSeq (K₁ + k + 1)) ^ (-params.betaOmega) ≤ q :=
            Real.rpow_le_rpow_of_nonpos params.mu0_pos
              (tr.muSeq_zero ▸ tr.monotone_muSeq (Nat.zero_le _))
              (by linarith [params.betaOmega_pos])
          have hstep : tr.omegaSeq (K₁ + k) * (tr.muSeq (K₁ + k + 1)) ^ (-params.betaOmega) ≤
              tr.omegaSeq (K₁ + k) * q :=
            mul_le_mul_of_nonneg_left hrpow_le (tr.omegaSeq_pos _).le
          rcases ih with hle | hlt
          · left; calc tr.omegaSeq (K₁ + k) * (tr.muSeq (K₁ + k + 1)) ^ (-params.betaOmega)
                ≤ tr.omegaSeq (K₁ + k) * q := hstep
              _ ≤ (tr.omegaSeq K₁ * q ^ k) * q := mul_le_mul_of_nonneg_right hle hq_pos.le
              _ = tr.omegaSeq K₁ * q ^ (k + 1) := by rw [pow_succ]; ring
          · right; calc tr.omegaSeq (K₁ + k) * (tr.muSeq (K₁ + k + 1)) ^ (-params.betaOmega)
                ≤ tr.omegaSeq (K₁ + k) * q := hstep
              _ < ε * q := mul_lt_mul_of_pos_right hlt hq_pos
              _ < ε := by nlinarith
        · right; exact hK₁ (K₁ + k + 1) (by omega)
    refine ⟨K₁ + N, fun K hK ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (tr.omegaSeq_pos K), show K = K₁ + (K - K₁) by omega]
    rcases hind (K - K₁) with hle | hlt
    · exact lt_of_le_of_lt hle (hN (K - K₁) (by omega))
    · exact hlt

end OuterALTrace

/-- **Theorem 3 (repaired for `1 < μ₀`)**:
under Assumptions 1, 3, 9 and `1 < params.mu0`, any limit point `x_*` of a subsequence
`(x_K)_{K ∈ KSet}` of an Algorithm 1 trace satisfies `c(x_*) = 0`, all three inequalities of
Lemma 6 for every `K ∈ KSet` (plus eventual invertibility of `(C(x_K) N_*)(C(x_K) N_*)ᵀ`),
first-order criticality `IsCriticalPoint P x_* λ_*`, and convergence `λ̄_K → λ_*`, `λ(x_K) → λ_*`
(strictly generalizing the paper statement by omitting `IteratesDomainBounded` once `hxLim` is
given; see `IteratesDomainBounded.exists_convergent_subseq` for subsequence extraction). -/
theorem theo_global_convergence_traulls {n nR nC m : ℕ} (P : CNLSProblem n nR nC m)
    {params : OuterALParams} {KSet : Set ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hc2 : FunctionsC2 P.r P.c)
    (hfeas : FeasibleLinearCons P.A P.b P.l P.u)
    (hmu0 : 1 < params.mu0)
    (tr : OuterALTrace P params)
    (hKInf : KSet.Infinite)
    (hxLim : Tendsto tr.xSeq (atTop ⊓ 𝓟 KSet) (𝓝 xStar))
    (hcq : CQNullSpaceJacobian P.c P.A P.l P.u xStar) :
    let NStar := tangentOrthonormalMatrix P.A P.l P.u xStar
    let lamStar := leastSquaresMult P.r P.c NStar xStar
    P.c xStar = 0 ∧
    (∃ κ₂ κ₃ : ℝ, 0 < κ₂ ∧ 0 < κ₃ ∧
      (∀ K ∈ KSet,
        ‖firstOrderMult P.c (tr.xSeq K) (tr.lamSeq K) (tr.muSeq K) - lamStar‖ ≤
          κ₂ * tr.omegaSeq K + κ₃ * ‖tr.xSeq K - xStar‖) ∧
      (∀ K ∈ KSet,
        ‖leastSquaresMult P.r P.c NStar (tr.xSeq K) - lamStar‖ ≤ κ₃ * ‖tr.xSeq K - xStar‖) ∧
      (∀ K ∈ KSet,
        ‖P.c (tr.xSeq K)‖ ≤
          κ₂ * (tr.omegaSeq K / tr.muSeq K) + κ₃ * (‖tr.xSeq K - xStar‖ / tr.muSeq K) +
            ‖tr.lamSeq K - lamStar‖ / tr.muSeq K)) ∧
    (∀ᶠ K in atTop ⊓ 𝓟 KSet,
      IsUnit ((jacobianMatrix P.c (tr.xSeq K) * NStar) *
        (jacobianMatrix P.c (tr.xSeq K) * NStar)ᵀ)) ∧
    IsCriticalPoint P xStar lamStar ∧
    Tendsto (fun K ↦ firstOrderMult P.c (tr.xSeq K) (tr.lamSeq K) (tr.muSeq K))
      (atTop ⊓ 𝓟 KSet) (𝓝 lamStar) ∧
    Tendsto (fun K ↦ leastSquaresMult P.r P.c NStar (tr.xSeq K))
      (atTop ⊓ 𝓟 KSet) (𝓝 lamStar) := by
  dsimp only
  let NStar := tangentOrthonormalMatrix P.A P.l P.u xStar
  let lamStar := leastSquaresMult P.r P.c NStar xStar
  let F : Filter ℕ := atTop ⊓ 𝓟 KSet
  have : F.NeBot := neBot_atTop_inf_principal_of_infinite hKInf
  have hωLim : Tendsto tr.omegaSeq F (𝓝 0) :=
    (tr.tendsto_omegaSeq_zero hmu0).mono_left inf_le_left
  obtain ⟨⟨κ₂, κ₃, hκ₂, hκ₃, h46, h47, h48⟩, hunit, hcritImp⟩ :=
    lemma_key_lemma P hc2 hfeas (fun K _ ↦ tr.xSeq_mem K) hxLim hKInf hcq
      (fun K _ ↦ tr.muSeq_pos K) (fun K _ ↦ tr.criticality_test K) hωLim
  have hcNormLim : Tendsto (fun K ↦ ‖P.c (tr.xSeq K)‖) F (𝓝 ‖P.c xStar‖) :=
    (hc2.2.continuous.norm.tendsto xStar).comp hxLim
  have hcStar : P.c xStar = 0 := by
    have hcZero : Tendsto (fun K ↦ ‖P.c (tr.xSeq K)‖) F (𝓝 0) := by
      by_cases hBdd : BddAbove (Set.range tr.muSeq)
      · exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((tr.eventually_norm_c_le_etaSeq_of_bddAbove hBdd).filter_mono inf_le_left)
          ((tr.tendsto_etaSeq_zero_of_bddAbove hmu0 hBdd).mono_left inf_le_left)
      · have hmuTop := OuterALTrace.tendsto_muSeq_atTop_of_not_bddAbove tr hBdd
        have hmuTopF : Tendsto tr.muSeq F atTop := hmuTop.mono_left inf_le_left
        have hlamDiv : Tendsto (fun K ↦ ‖tr.lamSeq K‖ / tr.muSeq K + ‖lamStar‖ / tr.muSeq K)
            F (𝓝 0) := by
          simpa using ((lemma_behavior_multipliers tr hmuTop).mono_left inf_le_left).add
            (tendsto_const_nhds.div_atTop hmuTopF)
        have hlamSubDiv : Tendsto (fun K ↦ ‖tr.lamSeq K - lamStar‖ / tr.muSeq K) F (𝓝 0) :=
          squeeze_zero (fun K ↦ div_nonneg (norm_nonneg _) (tr.muSeq_pos K).le) (fun K ↦
            (div_le_div_of_nonneg_right (norm_sub_le _ _) (tr.muSeq_pos K).le).trans_eq
              (add_div _ _ _)) hlamDiv
        have hωDiv : Tendsto (fun K ↦ tr.omegaSeq K / tr.muSeq K) F (𝓝 0) := by
          simpa using hωLim.div_atTop hmuTopF
        have hxDiv : Tendsto (fun K ↦ ‖tr.xSeq K - xStar‖ / tr.muSeq K) F (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hxLim).div_atTop hmuTopF
        have hsum : Tendsto (fun K ↦ κ₂ * (tr.omegaSeq K / tr.muSeq K) +
            κ₃ * (‖tr.xSeq K - xStar‖ / tr.muSeq K) + ‖tr.lamSeq K - lamStar‖ / tr.muSeq K)
            F (𝓝 0) := by
          simpa using ((hωDiv.const_mul κ₂).add (hxDiv.const_mul κ₃)).add hlamSubDiv
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
        filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self KSet)] with K hK
        exact h48 K hK
    exact norm_eq_zero.mp (tendsto_nhds_unique hcNormLim hcZero)
  obtain ⟨hcp, hlamBarLim, hlamLSLim⟩ := hcritImp hcStar
  exact ⟨hcStar, ⟨κ₂, κ₃, hκ₂, hκ₃, h46, h47, h48⟩, hunit, hcp, hlamBarLim, hlamLSLim⟩

/-- Joint non-vacuity witness for the entire outer convergence framework: a non-degenerate CNLS
problem (`n = 2, nR = 2, nC = 1, m = 1`) with nonlinear constraint `c(x) = x₀² - 1/4`, linear
equality `x₀ + x₁ = 1`, variable bounds `0 ≤ x ≤ 2`, and standard parameters (`μ₀ = 10 > 1`)
simultaneously satisfying Assumptions 1–4, 8, 9, `OuterALTrace`, convergence to `x_* = (1/2, 1/2)`,
and `IsCriticalPoint P x_* λ_*`. -/
theorem outer_convergence_nonvacuous :
    ∃ (P : CNLSProblem 2 2 1 1) (params : OuterALParams) (tr : OuterALTrace P params)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      1 < params.mu0 ∧
      FunctionsC2 P.r P.c ∧
      FullRowRankA P.A ∧
      FeasibleLinearCons P.A P.b P.l P.u ∧
      FullRankActive P.A P.b P.l P.u ∧
      IteratesDomainBounded tr.xSeq ∧
      Tendsto tr.xSeq atTop (𝓝 xStar) ∧
      CQNullSpaceJacobian P.c P.A P.l P.u xStar ∧
      IsCriticalPoint P xStar
        (leastSquaresMult P.r P.c (tangentOrthonormalMatrix P.A P.l P.u xStar) xStar) := by
  let P : CNLSProblem 2 2 1 1 :=
    { r := fun x ↦ x, c := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0) ^ 2 - (1 / 4 : ℝ))
      A := ![![(1 : ℝ), 1]], b := WithLp.toLp 2 ![(1 : ℝ)]
      l := ![((0 : ℝ) : EReal), ((0 : ℝ) : EReal)], u := ![((2 : ℝ) : EReal), ((2 : ℝ) : EReal)] }
  let params : OuterALParams :=
    { mu0 := 10, tau := 100, omega := 1, eta := 1, kappaOmega := 1, kappaEta := 1 / 10,
      betaOmega := 1, betaEta := 9 / 10, omegaStar := (10 : ℝ) ^ (-5 : ℤ),
      etaStar := (10 : ℝ) ^ (-6 : ℤ), mu0_pos := by norm_num, one_lt_tau := by norm_num,
      omega_pos := by norm_num, eta_pos := by norm_num, kappaOmega_pos := by norm_num,
      kappaEta_pos := by norm_num, betaOmega_pos := by norm_num, betaEta_pos := by norm_num,
      omegaStar_pos := by positivity, etaStar_pos := by positivity }
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv
  have hxStar_mem : xStar ∈ linearPolyhedron P.A P.b P.l P.u := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; simp [P, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases j <;> simp [P, xStar] <;> norm_num
  have hr_diff : ∀ z, DifferentiableAt ℝ P.r z := fun _ ↦ differentiableAt_id
  have hc_c2 : ContDiff ℝ 2 P.c := e1.contDiff.comp (contDiff_pi.mpr fun _ ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.pow 2).sub contDiff_const)
  have hc_xStar : P.c xStar = 0 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [P, xStar]; norm_num
  have hfullA : FullRowRankA P.A := fun u₁ u₂ heq ↦ by
    ext i; fin_cases i; have h0 := congrFun heq 0; have hA00 : P.Aᵀ 0 0 = 1 := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hA00, one_mul] at h0; exact h0
  have hfullAct : FullRankActive P.A P.b P.l P.u := by
    intro x hx u₁ u₂ heq
    have hx_sum : x 0 + x 1 = 1 := by
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx.1 0
    have hx_act0 : ∀ i : Fin 2, i ∈ activeBounds P.l P.u x → x i = 0 := fun i hi ↦ by
      have h0 : 0 ≤ x 0 := EReal.coe_le_coe_iff.mp (hx.2 0).1
      have h1 : 0 ≤ x 1 := EReal.coe_le_coe_iff.mp (hx.2 1).1
      rw [mem_activeBounds_iff] at hi
      fin_cases i <;> rcases hi with hu | hl <;> first
        | exact EReal.coe_eq_coe_iff.mp (by simpa [P] using hl)
        | (have h2 : _ = (2 : ℝ) := EReal.coe_eq_coe_iff.mp (by simpa [P] using hu); linarith)
    have hnot_both : ¬ ((0 : Fin 2) ∈ activeBounds P.l P.u x ∧
        (1 : Fin 2) ∈ activeBounds P.l P.u x) :=
      fun ⟨h0, h1⟩ ↦ by linarith [hx_act0 0 h0, hx_act0 1 h1]
    have hcol : ∀ w : Fin 1 ⊕ {i : Fin 2 // i ∈ activeBounds P.l P.u x} → ℝ, ∀ j : Fin 2,
        ((augmentedConstraintMatrix P.A (activeBounds P.l P.u x))ᵀ *ᵥ w) j = w (Sum.inl 0) +
          if h : j ∈ activeBounds P.l P.u x then w (Sum.inr ⟨j, h⟩) else 0 := fun w j ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_one]
      have hA0 : P.A 0 j = 1 := by fin_cases j <;> rfl
      rw [augmentedConstraintMatrix_inl, hA0, one_mul]; congr 1
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp [augmentedConstraintMatrix_inr]
        · intro k _ hk; rw [augmentedConstraintMatrix_inr,
            ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hk, zero_mul]
        · exact fun hk ↦ absurd (Finset.mem_univ _) hk
      · exact Finset.sum_eq_zero fun k _ ↦ by
          simp [augmentedConstraintMatrix_inr, show k.1 ≠ j from fun h ↦ hj (h ▸ k.2)]
    have hj_eq : ∀ j : Fin 2,
        u₁ (Sum.inl 0) + (if h : j ∈ activeBounds P.l P.u x then u₁ (Sum.inr ⟨j, h⟩) else 0) =
        u₂ (Sum.inl 0) + (if h : j ∈ activeBounds P.l P.u x then u₂ (Sum.inr ⟨j, h⟩) else 0) :=
      fun j ↦ by simpa [hcol] using congrFun heq j
    have hinl : u₁ (Sum.inl 0) = u₂ (Sum.inl 0) := by
      by_cases h0 : (0 : Fin 2) ∈ activeBounds P.l P.u x
      · have h := hj_eq 1
        split_ifs at h with h1 <;> [exact absurd ⟨h0, h1⟩ hnot_both; simpa using h]
      · have h := hj_eq 0; split_ifs at h; simpa using h
    ext (i | k)
    · fin_cases i; exact hinl
    · have h := hj_eq k.1; rw [hinl, add_right_inj] at h
      split_ifs at h <;> [exact h; exact absurd k.2 ‹_›]
  let ωSeq : ℕ → ℝ := fun K ↦ (10 : ℝ) ^ (-(K + 1 : ℕ) : ℝ)
  let ηSeq : ℕ → ℝ := fun K ↦ (10 : ℝ) ^ (-(1 / 10 : ℝ) - (K : ℝ) * (9 / 10 : ℝ))
  have hη_nn : ∀ K, 0 ≤ ηSeq K := fun K ↦ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) _).le
  have hω_nn : ∀ K, 0 ≤ ωSeq K := fun K ↦ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) _).le
  have hη_le : ∀ K, ‖P.c xStar‖ ≤ ηSeq K := fun K ↦ by simpa [hc_xStar] using hη_nn K
  have hproj_xStar : Optimization.metricProj (linearPolyhedron P.A P.b P.l P.u)
      (xStar - gradient (fun z ↦ augLagrangian P.r P.c z 0 10) xStar) = xStar := by
    have hgrad : gradient (fun z ↦ augLagrangian P.r P.c z 0 10) xStar = xStar := by
      rw [gradient_augLagrangian (hr_diff xStar) (hc_c2.differentiable two_ne_zero xStar),
        firstOrderMult_apply, hc_xStar, smul_zero, add_zero, WithLp.ofLp_zero, mulVec_zero]
      have hJr : jacobianMatrix P.r xStar = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P, jacobianMatrix_apply, fderiv_fun_id]
      rw [add_zero, hJr, Matrix.transpose_one, one_mulVec]
    rw [hgrad, sub_self]; symm
    rw [Optimization.eq_metricProj_iff ⟨xStar, hxStar_mem⟩
      (isClosed_linearPolyhedron P.A P.b P.l P.u) (convex_linearPolyhedron P.A P.b P.l P.u)]
    refine ⟨hxStar_mem, fun y hy ↦ ?_⟩
    have hy_sum : y 0 + y 1 = 1 := by
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy.1 0
    rw [zero_sub, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two]
    change -((y.ofLp 0 - 1 / 2) * (1 / 2) + (y.ofLp 1 - 1 / 2) * (1 / 2)) ≤ 0
    linarith
  let tr : OuterALTrace P params :=
    { xStartSeq := fun _ ↦ xStar, xSeq := fun _ ↦ xStar, lamSeq := fun _ ↦ 0
      muSeq := fun _ ↦ 10, omegaSeq := ωSeq, etaSeq := ηSeq
      xStartSeq_zero_mem := hxStar_mem, muSeq_zero := rfl
      omegaSeq_zero := by simp [ωSeq, params], etaSeq_zero := by simp [ηSeq, params]
      xSeq_mem := fun _ ↦ hxStar_mem
      criticality_test := fun K ↦ by rw [hproj_xStar, sub_self, norm_zero]; exact hω_nn K
      xStartSeq_succ := fun K ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hη_le K) h).symm
      lamSeq_succ := fun K ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hη_le K) h,
          firstOrderMult_apply, hc_xStar, smul_zero, add_zero]
      muSeq_succ := fun K ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hη_le K) h).symm
      omegaSeq_succ := fun K ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hη_le K) h]; dsimp [ωSeq, params]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]; congr 1; push_cast; ring
      etaSeq_succ := fun K ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hη_le K) h]; dsimp [ηSeq, params]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]; congr 1; push_cast; ring }
  have hcq : CQNullSpaceJacobian P.c P.A P.l P.u xStar := by
    rw [cqNullSpaceJacobian_iff_isFullRowRank]
    have hJc : jacobianMatrix P.c xStar = ![![(1 : ℝ), 0]] := by
      have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
          fun _ : Fin 1 ↦ (x 0) ^ 2 - (1 / 4 : ℝ))
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            (1 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) xStar := by
        rw [hasFDerivAt_pi]; intro _; have hx0 : xStar 0 = 1 / 2 := rfl
        have h0 := (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
          (x := xStar)).pow 2).sub (hasFDerivAt_const (1 / 4 : ℝ) xStar)
        rw [sub_zero] at h0; exact h0.congr_fderiv (by ext v; simp [hx0])
      have hderiv : HasFDerivAt P.c (e1.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun _ ↦
          (1 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)) xStar :=
        e1.hasFDerivAt.comp xStar hcomp
      ext i j; fin_cases i; fin_cases j <;> simp [jacobianMatrix_apply, hderiv.fderiv, e1]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    have hdT : d ∈ tangentSubspace P.A P.l P.u xStar := by
      refine ⟨funext fun i ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases i; simp [P, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [mem_activeBounds_iff] at hj; fin_cases j <;>
          (rcases hj with h | h <;> simp [P, xStar, EReal.coe_eq_coe_iff] at h; norm_num at h)
    intro u₁ u₂ heq
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((jacobianMatrix P.c xStar)ᵀ *ᵥ (u₁ - u₂))
    have hNt : (tangentOrthonormalMatrix P.A P.l P.u xStar)ᵀ *ᵥ v.ofLp = 0 := by
      change (tangentOrthonormalMatrix P.A P.l P.u xStar)ᵀ *ᵥ
        ((jacobianMatrix P.c xStar)ᵀ *ᵥ (u₁ - u₂)) = 0
      rw [mulVec_mulVec, ← Matrix.transpose_mul, mulVec_sub, heq, sub_self]
    have hproj0 : (tangentSubspace P.A P.l P.u xStar).starProjection v = 0 := norm_eq_zero.mp (by
      rw [← norm_transpose_tangentOrthonormalMatrix_mulVec, hNt, WithLp.toLp_zero, norm_zero])
    have hinner0 : ⟪d, v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ v).mp ((Submodule.starProjection_apply_eq_zero_iff _).mp hproj0)
        d hdT
    have hval : ⟪d, v⟫_ℝ = u₁ 0 - u₂ 0 := by
      have hv0 : v.ofLp 0 = u₁ 0 - u₂ 0 := by
        change ((jacobianMatrix P.c xStar)ᵀ *ᵥ (u₁ - u₂)) 0 = _
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hJc]; dsimp [Matrix.transpose]; norm_num
      have hv1 : v.ofLp 1 = 0 := by
        change ((jacobianMatrix P.c xStar)ᵀ *ᵥ (u₁ - u₂)) 1 = _
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hJc]; dsimp [Matrix.transpose]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      change v.ofLp 0 * (1 : ℝ) + v.ofLp 1 * (-1 : ℝ) = u₁ 0 - u₂ 0; rw [hv0, hv1]; ring
    have h0 : u₁ 0 = u₂ 0 := by linarith
    ext i; fin_cases i; exact h0
  have hbdd : IteratesDomainBounded tr.xSeq := (iteratesDomainBounded_iff _).mpr
    ⟨{xStar}, isClosed_singleton, Bornology.isBounded_singleton, fun _ ↦ rfl⟩
  have hmu0_gt : 1 < params.mu0 := by norm_num [params]
  have hconv := theo_global_convergence_traulls P ⟨contDiff_id, hc_c2⟩ ⟨xStar, hxStar_mem⟩
    hmu0_gt tr Set.infinite_univ (by simpa using tendsto_const_nhds) hcq
  exact ⟨P, params, tr, xStar, hmu0_gt, ⟨contDiff_id, hc_c2⟩, hfullA, ⟨xStar, hxStar_mem⟩,
    hfullAct, hbdd, tendsto_const_nhds, hcq, hconv.2.2.2.1⟩

end Theorem3AndWitnesses

end Papers.arxiv_2607_11239
