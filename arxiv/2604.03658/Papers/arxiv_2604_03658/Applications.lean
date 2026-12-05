/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Peyman Mohajerin
   Esfahani, Sergio Grammatico, "A Hybrid Algorithm for Monotone Variational Inequalities",
   arXiv:2604.03658 (v1), https://arxiv.org/abs/2604.03658. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_03658.Algorithm1Convergence
public import Papers.arxiv_2604_03658.ErgodicConvergence

/-!
# Algorithm 2 Iterate Convergence, Canonical Applications, Non-Vacuity, and Counterexamples

Iterate convergence of Algorithm 2 in the small-momentum regime (completing the Appendix proof
of Theorem 3.1), canonical variational-inequality formulations from Sections I and IV
(two-player zero-sum matrix games on simplices, strongly monotone affine operators on scaled
simplices, and finite-state Markov decision process Bellman contractions), intended-domain joint
non-vacuity witnesses, and compiling counterexamples for the Formalization Notes in
`Papers/arxiv_2604_03658/README.md`.

## Main declarations

- **Iterate convergence of Algorithm 2**: `alg2Orbit_isBounded_of_small_phi`,
  `alg2Orbit_converges_of_small_phi`.
- **Two-player zero-sum matrix game**: `zeroSumGameDomain`, `zeroSumGameDomain_def`,
  `mem_zeroSumGameDomain_iff`, `zeroSumGameDomain_nonempty`, `convex_zeroSumGameDomain`,
  `isClosed_zeroSumGameDomain`, `inGamma0_charIndicator_zeroSumGameDomain`, `zeroSumGameOp`,
  `zeroSumGameOp_def`, `zeroSumGameOp_apply`, `inner_zeroSumGameOp_sub_eq_zero`,
  `isMonotoneOperatorOn_zeroSumGameOp`, `continuous_zeroSumGameOp`,
  `isMixedVISolution_zeroSumGameOp_iff`.
- **Strongly monotone affine variational inequality**: `scaledSimplex`, `scaledSimplex_def`,
  `mem_scaledSimplex_iff`, `scaledSimplex_nonempty`, `convex_scaledSimplex`,
  `isClosed_scaledSimplex`, `inGamma0_charIndicator_scaledSimplex`, `affineOp`, `affineOp_def`,
  `affineOp_apply`, `structuredStronglyMonotoneMatrix`,
  `structuredStronglyMonotoneMatrix_def`, `continuous_affineOp`,
  `isStronglyMonotoneOperatorOn_affineOp_structured`.
- **Markov decision process Bellman operator**: `FiniteMDP`, `mdpBellmanOp`,
  `mdpBellmanOp_def`, `mdpBellmanOp_apply`, `mdpBellmanOp_contractingWith`,
  `existsUnique_mdpBellmanOp_fixedPoint`, `mdpBellmanOpEuclid`, `mdpBellmanOpEuclid_def`,
  `mdpBellmanOpEuclid_apply`, `isMixedVISolution_mdpBellmanOpEuclid_iff`.
- **Non-vacuity and formalization-note counterexamples**: `rot90Op`, `halfPoint2`,
  `witness_rotation_simplex_convergence`, `erratum_restrictedGap_boundary_not_solution`,
  `erratum_ergodicAvg_unweighted_sum_fails`.

## Source correspondence

Read against `main.tex` (`arXiv:2604.03658v1`):

- Section V (Appendix) proof of Theorem 3.1 (lines 882–887):
  `alg2Orbit_isBounded_of_small_phi`, `alg2Orbit_converges_of_small_phi`.
- Section IV, item (3), Eqs. (21)–(22) (lines 739–767): `zeroSumGameDomain`, `zeroSumGameOp`,
  `isMonotoneOperatorOn_zeroSumGameOp`, `isMixedVISolution_zeroSumGameOp_iff`.
- Section IV, item (4), Eq. (23) (lines 815–827): `FiniteMDP`, `mdpBellmanOp`,
  `mdpBellmanOp_contractingWith`, `existsUnique_mdpBellmanOp_fixedPoint`,
  `isMixedVISolution_mdpBellmanOpEuclid_iff`.
- Section IV, item (5) (lines 844–845): `scaledSimplex`, `affineOp`,
  `structuredStronglyMonotoneMatrix`, `isStronglyMonotoneOperatorOn_affineOp_structured`.

## Formalization notes

- `erratum_restrictedGap_boundary_not_solution` (line 887): $e_r(\tilde{x}) = 0$ with
  $\|\tilde{x} - \hat{x}\| \le r$ does not imply $\tilde{x}$ solves Eq. (1) when $\tilde{x}$ lies
  on the boundary $\|\tilde{x} - \hat{x}\| = r$.
- `erratum_ergodicAvg_unweighted_sum_fails` (line 888): $\Psi(x, X_k)$ need not be bounded above
  by $(\sum_{i=1}^k \Psi(x, x^i)) / \sum_{i=1}^k \lambda_i$ without the weights $\lambda_i$ in
  the numerator.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2604_03658

open VariationalAnalysis

/-! ### 1. Iterate convergence of Algorithm 2 in the small-momentum regime -/

section Algorithm2IterateConvergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def alg2SmallLyapunov (F : V → V) (g : V → EReal)
    (alpha phiBar lamBar lam0 : ℝ) (x0 x1 xBar0 xStar : V) (k : ℕ) : ℝ :=
  let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
  (alpha / (alpha - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ ^ 2 +
    ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2

private lemma alg2SmallLyapunov_nonneg [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha)
    (hphiBar : 1 < phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 xStar : V) (k : ℕ) :
    0 ≤ alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xStar k := by
  dsimp only [alg2SmallLyapunov]
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha
  have halpha1_pos : 0 < alpha - 1 := sub_pos.mpr halpha
  have hth := (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar
    x0 x1 xBar0 k).2.2.2.1
  positivity

private lemma alg2SmallLyapunov_step_le [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha1 : 1 < alpha)
    (hphiBar : 1 < phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V)
    {k : ℕ} (hk : 1 ≤ k)
    (hphi_k : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = alpha)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      alpha)
    {xStar : V} (hxStar : IsMixedVISolution F g xStar) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xStar (k + 1) +
        (s (k + 1)).thetaPrev * ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ ^ 2 ≤
      alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xStar k := by
  intro s
  have htel := (alg2Orbit_telescoping_of_small_phi hg hF halpha1 hphiBar hlam0 hlamBar
    x0 x1 xBar0 hk (Nat.le_succ k)
    (fun j hj1 hj2 ↦ by
      rcases Nat.eq_or_lt_of_le hj1 with rfl | _
      · exact hphi_k
      · have hjk : j = k + 1 := by omega
        rw [hjk]; exact hphi_k1) hxStar.1).1
  have hIcc : Finset.Icc k (k.succ - 1) = {k} := by
    rw [show k.succ - 1 = k by omega, Finset.Icc_self]
  simp only [hIcc, Finset.sum_singleton, Nat.succ_eq_add_one] at htel
  dsimp only [s, alg2SmallLyapunov] at htel ⊢
  have hlam_pos : 0 < (s (k + 1)).lamPrev :=
    (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (k + 1)).2.2.1
  have hx_dom : (s k).xCurr ∈ effectiveDom g :=
    (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 k).2.2.2.2 hk
  have hpsi_nonneg : 0 ≤ meritPsi F g xStar (s k).xCurr := hxStar.meritPsi_nonneg hx_dom
  have hmul_nn : 0 ≤ (s (k + 1)).lamPrev * meritPsi F g xStar (s k).xCurr :=
    mul_nonneg hlam_pos.le hpsi_nonneg
  dsimp only [s] at hmul_nn
  linarith only [htel, hmul_nn]

private lemma proximalOp_nonexpansive' [CompleteSpace V] {g : V → EReal}
    (hg : TauCeti.InGamma0 g) {τ : ℝ≥0} (hτ : 0 < τ) (u v : V) :
    ‖proximalOp g τ u - proximalOp g τ v‖ ≤ ‖u - v‖ := by
  have h1 := inner_proximalOp_ge_sub hg hτ u (proximalOp_mem_effectiveDom hg hτ v)
  have h2 := inner_proximalOp_ge_sub hg hτ v (proximalOp_mem_effectiveDom hg hτ u)
  have hid : ⟪proximalOp g τ u - u, proximalOp g τ v - proximalOp g τ u⟫_ℝ +
      ⟪proximalOp g τ v - v, proximalOp g τ u - proximalOp g τ v⟫_ℝ =
      ⟪u - v, proximalOp g τ u - proximalOp g τ v⟫_ℝ -
        ‖proximalOp g τ u - proximalOp g τ v‖ ^ 2 := by
    rw [show proximalOp g τ u - u = (proximalOp g τ u - proximalOp g τ v) +
          (proximalOp g τ v - v) - (u - v) by abel,
      show proximalOp g τ v - proximalOp g τ u = -(proximalOp g τ u - proximalOp g τ v) by abel,
      inner_neg_right, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
    ring
  have hsq : ‖proximalOp g τ u - proximalOp g τ v‖ ^ 2 ≤
      ‖u - v‖ * ‖proximalOp g τ u - proximalOp g τ v‖ := by
    nlinarith [real_inner_le_norm (u - v) (proximalOp g τ u - proximalOp g τ v)]
  by_cases hzero : ‖proximalOp g τ u - proximalOp g τ v‖ = 0
  · rw [hzero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

private lemma tendsto_zero_of_step_contraction' {d ε : ℕ → ℝ} {c : ℝ}
    (hd_nonneg : ∀ k : ℕ, 0 ≤ d k) (hd_bdd : ∃ D : ℝ, ∀ k : ℕ, d k ≤ D)
    (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) (hε_lim : Tendsto ε atTop (𝓝 0))
    {K : ℕ} (hrec : ∀ k : ℕ, K ≤ k → d (k + 1) ≤ ε k + c * d k) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hd_bdd
  have hD_nonneg : 0 ≤ D := (hd_nonneg 0).trans (hD 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_lim ((1 - c) * (η / 2)) (by positivity)
  let N₀ : ℕ := max K N₁
  have hpow : Tendsto (fun m : ℕ ↦ c ^ m * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const D
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow (η / 2) (half_pos hη)
  refine ⟨N₀ + M, fun n hn ↦ ?_⟩
  have hiter : ∀ m : ℕ, d (N₀ + m) ≤ c ^ m * D + η / 2 := by
    intro m; induction m with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith [hD N₀, half_pos hη]
    | succ m ih =>
      have hεm : ε (N₀ + m) ≤ (1 - c) * (η / 2) := by
        have hm1 := hN₁ (N₀ + m) (by omega)
        rw [Real.dist_eq, sub_zero] at hm1
        exact (le_abs_self _).trans hm1.le
      have hstep := hrec (N₀ + m) (by omega)
      have hmul : c * d (N₀ + m) ≤ c * (c ^ m * D + η / 2) :=
        mul_le_mul_of_nonneg_left ih hc_nonneg
      rw [← Nat.add_assoc]
      calc d (N₀ + m + 1) ≤ ε (N₀ + m) + c * d (N₀ + m) := hstep
        _ ≤ (1 - c) * (η / 2) + c * (c ^ m * D + η / 2) := by linarith
        _ = c ^ (m + 1) * D + η / 2 := by rw [pow_succ']; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ n by omega)
  have hpow_m : c ^ m * D < η / 2 := by
    have h1 := hM m (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc_nonneg m) hD_nonneg)] at h1
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg (N₀ + m))]
  linarith [hiter m]

/-- **Boundedness of Algorithm 2 iterates in the small-$\phi$ regime** (Scenario (ii)): when
$\phi_k = \alpha \in (1, \varphi]$ for all $k \ge 1$ and the mixed VI solution set is nonempty,
the accepted iterate sequence $(x^k)_{k \in \mathbb{N}}$ is bounded. -/
theorem alg2Orbit_isBounded_of_small_phi [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hsol : ∃ xStar : V, IsMixedVISolution F g xStar) {alpha phiBar lamBar lam0 : ℝ}
    (halpha1 : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V)
    (hphi_small : ∀ k : ℕ, 1 ≤ k →
      alg2AcceptedPhi F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = alpha) :
    Bornology.IsBounded
      (Set.range fun k : ℕ ↦
        (alg2AcceptedOrbit F g alpha phiBar lamBar
          (alg2Init x0 x1 xBar0 lam0 phiBar) k).xCurr) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha1
  have halpha1_pos : 0 < alpha - 1 := sub_pos.mpr halpha1
  have hcoef_pos : 0 < alpha / (alpha - 1) := div_pos halpha_pos halpha1_pos
  have hanti : Antitone (fun n : ℕ ↦
      alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xStar (1 + n)) :=
    antitone_nat_of_succ_le fun n ↦ by
      have hstep := alg2SmallLyapunov_step_le hg hF_mono halpha1 hphiBar hlam0 hlamBar
        x0 x1 xBar0 (by omega : 1 ≤ 1 + n) (hphi_small (1 + n) (by omega))
        (hphi_small (1 + n + 1) (by omega)) hxStar
      have hth := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
        x0 x1 xBar0 (1 + n + 1)).2.2.2.1
      have hnonneg : 0 ≤ (s (1 + n + 1)).thetaPrev *
          ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2 := mul_nonneg hth.le (sq_nonneg _)
      dsimp only [s] at hnonneg
      rw [← Nat.add_assoc]
      linarith only [hstep, hnonneg]
  let L₁ : ℝ := alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xStar 1
  let R_bar : ℝ := Real.sqrt (L₁ / (alpha / (alpha - 1)))
  have hbar_bound : ∀ k : ℕ, 1 ≤ k → ‖(s (k + 1)).xBarPrev - xStar‖ ≤ R_bar := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hlyap := hanti (Nat.zero_le n)
    simp only [Nat.add_zero] at hlyap
    have hth := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (1 + n)).2.2.2.1
    have hterm_le : (alpha / (alpha - 1)) * ‖(s (1 + n + 1)).xBarPrev - xStar‖ ^ 2 ≤ L₁ := by
      have hkin : 0 ≤ ((s (1 + n)).thetaPrev / 2) * ‖(s (1 + n)).xCurr - (s (1 + n)).xPrev‖ ^ 2 :=
        mul_nonneg (half_pos hth).le (sq_nonneg _)
      dsimp only [L₁, alg2SmallLyapunov, s] at hlyap hkin ⊢
      linarith only [hlyap, hkin]
    calc ‖(s (1 + n + 1)).xBarPrev - xStar‖
        = Real.sqrt (‖(s (1 + n + 1)).xBarPrev - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R_bar := Real.sqrt_le_sqrt ((le_div_iff₀' hcoef_pos).mpr hterm_le)
  let R_tail : ℝ := ((alpha + 1) / (alpha - 1)) * R_bar
  have hx_tail : ∀ k : ℕ, 2 ≤ k → ‖(s k).xCurr - xStar‖ ≤ R_tail := by
    intro k hk
    have hfields := alg2AcceptedStep_fields F g alpha phiBar lamBar (s k)
    have hst_k : s (k + 1) = alg2AcceptedStep F g alpha phiBar lamBar (s k) :=
      alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ k
    have hphi_k := hphi_small k (by omega)
    have hxBar_eq : (s (k + 1)).xBarPrev =
        alpha⁻¹ • ((alpha - 1) • (s k).xCurr + (s k).xBarPrev) := by
      rw [hst_k, hfields.2.2.2.2.2.1]
      dsimp only [s] at hphi_k ⊢
      rw [hphi_k]
    have hsolve : (s k).xCurr - xStar =
        (alpha / (alpha - 1)) • ((s (k + 1)).xBarPrev - xStar) -
          (1 / (alpha - 1)) • ((s k).xBarPrev - xStar) := by
      have h1 : alpha • (s (k + 1)).xBarPrev = (alpha - 1) • (s k).xCurr + (s k).xBarPrev := by
        rw [hxBar_eq, smul_smul, mul_inv_cancel₀ halpha_pos.ne', one_smul]
      have h2 : (alpha - 1) • ((s k).xCurr - xStar) =
          alpha • ((s (k + 1)).xBarPrev - xStar) - ((s k).xBarPrev - xStar) := by
        rw [smul_sub, smul_sub, h1, sub_smul, sub_smul, one_smul]; abel_nf; rw [one_smul]
      have h3 := congrArg (fun z : V ↦ (alpha - 1)⁻¹ • z) h2
      rw [smul_smul, inv_mul_cancel₀ halpha1_pos.ne', one_smul, smul_sub, smul_smul] at h3
      rw [div_eq_inv_mul, one_div]
      exact h3
    have hb1 : ‖(s (k + 1)).xBarPrev - xStar‖ ≤ R_bar := hbar_bound k (by omega)
    have hb0 : ‖(s k).xBarPrev - xStar‖ ≤ R_bar := by
      have hsub_succ : (k - 1) + 1 = k := by omega
      simpa only [hsub_succ] using hbar_bound (k - 1) (by omega)
    calc ‖(s k).xCurr - xStar‖
        = ‖(alpha / (alpha - 1)) • ((s (k + 1)).xBarPrev - xStar) -
            (1 / (alpha - 1)) • ((s k).xBarPrev - xStar)‖ := by rw [hsolve]
      _ ≤ ‖(alpha / (alpha - 1)) • ((s (k + 1)).xBarPrev - xStar)‖ +
            ‖(1 / (alpha - 1)) • ((s k).xBarPrev - xStar)‖ := norm_sub_le _ _
      _ = (alpha / (alpha - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ +
            (1 / (alpha - 1)) * ‖(s k).xBarPrev - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hcoef_pos.le,
            Real.norm_of_nonneg (div_nonneg zero_le_one halpha1_pos.le)]
      _ ≤ (alpha / (alpha - 1)) * R_bar + (1 / (alpha - 1)) * R_bar := by
          nlinarith [div_nonneg zero_le_one halpha1_pos.le]
      _ = R_tail := by dsimp only [R_tail]; ring
  let R_init : ℝ := (Finset.range 2).sup' Finset.nonempty_range_add_one
    (fun k ↦ ‖(s k).xCurr - xStar‖)
  refine isBounded_iff_forall_norm_le.mpr ⟨max R_init R_tail + ‖xStar‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle_R : ‖(s k).xCurr - xStar‖ ≤ max R_init R_tail := by
    by_cases hk : k < 2
    · exact (Finset.le_sup' (fun j ↦ ‖(s j).xCurr - xStar‖) (Finset.mem_range.mpr hk)).trans
        (le_max_left _ _)
    · exact (hx_tail k (not_lt.mp hk)).trans (le_max_right _ _)
  calc ‖(s k).xCurr‖ = ‖((s k).xCurr - xStar) + xStar‖ := by rw [sub_add_cancel]
    _ ≤ ‖(s k).xCurr - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ max R_init R_tail + ‖xStar‖ := by linarith

private lemma locallyLipschitz_lipschitzOnWith_closedBall' [FiniteDimensional ℝ V] {F : V → V}
    (hF : LocallyLipschitz F) (c : V) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L F (Metric.closedBall c R) := by
  have hex : ∀ z : V, ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K F (Metric.ball z r) := by
    intro z
    obtain ⟨K, t, ht, hKt⟩ := hF z
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
    exact ⟨K, r, hr_pos, hKt.mono hr_sub⟩
  choose K r hr_pos hKr using hex
  have hcomp_ball : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  obtain ⟨s, hs⟩ := hcomp_ball.elim_nhds_subcover
    (fun z : V ↦ Metric.ball z (r z)) (fun z _ ↦ Metric.ball_mem_nhds z (hr_pos z))
  let L : ℝ≥0 := s.sup K
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  let γ : ℝ → V := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall c R := by
    intro t ht
    have hcomb : (1 - t) • x + t • y = γ t := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [← hcomb]
    exact (convex_closedBall c R) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ :=
    {t ∈ Set.Icc (0 : ℝ) 1 | dist (F (γ t)) (F x) ≤ (L : ℝ) * (t * dist y x)}
  have h0_mem : (0 : ℝ) ∈ S := by
    simp [S, γ]
  have hS_closed : IsClosed S := by
    refine isClosed_Icc.inter (isClosed_le
      (f := fun t : ℝ ↦ dist (F (γ t)) (F x))
      (g := fun t : ℝ ↦ (L : ℝ) * (t * dist y x)) ?_ ?_)
    · exact (hF.continuous.comp hγ_cont).dist continuous_const
    · exact continuous_const.mul (continuous_id.mul continuous_const)
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  have ht₀_eq : t₀ = 1 := by
    by_contra hne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 hne
    obtain ⟨z, hzs, hz_ball⟩ := Set.mem_iUnion₂.mp (hs.2 (hγ_mem t₀ ht₀_mem.1))
    have hopen : IsOpen {t : ℝ | γ t ∈ Metric.ball z (r z)} :=
      Metric.isOpen_ball.preimage hγ_cont
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hopen.mem_nhds hz_ball)
    let δ : ℝ := min (ε / 2) ((1 - t₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr ht₀_lt))
    have ht₁_le1 : t₀ + δ ≤ 1 := by
      have := min_le_right (ε / 2) ((1 - t₀) / 2); linarith
    have ht₁_ball : γ (t₀ + δ) ∈ Metric.ball z (r z) := by
      refine hε_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    have hstep_dist : dist (F (γ (t₀ + δ))) (F (γ t₀)) ≤ (L : ℝ) * (δ * dist y x) := by
      have hKz := (hKr z).dist_le_mul (γ (t₀ + δ)) ht₁_ball (γ t₀) hz_ball
      have hKL : (K z : ℝ) ≤ (L : ℝ) := NNReal.coe_le_coe.mpr (Finset.le_sup hzs)
      have hγ_diff : dist (γ (t₀ + δ)) (γ t₀) = δ * dist y x := by
        dsimp only [γ]
        rw [dist_eq_norm, show (x + (t₀ + δ) • (y - x)) - (x + t₀ • (y - x)) = δ • (y - x) by
              rw [add_smul]; abel,
          norm_smul, Real.norm_of_nonneg hδ_pos.le, dist_eq_norm]
      rw [hγ_diff] at hKz
      exact hKz.trans (mul_le_mul_of_nonneg_right hKL (mul_nonneg hδ_pos.le dist_nonneg))
    have ht₁_mem : t₀ + δ ∈ S := by
      refine ⟨⟨by linarith [ht₀_mem.1.1], ht₁_le1⟩, ?_⟩
      calc dist (F (γ (t₀ + δ))) (F x)
          ≤ dist (F (γ (t₀ + δ))) (F (γ t₀)) + dist (F (γ t₀)) (F x) := dist_triangle _ _ _
        _ ≤ (L : ℝ) * (δ * dist y x) + (L : ℝ) * (t₀ * dist y x) :=
            add_le_add hstep_dist ht₀_mem.2
        _ = (L : ℝ) * ((t₀ + δ) * dist y x) := by ring
    linarith [le_csSup hS_bdd ht₁_mem]
  have h1_mem : (1 : ℝ) ∈ S := ht₀_eq ▸ ht₀_mem
  have hγ1 : γ 1 = y := by dsimp only [γ]; rw [one_smul, add_sub_cancel]
  simpa only [hγ1, one_mul, dist_comm] using h1_mem.2

/-- **Iterate convergence of Algorithm 2 in the small-$\phi$ regime** (Section V Appendix proof
of Theorem 3.1, lines 882–887): in a finite-dimensional real inner product space, for
$g \in \Gamma_0(V)$, a locally Lipschitz operator $F : V \to V$ monotone on $\mathrm{dom}\, g$
with nonempty solution set, and $\phi_k = \alpha \in (1, \varphi]$ for all $k \ge 1$, the accepted
iterate sequence $(x^k)_{k \in \mathbb{N}}$ converges to a solution $x^*$ of the mixed VI. -/
theorem alg2Orbit_converges_of_small_phi [FiniteDimensional ℝ V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_lip : LocallyLipschitz F) (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {alpha phiBar lamBar lam0 : ℝ} (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio)
    (hphiBar : 1 < phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V)
    (hphi_small : ∀ k : ℕ, 1 ≤ k →
      alg2AcceptedPhi F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = alpha) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ xStar : V, IsMixedVISolution F g xStar ∧ Tendsto (fun k ↦ (s k).xCurr) atTop (𝓝 xStar) := by
  intro s
  obtain ⟨xStar, hxStar⟩ := hsol
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha1
  have halpha1_pos : 0 < alpha - 1 := sub_pos.mpr halpha1
  have hbdd := alg2Orbit_isBounded_of_small_phi hg hF_mono ⟨xStar, hxStar⟩ halpha1
    hphiBar hlam0 hlamBar x0 x1 xBar0 hphi_small
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let xSeq : ℕ → V := fun j ↦ if j = 0 then x0 else (s (j - 1)).xCurr
  let R : ℝ := max (max R₀ ‖x0‖) 0
  have hxSeq_mem : ∀ j : ℕ, xSeq j ∈ Metric.closedBall (0 : V) R := by
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    cases j with
    | zero => simp only [xSeq, ↓reduceIte]; exact (le_max_right R₀ ‖x0‖).trans (le_max_left _ _)
    | succ m =>
      simp only [xSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (hR₀ _ ⟨m, rfl⟩).trans ((le_max_left R₀ ‖x0‖).trans (le_max_left _ _))
  obtain ⟨L_nn, hL_on⟩ := locallyLipschitz_lipschitzOnWith_closedBall' hF_lip 0 R
  let L : ℝ := (L_nn : ℝ) + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlip : ∀ j : ℕ, 1 ≤ j → ‖F (xSeq j) - F (xSeq (j - 1))‖ ≤ L * ‖xSeq j - xSeq (j - 1)‖ := by
    intro j _
    have hdist := hL_on.dist_le_mul (xSeq j) (hxSeq_mem j) (xSeq (j - 1)) (hxSeq_mem (j - 1))
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _))
  obtain ⟨hlam_ge, _, _, htheta_ge, htheta_le⟩ :=
    alg2AcceptedOrbit_lam_bounds (F := F) (g := g) (phiBar := phiBar)
      halpha1 halpha2 hlam0 hlamBar x0 x1 xBar0 hL_pos hlip
  let thetaMin : ℝ := alpha * lamLowerBound alpha 1 lam0 lamBar L / max lam0 lamBar
  have hthetaMin_pos : 0 < thetaMin := div_pos
    (mul_pos halpha_pos (lamLowerBound_pos halpha_pos zero_lt_one hlam0 hlamBar hL_pos))
    (lt_max_of_lt_left hlam0)
  let Vseq : ℕ → ℝ := fun n ↦
    alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xStar (1 + n)
  have hV_anti : Antitone Vseq := antitone_nat_of_succ_le fun n ↦ by
    have hstep := alg2SmallLyapunov_step_le hg hF_mono halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (by omega : 1 ≤ 1 + n) (hphi_small (1 + n) (by omega))
      (hphi_small (1 + n + 1) (by omega)) hxStar
    have hth := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (1 + n + 1)).2.2.2.1
    have hnonneg : 0 ≤ (s (1 + n + 1)).thetaPrev *
        ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2 := mul_nonneg hth.le (sq_nonneg _)
    dsimp only [Vseq, s] at hnonneg ⊢
    rw [← Nat.add_assoc]
    linarith only [hstep, hnonneg]
  have hV_bdd : BddBelow (Set.range Vseq) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact alg2SmallLyapunov_nonneg hg halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0 xStar (1 + n)⟩
  have hV_lim : Tendsto Vseq atTop (𝓝 (⨅ n, Vseq n)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_diff : Tendsto (fun n ↦ Vseq n - Vseq (n + 1)) atTop (𝓝 0) := by
    simpa using hV_lim.sub (hV_lim.comp (tendsto_add_atTop_nat 1))
  have hdiff_tail : Tendsto
      (fun n ↦ ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using hV_diff.div_const thetaMin)
    rw [le_div_iff₀' hthetaMin_pos]
    have hstep := alg2SmallLyapunov_step_le hg hF_mono halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (by omega : 1 ≤ 1 + n) (hphi_small (1 + n) (by omega))
      (hphi_small (1 + n + 1) (by omega)) hxStar
    have hmul : thetaMin * ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2 ≤
        (s (1 + n + 1)).thetaPrev * ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (htheta_ge (1 + n + 1) (by omega)) (sq_nonneg _)
    dsimp only [Vseq, s] at hstep ⊢
    rw [← Nat.add_assoc]
    linarith
  have hbar_next_lim : Tendsto (fun k ↦ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hcomm :
        (fun k ↦ ‖(s (k + 1)).xCurr - (s (k + 1 + 1)).xBarPrev‖) =
          (fun n ↦ Real.sqrt (‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2)) :=
      funext fun k ↦ by simp only [Nat.add_comm k 1, Real.sqrt_sq (norm_nonneg _)]
    rw [hcomm]
    simpa only [Real.sqrt_zero] using hdiff_tail.sqrt
  have hbar_curr_lim : Tendsto (fun k ↦ ‖(s k).xCurr - (s k).xBarPrev‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hmul : Tendsto (fun n ↦ alpha * ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖)
        atTop (𝓝 0) := by
      have h1 := (hbar_next_lim.comp (tendsto_add_atTop_nat 1)).const_mul alpha
      simp only [Function.comp_def, mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      simp only [Nat.add_comm n 1]
    have hcomm :
        (fun k ↦ ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖) =
          (fun n ↦ ‖(s (1 + n)).xCurr - (s (1 + n)).xBarPrev‖) :=
      funext fun k ↦ by simp only [Nat.add_comm k 1]
    rw [hcomm]
    refine hmul.congr fun n ↦ ?_
    have hphi_n := hphi_small (1 + n) (by omega)
    have hxBar : (s (1 + n + 1)).xBarPrev =
        alpha⁻¹ • ((alpha - 1) • (s (1 + n)).xCurr + (s (1 + n)).xBarPrev) := by
      dsimp only [s] at hphi_n ⊢
      rw [alg2AcceptedOrbit_succ,
        (alg2AcceptedStep_fields F g alpha phiBar lamBar _).2.2.2.2.2.1, hphi_n]
    have hdiff : (s (1 + n)).xCurr - (s (1 + n)).xBarPrev =
        alpha • ((s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev) := by
      rw [hxBar, smul_sub, smul_smul, mul_inv_cancel₀ halpha_pos.ne', one_smul, sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg halpha_pos.le]
  let d : ℕ → ℝ := fun k ↦ ‖(s (k + 1)).xCurr - (s k).xCurr‖
  let ε : ℕ → ℝ := fun k ↦
    ‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ +
      ((1 + 1 / alpha) / alpha) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := hbar_next_lim.comp (tendsto_add_atTop_nat 1)
    have h2 := (hbar_curr_lim.comp (tendsto_add_atTop_nat 1)).const_mul ((1 + 1 / alpha) / alpha)
    simpa [ε] using h1.add h2
  let c : ℝ := (1 + 1 / alpha) / 2
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  have hc_lt : c < 1 := by
    have hinv : 1 / alpha < 1 := (div_lt_one halpha_pos).mpr halpha1
    dsimp only [c]; linarith
  have hd_bdd : ∃ D : ℝ, ∀ k : ℕ, d k ≤ D := ⟨2 * R₀, fun k ↦ by
    calc d k = ‖(s (k + 1)).xCurr - (s k).xCurr‖ := rfl
      _ ≤ ‖(s (k + 1)).xCurr‖ + ‖(s k).xCurr‖ := norm_sub_le _ _
      _ ≤ R₀ + R₀ := add_le_add (hR₀ _ ⟨k + 1, rfl⟩) (hR₀ _ ⟨k, rfl⟩)
      _ = 2 * R₀ := by ring⟩
  have hrec : ∀ k : ℕ, 1 ≤ k → d (k + 1) ≤ ε k + c * d k := by
    intro k hk
    have hinv1 := alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (k + 1)
    have hinv2 := alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (k + 2)
    have hlam1_pos : 0 < (s (k + 1)).lamPrev := hinv1.2.2.1
    have hlam2_pos : 0 < (s (k + 2)).lamPrev := hinv2.2.2.1
    have hth1_pos : 0 < (s (k + 1)).thetaPrev := hinv1.2.2.2.1
    have hth2_pos : 0 < (s (k + 2)).thetaPrev := hinv2.2.2.2.1
    have hcoe1 : ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) = (s (k + 1)).lamPrev :=
      Real.coe_toNNReal _ hlam1_pos.le
    have hcoe2 : ((Real.toNNReal (s (k + 2)).lamPrev : ℝ≥0) : ℝ) = (s (k + 2)).lamPrev :=
      Real.coe_toNNReal _ hlam2_pos.le
    have hf_k := alg2AcceptedStep_fields F g alpha phiBar lamBar (s k)
    have hf_k1 := alg2AcceptedStep_fields F g alpha phiBar lamBar (s (k + 1))
    have hx1_eq : (s (k + 1)).xCurr = proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
        ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) := by
      dsimp only [s]
      rw [alg2AcceptedOrbit_succ, hf_k.2.2.2.2.2.2.1, ← hf_k.2.2.2.1, ← hf_k.2.2.2.2.2.1]
    have hx2_eq : (s (k + 2)).xCurr = proximalOp g (Real.toNNReal (s (k + 2)).lamPrev)
        ((s (k + 2)).xBarPrev - (s (k + 2)).lamPrev • F (s (k + 1)).xCurr) := by
      dsimp only [s]
      rw [alg2AcceptedOrbit_succ, hf_k1.2.2.2.2.2.2.1, hf_k1.2.2.2.1, hf_k1.2.2.2.2.2.1]
    have h4 := inner_proximalOp_ge_sub hg (Real.toNNReal_pos.mpr hlam2_pos)
      ((s (k + 2)).xBarPrev - (s (k + 2)).lamPrev • F (s (k + 1)).xCurr)
      (hx1_eq ▸ proximalOp_mem_effectiveDom hg (Real.toNNReal_pos.mpr hlam1_pos) _)
    have h5 := inner_proximalOp_ge_sub hg (Real.toNNReal_pos.mpr hlam1_pos)
      ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr)
      (hx2_eq ▸ proximalOp_mem_effectiveDom hg (Real.toNNReal_pos.mpr hlam2_pos) _)
    rw [← hx2_eq, hcoe2] at h4; rw [← hx1_eq, hcoe1] at h5
    have h4_div : (g (s (k + 2)).xCurr).toReal - (g (s (k + 1)).xCurr).toReal ≤
        (1 / (s (k + 2)).lamPrev) * ⟪(s (k + 2)).xCurr - (s (k + 2)).xBarPrev,
          (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ +
        ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hlam2_pos).le
      rw [show (s (k + 2)).xCurr -
              ((s (k + 2)).xBarPrev - (s (k + 2)).lamPrev • F (s (k + 1)).xCurr) =
            ((s (k + 2)).xCurr - (s (k + 2)).xBarPrev) +
              (s (k + 2)).lamPrev • F (s (k + 1)).xCurr by abel,
        inner_add_left, real_inner_smul_left, mul_add] at hmul
      have h1 : (s (k + 2)).lamPrev⁻¹ * ((s (k + 2)).lamPrev *
          ((g (s (k + 2)).xCurr).toReal - (g (s (k + 1)).xCurr).toReal)) =
          (g (s (k + 2)).xCurr).toReal - (g (s (k + 1)).xCurr).toReal := by
        field_simp [hlam2_pos.ne']
      have h2 : (s (k + 2)).lamPrev⁻¹ * ((s (k + 2)).lamPrev *
          ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ) =
          ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
        field_simp [hlam2_pos.ne']
      rw [h1, h2, ← one_div] at hmul; exact hmul
    have h5_div : (g (s (k + 1)).xCurr).toReal - (g (s (k + 2)).xCurr).toReal ≤
        (1 / (s (k + 1)).lamPrev) * ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev,
          (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ +
        ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left h5 (inv_pos.mpr hlam1_pos).le
      rw [show (s (k + 1)).xCurr - ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) =
            ((s (k + 1)).xCurr - (s (k + 1)).xBarPrev) + (s (k + 1)).lamPrev • F (s k).xCurr by
            abel, inner_add_left, real_inner_smul_left, mul_add] at hmul
      have h1 : (s (k + 1)).lamPrev⁻¹ * ((s (k + 1)).lamPrev *
          ((g (s (k + 1)).xCurr).toReal - (g (s (k + 2)).xCurr).toReal)) =
          (g (s (k + 1)).xCurr).toReal - (g (s (k + 2)).xCurr).toReal := by
        field_simp [hlam1_pos.ne']
      have h2 : (s (k + 1)).lamPrev⁻¹ * ((s (k + 1)).lamPrev *
          ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ) =
          ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ := by
        field_simp [hlam1_pos.ne']
      rw [h1, h2, ← one_div] at hmul; exact hmul
    have hsplit : ⟪(s (k + 2)).xCurr - (s (k + 2)).xBarPrev,
        (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ =
        ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ -
          ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 := by
      rw [show (s (k + 2)).xCurr - (s (k + 2)).xBarPrev =
            ((s (k + 1)).xCurr - (s (k + 2)).xBarPrev) -
              ((s (k + 1)).xCurr - (s (k + 2)).xCurr) by abel,
        inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev (s (k + 1)).xCurr]
    have hF_split : ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ +
        ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ =
        ⟪F (s (k + 1)).xCurr - F (s k).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
      rw [show (s (k + 2)).xCurr - (s (k + 1)).xCurr =
            -((s (k + 1)).xCurr - (s (k + 2)).xCurr) by abel,
        inner_neg_right, inner_sub_left]; ring
    have hsq_bound : ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 ≤
        (‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ +
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ +
          (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖) *
        ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
      have hcomb : (1 / (s (k + 2)).lamPrev) * ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 ≤
          (1 / (s (k + 2)).lamPrev) * ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev,
            (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ +
          (1 / (s (k + 1)).lamPrev) * ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev,
            (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ +
          ⟪F (s (k + 1)).xCurr - F (s k).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
        rw [hsplit] at h4_div; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hcomb hlam2_pos.le
      have hcancel1 : (s (k + 2)).lamPrev * ((1 / (s (k + 2)).lamPrev) *
          ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2) =
          ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 := by field_simp [hlam2_pos.ne']
      have hcancel2 : (s (k + 2)).lamPrev * ((1 / (s (k + 2)).lamPrev) *
          ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ) =
          ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
        field_simp [hlam2_pos.ne']
      have hcancel3 : (s (k + 2)).lamPrev * ((1 / (s (k + 1)).lamPrev) *
          ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ) =
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
            ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev,
              (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ := by
        ring
      rw [mul_add, mul_add, hcancel1, hcancel2, hcancel3] at hmul2
      have hcs1 : ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev,
          (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ ≤
          ‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ * ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
        rw [norm_sub_rev (s (k + 2)).xCurr]; exact real_inner_le_norm _ _
      have hcs2 : ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
          ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ ≤
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
            ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ *
              ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
          (div_nonneg hlam2_pos.le hlam1_pos.le)
      have hcs3 : (s (k + 2)).lamPrev *
          ⟪F (s (k + 1)).xCurr - F (s k).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ ≤
          (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ *
            ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
        rw [mul_assoc, norm_sub_rev (s (k + 2)).xCurr]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hlam2_pos.le
      linarith only [hmul2, hcs1, hcs2, hcs3]
    have hlin : d (k + 1) ≤
        ‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ +
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ +
          (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ := by
      dsimp only [d]
      by_cases hzero : ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ = 0
      · rw [hzero]; positivity
      · exact le_of_mul_le_mul_right (by linarith only [hsq_bound])
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
    have hratio_le : (s (k + 2)).lamPrev / (s (k + 1)).lamPrev ≤ (1 + 1 / alpha) / alpha := by
      have hth2_def :
          (s (k + 2)).thetaPrev = alpha * (s (k + 2)).lamPrev / (s (k + 1)).lamPrev := by
        dsimp only [s]; rw [alg2AcceptedOrbit_succ, hf_k1.2.2.2.2.1, ← hf_k1.2.2.2.1]
      have hth2_ub := htheta_le (k + 2) (by omega)
      rw [hth2_def] at hth2_ub
      have hmul_le : alpha * (s (k + 2)).lamPrev ≤ (1 + 1 / alpha) * (s (k + 1)).lamPrev :=
        (div_le_iff₀ hlam1_pos).mp hth2_ub
      rw [div_le_div_iff₀ hlam1_pos halpha_pos]
      linarith only [hmul_le]
    have hF_step : (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ ≤ c * d k := by
      have hstep2 := four_mul_sq_adaptiveStepSize_norm_sub_le F halpha_pos hth1_pos.le
        hlam1_pos hlamBar (s (k + 1)).xPrev (s (k + 1)).xCurr
      have hlam2_def : (s (k + 2)).lamPrev =
          adaptiveStepSize F alpha (s (k + 1)).thetaPrev (s (k + 1)).lamPrev lamBar
            (s (k + 1)).xPrev (s (k + 1)).xCurr := by
        dsimp only [s]; rw [alg2AcceptedOrbit_succ, hf_k1.2.2.2.1]
      have hth2_def :
          (s (k + 2)).thetaPrev = alpha * (s (k + 2)).lamPrev / (s (k + 1)).lamPrev := by
        dsimp only [s]; rw [alg2AcceptedOrbit_succ, hf_k1.2.2.2.2.1, ← hf_k1.2.2.2.1]
      have hxP1 : (s (k + 1)).xPrev = (s k).xCurr := by
        dsimp only [s]; rw [alg2AcceptedOrbit_succ, hf_k.2.2.1]
      dsimp only at hstep2; rw [← hlam2_def, ← hth2_def, hxP1] at hstep2
      have hth1_ub : (s (k + 1)).thetaPrev ≤ 2 * c := by
        have h1 := htheta_le (k + 1) (by omega)
        dsimp only [c]; linarith only [h1]
      have hth2_ub : (s (k + 2)).thetaPrev ≤ 2 * c := by
        have h2 := htheta_le (k + 2) (by omega)
        dsimp only [c]; linarith only [h2]
      have hprod_le : (s (k + 2)).thetaPrev * (s (k + 1)).thetaPrev ≤ (2 * c) ^ 2 := by
        nlinarith only [hth1_pos, hth2_pos, hth1_ub, hth2_ub]
      have hsq2 : (2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖) ^ 2 ≤
          (2 * c * d k) ^ 2 := by
        dsimp only [d]
        calc (2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖) ^ 2
            = 4 * (s (k + 2)).lamPrev ^ 2 * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ ^ 2 := by ring
          _ ≤ ((s (k + 2)).thetaPrev * (s (k + 1)).thetaPrev) *
                ‖(s (k + 1)).xCurr - (s k).xCurr‖ ^ 2 := hstep2
          _ ≤ (2 * c) ^ 2 * ‖(s (k + 1)).xCurr - (s k).xCurr‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
          _ = (2 * c * ‖(s (k + 1)).xCurr - (s k).xCurr‖) ^ 2 := by ring
      have hlin2 : 2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ ≤
          2 * c * d k := by
        have hpos1 : 0 ≤ 2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ := by
          positivity
        have hpos2 : 0 ≤ 2 * c * d k := by dsimp only [d]; positivity
        nlinarith only [hsq2, hpos1, hpos2]
      linarith only [hlin2]
    have hmid_le : ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
        ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ ≤
        ((1 + 1 / alpha) / alpha) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ :=
      mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
    dsimp only [ε]
    linarith only [hlin, hmid_le, hF_step]
  have hdx_lim : Tendsto d atTop (𝓝 0) :=
    tendsto_zero_of_step_contraction' (d := d) (ε := ε) (c := c)
      (fun _ ↦ norm_nonneg _) hd_bdd hc_nonneg hc_lt hε_lim hrec
  let lamMin : ℝ := lamLowerBound alpha 1 lam0 lamBar L
  have hlamMin_pos : 0 < lamMin := lamLowerBound_pos halpha_pos zero_lt_one hlam0 hlamBar hL_pos
  have htau_res : Tendsto (fun k : ℕ ↦
      proxResidualNorm F g (Real.toNNReal (s (k + 1)).lamPrev) (s k).xCurr) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ proxResidualNorm_nonneg F g _ _) (fun k ↦ ?_)
      (by simpa only [add_zero] using hdx_lim.add hbar_next_lim)
    have hlam1_pos : 0 < (s (k + 1)).lamPrev :=
      (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
        x0 x1 xBar0 (k + 1)).2.2.1
    have hcoe1 : ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) = (s (k + 1)).lamPrev :=
      Real.coe_toNNReal _ hlam1_pos.le
    have hf_k := alg2AcceptedStep_fields F g alpha phiBar lamBar (s k)
    have hx1_eq : (s (k + 1)).xCurr = proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
        ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) := by
      dsimp only [s]
      rw [alg2AcceptedOrbit_succ, hf_k.2.2.2.2.2.2.1, ← hf_k.2.2.2.1, ← hf_k.2.2.2.2.2.1]
    rw [proxResidualNorm_apply, hcoe1]
    set yk : V := proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
      ((s k).xCurr - (s (k + 1)).lamPrev • F (s k).xCurr)
    have hnonexp : ‖(s (k + 1)).xCurr - yk‖ ≤ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ := by
      have h0 := proximalOp_nonexpansive' hg (Real.toNNReal_pos.mpr hlam1_pos)
        ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr)
        ((s k).xCurr - (s (k + 1)).lamPrev • F (s k).xCurr)
      rw [← hx1_eq, show ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) -
        ((s k).xCurr - (s (k + 1)).lamPrev • F (s k).xCurr) =
        (s (k + 1)).xBarPrev - (s k).xCurr by abel] at h0
      simpa only [norm_sub_rev (s (k + 1)).xBarPrev (s k).xCurr] using h0
    calc ‖(s k).xCurr - yk‖
        = ‖((s k).xCurr - (s (k + 1)).xCurr) + ((s (k + 1)).xCurr - yk)‖ := by abel_nf
      _ ≤ ‖(s k).xCurr - (s (k + 1)).xCurr‖ + ‖(s (k + 1)).xCurr - yk‖ := norm_add_le _ _
      _ ≤ ‖(s (k + 1)).xCurr - (s k).xCurr‖ + ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ := by
          rw [norm_sub_rev (s k).xCurr (s (k + 1)).xCurr]
          linarith only [hnonexp]
  have hunit_bound : ∀ k : ℕ, proxResidualNorm F g 1 (s k).xCurr ≤ max 1 (1 / lamMin) *
      proxResidualNorm F g (Real.toNNReal (s (k + 1)).lamPrev) (s k).xCurr := by
    intro k
    have hlam1_pos : 0 < (s (k + 1)).lamPrev :=
      (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
        x0 x1 xBar0 (k + 1)).2.2.1
    let τ : ℝ≥0 := Real.toNNReal (s (k + 1)).lamPrev
    have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr hlam1_pos
    have hτ_coe : (τ : ℝ) = (s (k + 1)).lamPrev := Real.coe_toNNReal _ hlam1_pos.le
    rcases le_total τ 1 with hτ_le | hτ_ge
    · have hanti := proxResidualNorm_div_anti (F := F) hg hτ_pos hτ_le (s k).xCurr
      simp only [NNReal.coe_one, div_one, hτ_coe] at hanti
      have hdiv : proxResidualNorm F g τ (s k).xCurr / (s (k + 1)).lamPrev ≤
          (1 / lamMin) * proxResidualNorm F g τ (s k).xCurr := by
        rw [div_eq_inv_mul, one_div]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hlamMin_pos (hlam_ge (k + 1)))
          (proxResidualNorm_nonneg F g τ _)
      exact (hanti.trans hdiv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (proxResidualNorm_nonneg F g τ _))
    · have hmono := proxResidualNorm_mono (F := F) hg zero_lt_one hτ_ge (s k).xCurr
      exact hmono.trans (le_mul_of_one_le_left (proxResidualNorm_nonneg F g τ _) (le_max_left _ _))
  have hres_lim : Tendsto (fun k : ℕ ↦ proxResidualNorm F g 1 (s k).xCurr) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ proxResidualNorm_nonneg F g 1 _) hunit_bound
      (by simpa only [mul_zero] using htau_res.const_mul (max 1 (1 / lamMin)))
  obtain ⟨xHat, φ, hφ_mono, hφ_lim⟩ := exists_isClusterPoint_of_isBounded hbdd
  have hprox_cont : Continuous (fun z : V ↦ proxResidualNorm F g 1 z) := by
    refine Continuous.norm ((@continuous_id V _).sub ?_)
    have hlip_prox : LipschitzWith 1 (proximalOp g 1) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [dist_eq_norm] using proximalOp_nonexpansive' hg zero_lt_one u v
    have hFc : Continuous F := hF_lip.continuous
    exact hlip_prox.continuous.comp ((@continuous_id V _).sub (continuous_const.smul hFc))
  have hxHat_sol : IsMixedVISolution F g xHat := (proxResidualNorm_eq_zero_iff hg zero_lt_one).mp
    (tendsto_nhds_unique (hprox_cont.continuousAt.tendsto.comp hφ_lim)
      (hres_lim.comp hφ_mono.tendsto_atTop))
  refine ⟨xHat, hxHat_sol, ?_⟩
  let Vhat : ℕ → ℝ := fun n ↦
    alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xHat (1 + n)
  have hVhat_anti : Antitone Vhat := antitone_nat_of_succ_le fun n ↦ by
    have hstep := alg2SmallLyapunov_step_le hg hF_mono halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (by omega : 1 ≤ 1 + n) (hphi_small (1 + n) (by omega))
      (hphi_small (1 + n + 1) (by omega)) hxHat_sol
    have hth := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (1 + n + 1)).2.2.2.1
    have hnonneg : 0 ≤ (s (1 + n + 1)).thetaPrev *
        ‖(s (1 + n)).xCurr - (s (1 + n + 1)).xBarPrev‖ ^ 2 := mul_nonneg hth.le (sq_nonneg _)
    dsimp only [Vhat, s] at hnonneg ⊢
    rw [← Nat.add_assoc]
    linarith only [hstep, hnonneg]
  have hVhat_bdd : BddBelow (Set.range Vhat) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact alg2SmallLyapunov_nonneg hg halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0 xHat (1 + n)⟩
  have hlyap_lim : Tendsto (alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xHat)
      atTop (𝓝 (⨅ n, Vhat n)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hcomm :
        (fun k ↦ alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xHat (k + 1)) = Vhat :=
      funext fun k ↦ by dsimp only [Vhat]; rw [Nat.add_comm]
    rw [hcomm]
    exact tendsto_atTop_ciInf hVhat_anti hVhat_bdd
  have hxBar_sub : Tendsto (fun j ↦ (s (φ j + 1)).xBarPrev - xHat) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ (s (φ j + 1)).xBarPrev - (s (φ j)).xCurr) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := hbar_next_lim.comp hφ_mono.tendsto_atTop
      simp only [Function.comp_def] at h
      simpa only [norm_sub_rev] using h
    have h2 : Tendsto (fun j ↦ (s (φ j)).xCurr - xHat) atTop (𝓝 0) :=
      sub_self xHat ▸ hφ_lim.sub tendsto_const_nhds
    have hsum := h1.add h2
    simp only [sub_add_sub_cancel, add_zero] at hsum
    exact hsum
  have hstep_sub : Tendsto (fun j ↦ ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖ ^ 2) atTop (𝓝 0) := by
    have hzero : Tendsto (fun j ↦ ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖) atTop (𝓝 0) := by
      have htail : Tendsto (fun m ↦ ‖(s (m + 1)).xCurr - (s (m + 1)).xPrev‖) atTop (𝓝 0) := by
        refine hdx_lim.congr fun m ↦ ?_
        have hxP : (s (m + 1)).xPrev = (s m).xCurr := by
          dsimp only [s]; rw [alg2AcceptedOrbit_succ]
          exact (alg2AcceptedStep_fields F g alpha phiBar lamBar (s m)).2.2.1
        rw [hxP]
      have h1 := (tendsto_add_atTop_iff_nat (f := fun n ↦ ‖(s n).xCurr - (s n).xPrev‖) 1).mp htail
      exact h1.comp hφ_mono.tendsto_atTop
    simpa only [sq, mul_zero] using hzero.pow 2
  have hlyap_sub :
      Tendsto (fun j ↦ alg2SmallLyapunov F g alpha phiBar lamBar lam0 x0 x1 xBar0 xHat (φ j))
        atTop (𝓝 0) := by
    have hterm1 : Tendsto
        (fun j ↦ (alpha / (alpha - 1)) * ‖(s (φ j + 1)).xBarPrev - xHat‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sq, norm_zero, mul_zero] using
        (hxBar_sub.norm.pow 2).const_mul (alpha / (alpha - 1))
    have hterm2 : Tendsto
        (fun j ↦ ((s (φ j)).thetaPrev / 2) * ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖ ^ 2)
        atTop (𝓝 0) := by
      have hmul_lim : Tendsto
          (fun j ↦ max (1 : ℝ) ((1 + 1 / alpha) / 2) * ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖ ^ 2)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hstep_sub.const_mul (max (1 : ℝ) ((1 + 1 / alpha) / 2))
      refine squeeze_zero (fun j ↦ mul_nonneg (half_pos
        (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
          x0 x1 xBar0 (φ j)).2.2.2.1).le (sq_nonneg _))
        (fun j ↦ ?_) hmul_lim
      have hth_ub : (s (φ j)).thetaPrev / 2 ≤ max (1 : ℝ) ((1 + 1 / alpha) / 2) := by
        generalize hfj : φ j = n
        cases n with
        | zero =>
          simp only [s, alg2AcceptedOrbit_zero, alg2Init_def]
          linarith only [le_max_left (1 : ℝ) ((1 + 1 / alpha) / 2)]
        | succ m =>
          have hle := htheta_le (m + 1) (by omega)
          linarith only [hle, le_max_right (1 : ℝ) ((1 + 1 / alpha) / 2)]
      exact mul_le_mul_of_nonneg_right hth_ub (sq_nonneg _)
    have hsum := hterm1.add hterm2
    simp only [alg2SmallLyapunov]
    simpa only [add_zero] using hsum
  have hinf_zero : (⨅ n, Vhat n) = 0 :=
    tendsto_nhds_unique (hlyap_lim.comp hφ_mono.tendsto_atTop) hlyap_sub
  rw [hinf_zero] at hlyap_lim
  have hcoef_pos : 0 < alpha / (alpha - 1) := div_pos halpha_pos halpha1_pos
  have hxBar_full : Tendsto (fun k ↦ ‖(s (k + 1)).xBarPrev - xHat‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hlyap_lim.div_const (alpha / (alpha - 1)))
    rw [le_div_iff₀' hcoef_pos]; dsimp only [alg2SmallLyapunov]
    have hth := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 k).2.2.2.1
    have hkin : 0 ≤ ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 :=
      mul_nonneg (half_pos hth).le (sq_nonneg _)
    linarith only [hlyap_lim, hkin]
  have hxBar_norm : Tendsto (fun k ↦ ‖(s (k + 1)).xBarPrev - xHat‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hxBar_full.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [add_zero] using hbar_next_lim.add hxBar_norm)
  calc ‖(s k).xCurr - xHat‖
      = ‖((s k).xCurr - (s (k + 1)).xBarPrev) + ((s (k + 1)).xBarPrev - xHat)‖ := by abel_nf
    _ ≤ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ + ‖(s (k + 1)).xBarPrev - xHat‖ := norm_add_le _ _

end Algorithm2IterateConvergence

/-! ### 2. Two-player zero-sum matrix game on simplices -/

section ZeroSumGame

/-- Product simplex feasible set $\Delta^m \times \Delta^n$ in
`WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))`. -/
@[expose] def zeroSumGameDomain (m n : ℕ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :=
  {p | (WithLp.ofLp p).1 ∈ Optimization.stdSimplex (Fin m) ∧
    (WithLp.ofLp p).2 ∈ Optimization.stdSimplex (Fin n)}

/-- Definitional unfolding of `zeroSumGameDomain`. -/
theorem zeroSumGameDomain_def (m n : ℕ) :
    zeroSumGameDomain m n =
      {p | (WithLp.ofLp p).1 ∈ Optimization.stdSimplex (Fin m) ∧
        (WithLp.ofLp p).2 ∈ Optimization.stdSimplex (Fin n)} := rfl

/-- Membership characterization of `zeroSumGameDomain`. -/
@[simp, grind =] theorem mem_zeroSumGameDomain_iff {m n : ℕ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} :
    p ∈ zeroSumGameDomain m n ↔
      (WithLp.ofLp p).1 ∈ Optimization.stdSimplex (Fin m) ∧
        (WithLp.ofLp p).2 ∈ Optimization.stdSimplex (Fin n) := Iff.rfl

/-- `zeroSumGameDomain m n` is nonempty whenever `0 < m` and `0 < n`. -/
theorem zeroSumGameDomain_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (zeroSumGameDomain m n).Nonempty := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := Optimization.stdSimplex_nonempty (d := Fin m)
  obtain ⟨y, hy⟩ := Optimization.stdSimplex_nonempty (d := Fin n)
  exact ⟨WithLp.toLp 2 (x, y), hx, hy⟩

/-- `zeroSumGameDomain m n` is convex. -/
theorem convex_zeroSumGameDomain (m n : ℕ) : Convex ℝ (zeroSumGameDomain m n) := by
  intro p hp q hq a b ha hb hab
  exact ⟨Optimization.convex_stdSimplex hp.1 hq.1 ha hb hab,
    Optimization.convex_stdSimplex hp.2 hq.2 ha hb hab⟩

/-- `zeroSumGameDomain m n` is closed. -/
theorem isClosed_zeroSumGameDomain (m n : ℕ) : IsClosed (zeroSumGameDomain m n) :=
  (Optimization.isClosed_stdSimplex.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
    (Optimization.isClosed_stdSimplex.preimage (WithLp.sndL 2 ℝ _ _).continuous)

/-- The characteristic indicator of `zeroSumGameDomain m n` belongs to $\Gamma_0$. -/
theorem inGamma0_charIndicator_zeroSumGameDomain {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    TauCeti.InGamma0 (charIndicator (zeroSumGameDomain m n)) :=
  inGamma0_charIndicator (zeroSumGameDomain_nonempty hm hn)
    (convex_zeroSumGameDomain m n) (isClosed_zeroSumGameDomain m n)

/-- Skew-symmetric saddle operator $(x, y) \mapsto (A y, -A^\top x)$ for a zero-sum matrix game. -/
@[expose] def zeroSumGameOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (A.mulVec (WithLp.ofLp p).2.ofLp),
     WithLp.toLp 2 (-(Aᵀ.mulVec (WithLp.ofLp p).1.ofLp)))

/-- Definitional unfolding of `zeroSumGameOp`. -/
theorem zeroSumGameOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    zeroSumGameOp A = fun p ↦ WithLp.toLp 2
      (WithLp.toLp 2 (A.mulVec (WithLp.ofLp p).2.ofLp),
       WithLp.toLp 2 (-(Aᵀ.mulVec (WithLp.ofLp p).1.ofLp))) := rfl

/-- Coordinatewise evaluation of `zeroSumGameOp`. -/
@[simp, grind =] theorem zeroSumGameOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    zeroSumGameOp A p = WithLp.toLp 2
      (WithLp.toLp 2 (A.mulVec (WithLp.ofLp p).2.ofLp),
       WithLp.toLp 2 (-(Aᵀ.mulVec (WithLp.ofLp p).1.ofLp))) := rfl

private lemma inner_zeroSumGameOp_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    ⟪zeroSumGameOp A p, p⟫_ℝ = 0 := by
  rw [zeroSumGameOp_apply, WithLp.prod_inner_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Matrix.mulVec, Pi.neg_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_neg_distrib, mul_neg]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ p.ofLp.2.ofLp j * (A i j * p.ofLp.1.ofLp i))]
  have hsum : ∑ i : Fin m, ∑ j : Fin n, p.ofLp.1.ofLp i * (A i j * p.ofLp.2.ofLp j) =
      ∑ i : Fin m, ∑ j : Fin n, p.ofLp.2.ofLp j * (A i j * p.ofLp.1.ofLp i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith only [hsum]

/-- Skew-symmetry of `zeroSumGameOp`: $\langle F(p) - F(q), p - q \rangle = 0$ for all $p, q$. -/
theorem inner_zeroSumGameOp_sub_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p q : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    ⟪zeroSumGameOp A p - zeroSumGameOp A q, p - q⟫_ℝ = 0 := by
  have hlin : zeroSumGameOp A p - zeroSumGameOp A q = zeroSumGameOp A (p - q) := by
    apply WithLp.ofLp_injective
    ext i <;>
      simp only [zeroSumGameOp_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
        Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.neg_apply,
        Matrix.mulVec_sub];
      ring
  rw [hlin, inner_zeroSumGameOp_self]

/-- `zeroSumGameOp A` is a monotone operator on `Set.univ`. -/
theorem isMonotoneOperatorOn_zeroSumGameOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    GameTheory.IsMonotoneOperatorOn Set.univ (zeroSumGameOp A) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro p _ q _
  rw [inner_zeroSumGameOp_sub_eq_zero]

/-- `zeroSumGameOp A` is continuous. -/
theorem continuous_zeroSumGameOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (zeroSumGameOp A) := by
  have hsum_cont : ∀ {k r : ℕ} (M : Matrix (Fin k) (Fin r) ℝ) (s : Finset (Fin r)) (i : Fin k),
      Continuous (fun v : EuclideanSpace ℝ (Fin r) ↦ ∑ j ∈ s, M i j * v.ofLp j) := by
    intro k r M s i
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul ((continuous_apply a).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin r ↦ ℝ)))).add ih
  have h1 : Continuous (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      WithLp.toLp 2 (A.mulVec (WithLp.ofLp p).2.ofLp)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact (hsum_cont A Finset.univ i).comp (WithLp.sndL 2 ℝ _ _).continuous
  have h2 : Continuous (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      WithLp.toLp 2 (-(Aᵀ.mulVec (WithLp.ofLp p).1.ofLp))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact ((hsum_cont Aᵀ Finset.univ j).comp (WithLp.fstL 2 ℝ _ _).continuous).neg
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (h1.prodMk h2)

/-- **Zero-sum matrix game saddle-point equivalence**: `pStar` solves the mixed variational
inequality for `(zeroSumGameOp A, charIndicator (zeroSumGameDomain m n))` iff `(x*, y*)` lies in
$\Delta^m \times \Delta^n$ and satisfies $(x^*)^\top A y \le (x^*)^\top A y^* \le x^\top A y^*$ for
all $(x, y) \in \Delta^m \times \Delta^n$. -/
theorem isMixedVISolution_zeroSumGameOp_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {pStar : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} :
    IsMixedVISolution (zeroSumGameOp A) (charIndicator (zeroSumGameDomain m n)) pStar ↔
      let xStar := (WithLp.ofLp pStar).1
      let yStar := (WithLp.ofLp pStar).2
      xStar ∈ Optimization.stdSimplex (Fin m) ∧ yStar ∈ Optimization.stdSimplex (Fin n) ∧
        ∀ x ∈ Optimization.stdSimplex (Fin m), ∀ y ∈ Optimization.stdSimplex (Fin n),
          dotProduct xStar.ofLp (A.mulVec y.ofLp) ≤
            dotProduct xStar.ofLp (A.mulVec yStar.ofLp) ∧
          dotProduct xStar.ofLp (A.mulVec yStar.ofLp) ≤
            dotProduct x.ofLp (A.mulVec yStar.ofLp) := by
  rw [isMixedVISolution_charIndicator_iff, GameTheory.isVariationalInequalitySol_iff]
  dsimp only [mem_zeroSumGameDomain_iff]
  set xStar := (WithLp.ofLp pStar).1
  set yStar := (WithLp.ofLp pStar).2
  have hinner (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
      ⟪zeroSumGameOp A pStar, WithLp.toLp 2 (x, y) - pStar⟫_ℝ =
        (dotProduct x.ofLp (A.mulVec yStar.ofLp) -
          dotProduct xStar.ofLp (A.mulVec yStar.ofLp)) +
        (dotProduct xStar.ofLp (A.mulVec yStar.ofLp) -
          dotProduct xStar.ofLp (A.mulVec y.ofLp)) := by
    rw [zeroSumGameOp_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Matrix.mulVec, Pi.sub_apply,
      Pi.neg_apply, Matrix.transpose_apply,
      sub_mul, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ y.ofLp j * (A i j * pStar.ofLp.1.ofLp i))]
    have hs1 : ∑ i : Fin m, ∑ j : Fin n, y.ofLp j * (A i j * pStar.ofLp.1.ofLp i) =
        ∑ i : Fin m, ∑ j : Fin n, pStar.ofLp.1.ofLp i * (A i j * y.ofLp j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : ∑ j : Fin n, ∑ i : Fin m,
          pStar.ofLp.2.ofLp j * (A i j * pStar.ofLp.1.ofLp i) =
        ∑ i : Fin m, ∑ j : Fin n, pStar.ofLp.1.ofLp i * (A i j * pStar.ofLp.2.ofLp j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [xStar, yStar]
    linarith only [hs1, hs2]
  refine ⟨fun ⟨⟨hxS, hyS⟩, hvi⟩ ↦ ⟨hxS, hyS, fun x hx y hy ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hxS, hyS, hsad⟩ ↦ ⟨⟨hxS, hyS⟩, fun q ⟨hqx, hqy⟩ ↦ ?_⟩⟩
  · have h1 := hvi (WithLp.toLp 2 (xStar, y)) ⟨hxS, hy⟩
    rw [hinner] at h1; linarith only [h1]
  · have h2 := hvi (WithLp.toLp 2 (x, yStar)) ⟨hx, hyS⟩
    rw [hinner] at h2; linarith only [h2]
  · have hq_eq : q = WithLp.toLp 2 ((WithLp.ofLp q).1, (WithLp.ofLp q).2) := rfl
    rw [hq_eq, hinner]
    obtain ⟨h1, h2⟩ := hsad (WithLp.ofLp q).1 hqx (WithLp.ofLp q).2 hqy
    linarith only [h1, h2]

end ZeroSumGame

/-! ### 3. Strongly monotone affine variational inequality -/

section StronglyMonotoneAffine

/-- Scaled probability simplex $\{x \in \mathbb{R}^n_{\ge 0} \mid \sum_{i=1}^n x_i = n\}$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def scaledSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = (n : ℝ)}

/-- Definitional unfolding of `scaledSimplex`. -/
theorem scaledSimplex_def (n : ℕ) :
    scaledSimplex n = {x | (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = (n : ℝ)} := rfl

/-- Membership characterization of `scaledSimplex`. -/
@[simp, grind =] theorem mem_scaledSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledSimplex n ↔ (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = (n : ℝ) := Iff.rfl

/-- `scaledSimplex n` is always nonempty (inhabited by the all-ones vector). -/
theorem scaledSimplex_nonempty (n : ℕ) : (scaledSimplex n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), fun _ ↦ zero_le_one, ?_⟩
  simp

/-- `scaledSimplex n` is convex. -/
theorem convex_scaledSimplex (n : ℕ) : Convex ℝ (scaledSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]
  calc a * (n : ℝ) + b * (n : ℝ) = (a + b) * (n : ℝ) := by ring
    _ = (n : ℝ) := by rw [hab, one_mul]

/-- `scaledSimplex n` is closed. -/
theorem isClosed_scaledSimplex (n : ℕ) : IsClosed (scaledSimplex n) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x.ofLp i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))
  have hsum_cont : ∀ s : Finset (Fin n),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, x.ofLp i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).add ih
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, x.ofLp i = (n : ℝ)} :=
    isClosed_eq (hsum_cont Finset.univ) continuous_const
  exact h1.inter h2

/-- The characteristic indicator of `scaledSimplex n` belongs to $\Gamma_0$. -/
theorem inGamma0_charIndicator_scaledSimplex (n : ℕ) :
    TauCeti.InGamma0 (charIndicator (scaledSimplex n)) :=
  inGamma0_charIndicator (scaledSimplex_nonempty n)
    (convex_scaledSimplex n) (isClosed_scaledSimplex n)

/-- Affine operator $F(x) = M x + q$ on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def affineOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M.mulVec x.ofLp) + q

/-- Definitional unfolding of `affineOp`. -/
theorem affineOp_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    affineOp M q = fun x ↦ WithLp.toLp 2 (M.mulVec x.ofLp) + q := rfl

/-- Evaluation formula for `affineOp`. -/
@[simp, grind =] theorem affineOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) :
    affineOp M q x = WithLp.toLp 2 (M.mulVec x.ofLp) + q := rfl

/-- Structured matrix $M = A^\top A + B + \mathrm{diag}(d)$ from Section IV, item (5). -/
@[expose] def structuredStronglyMonotoneMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A + B + Matrix.diagonal d

/-- Definitional unfolding of `structuredStronglyMonotoneMatrix`. -/
theorem structuredStronglyMonotoneMatrix_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    structuredStronglyMonotoneMatrix A B d = Aᵀ * A + B + Matrix.diagonal d := rfl

/-- `affineOp M q` is continuous. -/
theorem continuous_affineOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : Continuous (affineOp M q) := by
  have hsum_cont : ∀ (s : Finset (Fin n)) (i : Fin n),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, M i j * x.ofLp j) := by
    intro s i
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul ((continuous_apply a).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))).add ih
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)).add
    continuous_const
  simp only [Matrix.mulVec, dotProduct]
  exact hsum_cont Finset.univ i

/-- **Strong monotonicity of $F(x) = (A^\top A + B + \mathrm{diag}(d)) x + q$**: when $B$ is
skew-symmetric ($B^\top = -B$) and $d_i \ge \mu \ge 0$ for all $i$, `affineOp` is $\mu$-strongly
monotone on `Set.univ`. -/
theorem isStronglyMonotoneOperatorOn_affineOp_structured {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin n))
    (hB : Bᵀ = -B) {μ : ℝ≥0} (hd : ∀ i : Fin n, (μ : ℝ) ≤ d i) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ (μ : ℝ)
      (affineOp (structuredStronglyMonotoneMatrix A B d) q) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  set z : EuclideanSpace ℝ (Fin n) := x - y
  have hdiff : affineOp (structuredStronglyMonotoneMatrix A B d) q x -
      affineOp (structuredStronglyMonotoneMatrix A B d) q y =
      WithLp.toLp 2 ((structuredStronglyMonotoneMatrix A B d).mulVec z.ofLp) := by
    apply WithLp.ofLp_injective
    ext i
    simp [affineOp_apply, Matrix.mulVec_sub, z]
  rw [hdiff, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, structuredStronglyMonotoneMatrix_def, Matrix.add_mulVec, dotProduct_add]
  have hA_nonneg : 0 ≤ dotProduct z.ofLp ((Aᵀ * A).mulVec z.ofLp) := by
    have heq : dotProduct z.ofLp ((Aᵀ * A).mulVec z.ofLp) =
        ∑ k : Fin n, (∑ i : Fin n, A k i * z.ofLp i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum, sq]
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_zero : dotProduct z.ofLp (B.mulVec z.ofLp) = 0 := by
    have h1 : dotProduct z.ofLp (B.mulVec z.ofLp) = dotProduct z.ofLp (Bᵀ.mulVec z.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hB, Matrix.neg_mulVec, dotProduct_neg] at h1
    linarith only [h1]
  have hD_ge : (μ : ℝ) * ‖z‖ ^ 2 ≤ dotProduct z.ofLp ((Matrix.diagonal d).mulVec z.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (z.ofLp i))
    linarith only [hmul, show z.ofLp i * (d i * z.ofLp i) = d i * z.ofLp i ^ 2 by ring]
  linarith only [hA_nonneg, hB_zero, hD_ge]

end StronglyMonotoneAffine

/-! ### 4. Markov decision process Bellman contraction -/

section MarkovDecisionProcess

/-- Finite-state, finite-action discounted Markov decision process
$(\mathcal{S}, \mathcal{A}, P, c, \gamma)$ from Section IV, item (4). -/
structure FiniteMDP (n m : ℕ) where
  /-- Transition probability kernel $P(s, a, s')$. -/
  kernel : Fin n → Fin m → Fin n → ℝ
  /-- Stage cost $c(s, a)$. -/
  cost : Fin n → Fin m → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  gamma : ℝ
  /-- Nonnegativity of transition probabilities. -/
  kernel_nonneg : ∀ (s : Fin n) (a : Fin m) (s' : Fin n), 0 ≤ kernel s a s'
  /-- Row-stochasticity of transition probabilities. -/
  kernel_sum_one : ∀ (s : Fin n) (a : Fin m), ∑ s' : Fin n, kernel s a s' = 1
  /-- Nonnegativity of the discount factor. -/
  gamma_nonneg : 0 ≤ gamma
  /-- Strict contraction condition $\gamma < 1$. -/
  gamma_lt_one : gamma < 1

/-- Discounted Bellman operator
$[T(v)](s) = \min_{a \in \mathcal{A}} \{c(s, a) + \gamma \sum_{s'} P(s, a, s') v(s')\}$
on the $\ell_\infty$ Banach space `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`. -/
@[expose] def mdpBellmanOp {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m)
    (v : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) : PiLp ⊤ (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp ⊤ fun s : Fin n ↦
    Finset.univ.inf' Finset.univ_nonempty fun a : Fin m ↦
      mdp.cost s a + mdp.gamma * ∑ s' : Fin n, mdp.kernel s a s' * v.ofLp s'

/-- Definitional unfolding of `mdpBellmanOp`. -/
theorem mdpBellmanOp_def {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m) :
    mdpBellmanOp mdp = fun v ↦ WithLp.toLp ⊤ fun s : Fin n ↦
      Finset.univ.inf' Finset.univ_nonempty fun a : Fin m ↦
        mdp.cost s a + mdp.gamma * ∑ s' : Fin n, mdp.kernel s a s' * v.ofLp s' := rfl

/-- Coordinatewise evaluation of `mdpBellmanOp`. -/
@[simp, grind =] theorem mdpBellmanOp_apply {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m)
    (v : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) (s : Fin n) :
    (mdpBellmanOp mdp v).ofLp s =
      Finset.univ.inf' Finset.univ_nonempty fun a : Fin m ↦
        mdp.cost s a + mdp.gamma * ∑ s' : Fin n, mdp.kernel s a s' * v.ofLp s' := rfl

private lemma mdpBellmanOp_coord_sub_le {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m)
    (u v : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) (s : Fin n) :
    (mdpBellmanOp mdp u).ofLp s - (mdpBellmanOp mdp v).ofLp s ≤ mdp.gamma * ‖u - v‖ := by
  obtain ⟨aStar, _, haStar⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : Fin m ↦
      mdp.cost s a + mdp.gamma * ∑ s' : Fin n, mdp.kernel s a s' * v.ofLp s')
  have hu_le : (mdpBellmanOp mdp u).ofLp s ≤
      mdp.cost s aStar + mdp.gamma * ∑ s' : Fin n, mdp.kernel s aStar s' * u.ofLp s' :=
    Finset.inf'_le _ (Finset.mem_univ aStar)
  rw [mdpBellmanOp_apply] at hu_le
  rw [mdpBellmanOp_apply, mdpBellmanOp_apply, haStar]
  have hsum_le : ∑ s' : Fin n, mdp.kernel s aStar s' * (u.ofLp s' - v.ofLp s') ≤ ‖u - v‖ := by
    calc ∑ s' : Fin n, mdp.kernel s aStar s' * (u.ofLp s' - v.ofLp s')
        ≤ ∑ s' : Fin n, mdp.kernel s aStar s' * ‖u - v‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
            (mdp.kernel_nonneg s aStar s')
          exact (le_abs_self _).trans
            (PiLp.norm_apply_le (x := u - v) s')
      _ = (∑ s' : Fin n, mdp.kernel s aStar s') * ‖u - v‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖u - v‖ := by rw [mdp.kernel_sum_one, one_mul]
  have hsub : (∑ s' : Fin n, mdp.kernel s aStar s' * u.ofLp s') -
      (∑ s' : Fin n, mdp.kernel s aStar s' * v.ofLp s') =
      ∑ s' : Fin n, mdp.kernel s aStar s' * (u.ofLp s' - v.ofLp s') := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
  calc (Finset.univ.inf' Finset.univ_nonempty fun a : Fin m ↦
          mdp.cost s a + mdp.gamma * ∑ s' : Fin n, mdp.kernel s a s' * u.ofLp s') -
        (mdp.cost s aStar + mdp.gamma * ∑ s' : Fin n, mdp.kernel s aStar s' * v.ofLp s')
      ≤ (mdp.cost s aStar + mdp.gamma * ∑ s' : Fin n, mdp.kernel s aStar s' * u.ofLp s') -
          (mdp.cost s aStar + mdp.gamma * ∑ s' : Fin n, mdp.kernel s aStar s' * v.ofLp s') :=
        sub_le_sub_right hu_le _
    _ = mdp.gamma * ∑ s' : Fin n, mdp.kernel s aStar s' * (u.ofLp s' - v.ofLp s') := by
        rw [← hsub]; ring
    _ ≤ mdp.gamma * ‖u - v‖ := mul_le_mul_of_nonneg_left hsum_le mdp.gamma_nonneg

/-- **Banach contraction property of the MDP Bellman operator**: `mdpBellmanOp mdp` is a
$\gamma$-contraction in the $\ell_\infty$ norm on `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`. -/
theorem mdpBellmanOp_contractingWith {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (mdp : FiniteMDP n m) :
    ContractingWith ⟨mdp.gamma, mdp.gamma_nonneg⟩ (mdpBellmanOp mdp) := by
  refine ⟨mdp.gamma_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  simp only [dist_eq_norm, PiLp.norm_eq_ciSup]
  refine ciSup_le fun s ↦ ?_
  rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  refine ⟨?_, mdpBellmanOp_coord_sub_le mdp u v s⟩
  have hswap := mdpBellmanOp_coord_sub_le mdp v u s
  rw [norm_sub_rev, PiLp.norm_eq_ciSup] at hswap
  rw [neg_le, neg_sub]
  exact hswap

/-- **Existence and uniqueness of the optimal MDP value function**: for every finite discounted
MDP with nonempty state and action spaces, `mdpBellmanOp mdp` admits a unique fixed point
$v^* = T(v^*)$. -/
theorem existsUnique_mdpBellmanOp_fixedPoint {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (mdp : FiniteMDP n m) :
    ∃! vStar : PiLp ⊤ (fun _ : Fin n ↦ ℝ), mdpBellmanOp mdp vStar = vStar := by
  have hc := mdpBellmanOp_contractingWith mdp
  let vStar : PiLp ⊤ (fun _ : Fin n ↦ ℝ) :=
    hc.efixedPoint (mdpBellmanOp mdp) 0 (edist_ne_top _ _)
  have hfix : mdpBellmanOp mdp vStar = vStar := hc.efixedPoint_isFixedPt (edist_ne_top _ _)
  refine ⟨vStar, hfix, fun v hv ↦ ?_⟩
  have hdist : dist v vStar ≤ mdp.gamma * dist v vStar := by
    have h0 := hc.2.dist_le_mul v vStar
    rw [hv, hfix] at h0
    exact h0
  have h1g : 0 < 1 - mdp.gamma := sub_pos.mpr mdp.gamma_lt_one
  have hzero : dist v vStar ≤ 0 := by
    nlinarith only [hdist, h1g, dist_nonneg (x := v) (y := vStar)]
  exact dist_le_zero.mp hzero

/-- Euclidean transport of `mdpBellmanOp` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def mdpBellmanOpEuclid {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (mdpBellmanOp mdp (WithLp.toLp ⊤ v.ofLp)).ofLp

/-- Definitional unfolding of `mdpBellmanOpEuclid`. -/
theorem mdpBellmanOpEuclid_def {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m) :
    mdpBellmanOpEuclid mdp = fun v ↦ WithLp.toLp 2 (mdpBellmanOp mdp (WithLp.toLp ⊤ v.ofLp)).ofLp :=
  rfl

/-- Coordinatewise evaluation of `mdpBellmanOpEuclid`. -/
@[simp, grind =] theorem mdpBellmanOpEuclid_apply {n m : ℕ} [Nonempty (Fin m)] (mdp : FiniteMDP n m)
    (v : EuclideanSpace ℝ (Fin n)) (s : Fin n) :
    (mdpBellmanOpEuclid mdp v).ofLp s =
      Finset.univ.inf' Finset.univ_nonempty fun a : Fin m ↦
        mdp.cost s a + mdp.gamma * ∑ s' : Fin n, mdp.kernel s a s' * v.ofLp s' := rfl

/-- **MDP Bellman fixed-point equivalence as a mixed VI** (Eq. (23)): $v^*$ solves the
mixed variational inequality for $F = \mathrm{Id} - T$ and $g = 0$ iff $T(v^*) = v^*$. -/
theorem isMixedVISolution_mdpBellmanOpEuclid_iff {n m : ℕ} [Nonempty (Fin m)]
    (mdp : FiniteMDP n m) {vStar : EuclideanSpace ℝ (Fin n)} :
    IsMixedVISolution (fun v ↦ v - mdpBellmanOpEuclid mdp v) 0 vStar ↔
      mdpBellmanOpEuclid mdp vStar = vStar :=
  isMixedVISolution_id_sub_zero_iff

end MarkovDecisionProcess

/-! ### 5. Intended-domain joint non-vacuity and compiling counterexamples -/

section NonVacuityAndErrata

/-- Shifted skew-symmetric $90^\circ$ rotation operator
$(x_0, x_1) \mapsto (\frac{1}{2} - x_1, x_0 - \frac{1}{2})$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def rot90Op (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2 - x.ofLp 1, x.ofLp 0 - 1 / 2]

private lemma rot90Op_monotone :
    GameTheory.IsMonotoneOperatorOn (effectiveDom (charIndicator (Optimization.stdSimplex (Fin 2))))
      rot90Op := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x _ y _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, rot90Op, WithLp.ofLp_sub, Pi.sub_apply, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [show ((1 / 2 - x.ofLp 1) - (1 / 2 - y.ofLp 1)) * (x.ofLp 0 - y.ofLp 0) +
    ((x.ofLp 0 - 1 / 2) - (y.ofLp 0 - 1 / 2)) * (x.ofLp 1 - y.ofLp 1) = 0 by ring]

private lemma rot90Op_lipschitz : LipschitzWith 1 rot90Op := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, rot90Op, WithLp.ofLp_sub, Pi.sub_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [show ((1 / 2 - x.ofLp 1) - (1 / 2 - y.ofLp 1)) ^ 2 +
    ((x.ofLp 0 - 1 / 2) - (y.ofLp 0 - 1 / 2)) ^ 2 =
    (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 by ring]

/-- Midpoint $(1/2, 1/2)$ of the unit $2$-simplex $\Delta^2$. -/
@[expose] noncomputable def halfPoint2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

private lemma halfPoint2_sol :
    IsMixedVISolution rot90Op (charIndicator (Optimization.stdSimplex (Fin 2))) halfPoint2 := by
  rw [isMixedVISolution_charIndicator_iff, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨?_, fun y _ ↦ ?_⟩
  · rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [halfPoint2], ?_⟩
    simp [halfPoint2, Fin.sum_univ_two]; norm_num
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, rot90Op, halfPoint2, WithLp.ofLp_sub, Pi.sub_apply, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- **Intended-domain joint non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with the
shifted skew-symmetric $90^\circ$ rotation operator
$F(x_0, x_1) = (\frac{1}{2} - x_1, x_0 - \frac{1}{2})$ (monotone and $1$-Lipschitz, not strongly
monotone) and the unit-simplex constraint $\Delta^2$ ($g = \delta_{\Delta^2} \in \Gamma_0$), all
standing hypotheses of `alg1Orbit_converges` hold jointly and Algorithm 1 converges to a
solution. -/
theorem witness_rotation_simplex_convergence :
    let g := charIndicator (Optimization.stdSimplex (Fin 2))
    let s := alg1Orbit rot90Op g goldenRatio 1
      (alg1Init rot90Op g halfPoint2 halfPoint2 halfPoint2 1)
    ∃ xStar : EuclideanSpace ℝ (Fin 2),
      IsMixedVISolution rot90Op g xStar ∧ Tendsto (fun k ↦ (s k).xCurr) atTop (𝓝 xStar) :=
  alg1Orbit_converges
    (inGamma0_charIndicator Optimization.stdSimplex_nonempty Optimization.convex_stdSimplex
      Optimization.isClosed_stdSimplex)
    rot90Op_monotone rot90Op_lipschitz.locallyLipschitz ⟨halfPoint2, halfPoint2_sol⟩
    one_lt_goldenRatio le_rfl zero_lt_one zero_lt_one halfPoint2 halfPoint2 halfPoint2

/-- **Compiling counterexample for Formalization Note 3** (`main.tex` line 887): on
$\mathcal{V} = \mathbb{R}$ with the $1$-Lipschitz, $1$-strongly-monotone operator $F(x) = x$
(unique VI solution $0 \in \mathbb{R}$) and $g = 0 \in \Gamma_0(\mathbb{R})$, taking $\hat{x} = 2$,
$r = 1$, and the boundary point $\tilde{x} = 1$ gives $|\tilde{x} - \hat{x}| = 1 \le r$ and
$e_1(\tilde{x}) = 0$, yet $\tilde{x} = 1$ is not a solution of the variational inequality. -/
theorem erratum_restrictedGap_boundary_not_solution :
    let F : ℝ → ℝ := fun x ↦ x
    let g : ℝ → EReal := 0
    GameTheory.IsMonotoneOperatorOn Set.univ F ∧ LipschitzWith 1 F ∧
      (∃ xStar : ℝ, IsMixedVISolution F g xStar) ∧
      ‖(1 : ℝ) - 2‖ ≤ 1 ∧ restrictedGap F g 2 1 1 = 0 ∧ ¬ IsMixedVISolution F g 1 := by
  refine ⟨?_, LipschitzWith.id, ⟨0, isMixedVISolution_zero_iff.mpr rfl⟩, ?_, ?_, ?_⟩
  · rw [GameTheory.isMonotoneOperatorOn_iff]; intro x _ y _
    exact real_inner_self_nonneg
  · norm_num
  · rw [restrictedGap_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, ⟨1, ⟨EReal.coe_ne_top 0,
        by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num⟩,
        by simp⟩⟩ ?_
      rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      dsimp only
      rw [meritPsi_zero_right]
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith
    · exact le_csSup (bddAbove_image_meritPsi_restrictedBallDom inGamma0_zero continuous_id 2
        zero_le_one 1) ⟨1, ⟨EReal.coe_ne_top 0,
          by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num⟩,
        by simp⟩
  · rw [isMixedVISolution_zero_iff]; norm_num

/-- **Compiling counterexample for Formalization Note 4** (`main.tex` line 888): with $F(x) = 1$,
$g = 0$, $x = 0$, $k = 2$, weights $\lambda_1 = 3, \lambda_2 = 1$, and iterates $x^1 = 2, x^2 = 0$,
$\Psi(0, X_2) = \frac{3}{2} > \frac{1}{2} =
\frac{\Psi(0, x^1) + \Psi(0, x^2)}{\lambda_1 + \lambda_2}$,
showing that the weights $\lambda_i$ cannot be omitted from the numerator in line 888. -/
theorem erratum_ergodicAvg_unweighted_sum_fails :
    let F : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → EReal := 0
    let lam : ℕ → ℝ := fun i ↦ if i = 1 then 3 else 1
    let xSeq : ℕ → ℝ := fun i ↦ if i = 1 then 2 else 0
    (∑ i ∈ Finset.Icc 1 2, meritPsi F g 0 (xSeq i)) / (∑ i ∈ Finset.Icc 1 2, lam i) <
      meritPsi F g 0 (ergodicAvg lam xSeq 2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
  simp [hIcc, ergodicAvg_apply]
  norm_num

end NonVacuityAndErrata

end Papers.arxiv_2604_03658
