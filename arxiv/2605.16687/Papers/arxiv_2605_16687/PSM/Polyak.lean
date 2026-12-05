module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.PSM.ConvergenceBounds

import Mathlib.Analysis.Convex.Continuous

/-!
# Polyak Stepsize Convergence for the Projected Subgradient Method

Monotone squared-distance convergence, finite-step sublevel reachability, subsequential
convergence, and full-sequence convergence under Polyak stepsizes for the deterministic projected
subgradient method (PSM) on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

- `psm_polyak_norm_sq_converges`: monotonicity and convergence of $\{\|x^k - x^*\|^2\}$
  (Theorem 4.2, Part 1, `\eqref{le3-2}`).
- `psm_polyak_inf_le`: reachability below $\rho + \delta$ for any $\delta > 0$
  (Theorem 4.2, Part 2).
- `psm_polyak_subseq_converges`: convergent subsequence in $S(n, s)$ attaining value $\rho$
  (Theorem 4.2, Part 3a).
- `psm_polyak_full_converges`: full-sequence convergence $x^k \to \tilde{x} \in S(n, s)$ and
  $F_\tau(x^k) \to \rho$ (Theorem 4.2, Part 3b).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 4.1
(Theorem 4.2, `main.tex:956-1010`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Convergence under Polyak Stepsizes (Theorem 4.2) -/

section PolyakConvergence

private theorem polyak_grad_ne_zero {n : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk dk xStar : EuclideanSpace ℝ (Fin n)} {L_tau rho : ℝ}
    (hsub : dk ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xk)
    (hlip : ‖dk‖ ≤ L_tau)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho) (hrho_gt : rho < F_tau xk) :
    dk ≠ 0 := by
  intro hd0
  have hL : 0 ≤ L_tau := (norm_nonneg dk).trans hlip
  have h1 := mem_erealSubdifferential_coe_iff.mp hsub xStar
  rw [hd0, inner_zero_left, add_zero] at h1
  nlinarith [norm_nonneg xStar]

private theorem polyak_one_step_norm_sq {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk dk xNext xStar : EuclideanSpace ℝ (Fin n)} {alphak sk L_tau rho : ℝ}
    (hsub : dk ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xk)
    (hlip : ‖dk‖ ≤ L_tau) (hxk : xk ∈ sparseSet n s)
    (hproj : IsSparseProj s (xk - alphak • dk) xNext)
    (hpolyak : alphak = sk * (F_tau xk - rho) / ‖dk‖ ^ 2)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho) (hrho_gt : rho < F_tau xk)
    (hsk : 0 < sk) :
    ‖xNext - xStar‖ ^ 2 ≤
      ‖xk - xStar‖ ^ 2 + sk * (sk - 2) * (F_tau xk - rho) ^ 2 / ‖dk‖ ^ 2 := by
  have hd0 : dk ≠ 0 := polyak_grad_ne_zero hsub hlip hrho_low hrho_gt
  have hdn : ‖dk‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
  have hgap : 0 < F_tau xk - rho := sub_pos.mpr hrho_gt
  have halpha : 0 ≤ alphak := by rw [hpolyak]; positivity
  have h1 := psm_step_le_inner xStar halpha hxk hproj
  have h2 : ⟪dk, xStar - xk⟫_ℝ ≤ F_tau xStar - F_tau xk := by
    linarith [mem_erealSubdifferential_coe_iff.mp hsub xStar]
  have ha : 2 * alphak * (‖dk‖ * ‖xStar‖ + ⟪dk, xStar - xk⟫_ℝ) ≤
      2 * alphak * (-(F_tau xk - rho)) :=
    mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg xStar)]) (by positivity)
  have h6 : alphak ^ 2 * ‖dk‖ ^ 2 + 2 * alphak * (-(F_tau xk - rho)) =
      sk * (sk - 2) * (F_tau xk - rho) ^ 2 / ‖dk‖ ^ 2 := by
    rw [hpolyak]; field_simp; ring
  linarith

/-- Theorem 4.2, Part 1 (`main.tex:959`, `\eqref{le3-2}`): under Polyak stepsizes
$\alpha_k = s_k (F_\tau(x^k) - \rho) / \|d^k\|^2$ with $0 < s_k \le \beta < 2$,
the sequence $\{\|x^k - x^*\|^2\}$ is monotone decreasing and converges. -/
theorem psm_polyak_norm_sq_converges {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha sSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau rho beta : ℝ}
    (hsub : ∀ k ≥ 1,
      d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k))
    (hlip : ∀ k ≥ 1, ‖d k‖ ≤ L_tau) (hx : ∀ k ≥ 1, x k ∈ sparseSet n s)
    (hproj : ∀ k ≥ 1, IsSparseProj s (x k - alpha k • d k) (x (k + 1)))
    (hpolyak : ∀ k ≥ 1, alpha k = sSeq k * (F_tau (x k) - rho) / ‖d k‖ ^ 2)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho)
    (hrho_gt : ∀ k ≥ 1, rho < F_tau (x k))
    (hs_pos : ∀ k ≥ 1, 0 < sSeq k) (hs_le : ∀ k ≥ 1, sSeq k ≤ beta) (hbeta : beta < 2) :
    ∃ L : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 L) := by
  have hant : Antitone (fun m : ℕ ↦ ‖x (m + 1) - xStar‖ ^ 2) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hstep := polyak_one_step_norm_sq (hsub _ hm1) (hlip _ hm1) (hx _ hm1) (hproj _ hm1)
      (hpolyak _ hm1) hrho_low (hrho_gt _ hm1) (hs_pos _ hm1)
    have hneg : sSeq (m + 1) * (sSeq (m + 1) - 2) * (F_tau (x (m + 1)) - rho) ^ 2 /
        ‖d (m + 1)‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hs_pos _ hm1).le (by linarith [hs_le _ hm1]))
        (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hbdd : BddBelow (Set.range (fun m : ℕ ↦ ‖x (m + 1) - xStar‖ ^ 2)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact sq_nonneg _⟩
  refine ⟨⨅ m : ℕ, ‖x (m + 1) - xStar‖ ^ 2, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciInf hant hbdd

/-- Theorem 4.2, Part 2 (`main.tex:960`, `979-993`): for every $\delta > 0$, there exists
$k_0 \ge 1$ such that $F_\tau(x^{k_0}) \le \rho + \delta$. -/
theorem psm_polyak_inf_le {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha sSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau rho beta : ℝ}
    (hsub : ∀ k ≥ 1,
      d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k))
    (hlip : ∀ k ≥ 1, ‖d k‖ ≤ L_tau) (hx : ∀ k ≥ 1, x k ∈ sparseSet n s)
    (hproj : ∀ k ≥ 1, IsSparseProj s (x k - alpha k • d k) (x (k + 1)))
    (hpolyak : ∀ k ≥ 1, alpha k = sSeq k * (F_tau (x k) - rho) / ‖d k‖ ^ 2)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho)
    (hrho_gt : ∀ k ≥ 1, rho < F_tau (x k))
    (hs_pos : ∀ k ≥ 1, 0 < sSeq k) (hs_le : ∀ k ≥ 1, sSeq k ≤ beta) (hbeta : beta < 2)
    (hs_not_sum : ¬ Summable sSeq)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ k ≥ 1, F_tau (x k) ≤ rho + delta := by
  by_contra hcontra
  push Not at hcontra
  have hL : 0 < L_tau :=
    (norm_pos_iff.mpr (polyak_grad_ne_zero (hsub 1 le_rfl) (hlip 1 le_rfl) hrho_low
      (hrho_gt 1 le_rfl))).trans_le (hlip 1 le_rfl)
  have h2b : 0 < 2 - beta := sub_pos.mpr hbeta
  set c : ℝ := (2 - beta) * delta ^ 2 / L_tau ^ 2
  have hc : 0 < c := by positivity
  have hstep : ∀ k ≥ 1, c * sSeq k ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2 := by
    intro k hk
    have hdn : 0 < ‖d k‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (polyak_grad_ne_zero (hsub k hk) (hlip k hk) hrho_low
        (hrho_gt k hk)))
    have h1 := polyak_one_step_norm_sq (hsub k hk) (hlip k hk) (hx k hk) (hproj k hk)
      (hpolyak k hk) hrho_low (hrho_gt k hk) (hs_pos k hk)
    have hgap_sq : delta ^ 2 ≤ (F_tau (x k) - rho) ^ 2 :=
      pow_le_pow_left₀ hdelta.le (by linarith [hcontra k hk]) 2
    have hsk_pos : 0 < sSeq k := hs_pos k hk
    have hb_nonneg : 0 ≤ 2 - sSeq k := by linarith [hs_le k hk]
    have hmul : (2 - beta) * delta ^ 2 * sSeq k ≤
        sSeq k * (2 - sSeq k) * (F_tau (x k) - rho) ^ 2 := by
      have hmul1 := mul_le_mul_of_nonneg_left (by linarith [hs_le k hk] : 2 - beta ≤ 2 - sSeq k)
        hsk_pos.le
      linarith [mul_le_mul hmul1 hgap_sq (sq_nonneg delta) (mul_nonneg hsk_pos.le hb_nonneg)]
    have hdiv : c * sSeq k ≤ -(sSeq k * (sSeq k - 2) * (F_tau (x k) - rho) ^ 2 / ‖d k‖ ^ 2) := by
      have hd := div_le_div₀ (mul_nonneg (mul_nonneg hsk_pos.le hb_nonneg) (sq_nonneg _))
        hmul hdn (pow_le_pow_left₀ (norm_nonneg _) (hlip k hk) 2)
      have hc_eq : c * sSeq k = (2 - beta) * delta ^ 2 * sSeq k / L_tau ^ 2 := by dsimp [c]; ring
      have hneg_eq : -(sSeq k * (sSeq k - 2) * (F_tau (x k) - rho) ^ 2 / ‖d k‖ ^ 2) =
          sSeq k * (2 - sSeq k) * (F_tau (x k) - rho) ^ 2 / ‖d k‖ ^ 2 := by ring
      linarith
    linarith
  have hsum_shift : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, c * sSeq (m + 1) ≤ ‖x 1 - xStar‖ ^ 2 - ‖x (N + 1) - xStar‖ ^ 2 := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep (N + 1) (Nat.le_add_left 1 N)]
  have hsum_bdd : ∀ N : ℕ, ∑ m ∈ Finset.range N, sSeq (m + 1) ≤ ‖x 1 - xStar‖ ^ 2 / c := by
    intro N; rw [le_div_iff₀' hc, Finset.mul_sum]
    linarith [hsum_shift N, sq_nonneg ‖x (N + 1) - xStar‖]
  exact hs_not_sum ((summable_nat_add_iff 1).mp
    (summable_of_sum_range_le (fun m ↦ (hs_pos _ (Nat.le_add_left 1 m)).le) hsum_bdd))

private theorem polyak_next_index {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha sSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau rho beta : ℝ}
    (hsub : ∀ k ≥ 1,
      d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k))
    (hlip : ∀ k ≥ 1, ‖d k‖ ≤ L_tau) (hx : ∀ k ≥ 1, x k ∈ sparseSet n s)
    (hproj : ∀ k ≥ 1, IsSparseProj s (x k - alpha k • d k) (x (k + 1)))
    (hpolyak : ∀ k ≥ 1, alpha k = sSeq k * (F_tau (x k) - rho) / ‖d k‖ ^ 2)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho)
    (hrho_gt : ∀ k ≥ 1, rho < F_tau (x k))
    (hs_pos : ∀ k ≥ 1, 0 < sSeq k) (hs_le : ∀ k ≥ 1, sSeq k ≤ beta) (hbeta : beta < 2)
    (hs_not_sum : ¬ Summable sSeq)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∃ k : ℕ, N < k ∧ F_tau (x k) ≤ rho + 1 / ((m : ℝ) + 1) := by
  set prevMin : ℝ := (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun j ↦ F_tau (x j)
  have hprev_gt : rho < prevMin :=
    (Finset.lt_inf'_iff _).mpr fun j hj ↦ hrho_gt j (Finset.mem_Icc.mp hj).1
  set delta : ℝ := min (1 / ((m : ℝ) + 1)) ((prevMin - rho) / 2)
  have hdelta : 0 < delta := lt_min (by positivity) (by linarith)
  obtain ⟨k, hk1, hfk⟩ := psm_polyak_inf_le hsub hlip hx hproj hpolyak hrho_low hrho_gt
    hs_pos hs_le hbeta hs_not_sum hdelta
  refine ⟨k, ?_, hfk.trans (by linarith [min_le_left (1 / ((m : ℝ) + 1)) ((prevMin - rho) / 2)])⟩
  by_contra hleN; push Not at hleN
  have hmin_le : prevMin ≤ F_tau (x k) := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hk1, hleN⟩)
  linarith [min_le_right (1 / ((m : ℝ) + 1)) ((prevMin - rho) / 2)]

/-- Theorem 4.2, Part 3a (`main.tex:961`, `994-1004`): there exists a subsequence $\{x^{\phi(i)}\}$
converging to a point $\tilde{x} \in S$ with $F_\tau(\tilde{x}) = \rho$. -/
theorem psm_polyak_subseq_converges {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ F_tau)
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha sSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau rho beta : ℝ}
    (hsub : ∀ k ≥ 1,
      d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k))
    (hlip : ∀ k ≥ 1, ‖d k‖ ≤ L_tau) (hx : ∀ k ≥ 1, x k ∈ sparseSet n s)
    (hproj : ∀ k ≥ 1, IsSparseProj s (x k - alpha k • d k) (x (k + 1)))
    (hpolyak : ∀ k ≥ 1, alpha k = sSeq k * (F_tau (x k) - rho) / ‖d k‖ ^ 2)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho)
    (hrho_gt : ∀ k ≥ 1, rho < F_tau (x k))
    (hs_pos : ∀ k ≥ 1, 0 < sSeq k) (hs_le : ∀ k ≥ 1, sSeq k ≤ beta) (hbeta : beta < 2)
    (hs_not_sum : ¬ Summable sSeq) :
    ∃ (phi : ℕ → ℕ) (xTilde : EuclideanSpace ℝ (Fin n)),
      StrictMono phi ∧ xTilde ∈ sparseSet n s ∧
        Tendsto (fun i ↦ x (phi i)) atTop (𝓝 xTilde) ∧ F_tau xTilde = rho := by
  have hex0 : ∃ k ≥ 1, F_tau (x k) ≤ rho + 1 := by
    simpa using psm_polyak_inf_le hsub hlip hx hproj hpolyak hrho_low hrho_gt
      hs_pos hs_le hbeta hs_not_sum zero_lt_one
  let hrec : ∀ m : ℕ, {k : ℕ // 1 ≤ k ∧ F_tau (x k) ≤ rho + 1 / ((m : ℝ) + 1)} :=
    Nat.rec
      ⟨Classical.choose hex0, (Classical.choose_spec hex0).1,
        by simpa using (Classical.choose_spec hex0).2⟩
      fun m ih ↦
        let hex := polyak_next_index hsub hlip hx hproj hpolyak hrho_low hrho_gt
          hs_pos hs_le hbeta hs_not_sum ih.2.1 (m + 1)
        ⟨Classical.choose hex, le_of_lt (ih.2.1.trans_lt (Classical.choose_spec hex).1),
          by simpa [Nat.cast_add] using (Classical.choose_spec hex).2⟩
  let K : ℕ → ℕ := fun m ↦ (hrec m).1
  have hK1 : ∀ m : ℕ, 1 ≤ K m := fun m ↦ (hrec m).2.1
  have hKf : ∀ m : ℕ, F_tau (x (K m)) ≤ rho + 1 / ((m : ℝ) + 1) := fun m ↦ (hrec m).2.2
  have hK_mono : StrictMono K := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (polyak_next_index hsub hlip hx hproj hpolyak hrho_low hrho_gt
      hs_pos hs_le hbeta hs_not_sum (hrec m).2.1 (m + 1))).1
  obtain ⟨L, hL_lim⟩ := psm_polyak_norm_sq_converges hsub hlip hx hproj hpolyak hrho_low
    hrho_gt hs_pos hs_le hbeta
  obtain ⟨B, hB⟩ := hL_lim.bddAbove_range
  set R : ℝ := Real.sqrt (max B 0)
  have hball : ∀ m : ℕ, x (K m) ∈ Metric.closedBall xStar R := fun m ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt ((hB ⟨K m, rfl⟩).trans (le_max_left B 0)))
  obtain ⟨xTilde, _, ψ, hψ_mono, hsub_lim⟩ :=
    (isCompact_closedBall xStar R).tendsto_subseq hball
  refine ⟨K ∘ ψ, xTilde, hK_mono.comp hψ_mono, ?_, hsub_lim, ?_⟩
  · exact (isClosed_sparseSet n s).mem_of_tendsto hsub_lim
      (Eventually.of_forall fun i ↦ hx (K (ψ i)) (hK1 (ψ i)))
  · have hcont : Continuous F_tau := (ConvexOn.locallyLipschitz hconv).continuous
    have h0 : Tendsto (fun i : ℕ ↦ 1 / (((ψ i : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have hup : Tendsto (fun i : ℕ ↦ rho + 1 / (((ψ i : ℕ) : ℝ) + 1)) atTop (𝓝 rho) := by
      simpa using tendsto_const_nhds.add h0
    exact tendsto_nhds_unique ((hcont.tendsto xTilde).comp hsub_lim)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun i ↦ (hrho_gt (K (ψ i)) (hK1 (ψ i))).le) (fun i ↦ hKf (ψ i)))

private theorem polyak_step_norm_sq_le_of_ortho {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk dk xNext xTilde : EuclideanSpace ℝ (Fin n)} {alphak sk beta rho : ℝ}
    (hsub : dk ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xk)
    (hproj : IsSparseProj s (xk - alphak • dk) xNext)
    (hpolyak : alphak = sk * (F_tau xk - rho) / ‖dk‖ ^ 2)
    (hrho_eq : F_tau xTilde = rho) (hrho_gt : rho < F_tau xk)
    (hsk_pos : 0 < sk) (hsk_le : sk ≤ beta) (hbeta : beta < 2)
    (hortho : ⟪xNext - (xk - alphak • dk), xTilde⟫_ℝ = 0) :
    ‖xNext - xTilde‖ ^ 2 ≤ ‖xk - xTilde‖ ^ 2 := by
  have hsub_t : ⟪dk, xTilde - xk⟫_ℝ ≤ -(F_tau xk - rho) := by
    linarith [mem_erealSubdifferential_coe_iff.mp hsub xTilde]
  have hd0 : dk ≠ 0 := fun h ↦ by rw [h, inner_zero_left] at hsub_t; linarith
  have hdn : ‖dk‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
  have hgap : 0 < F_tau xk - rho := sub_pos.mpr hrho_gt
  have halpha : 0 ≤ alphak := by rw [hpolyak]; positivity
  have hid := psm_step_norm_sq_eq xTilde hproj
  have ha3 : 2 * alphak * ⟪dk, xTilde - xk⟫_ℝ ≤ 2 * alphak * (-(F_tau xk - rho)) :=
    mul_le_mul_of_nonneg_left hsub_t (by positivity)
  have halg : alphak ^ 2 * ‖dk‖ ^ 2 + 2 * alphak * (-(F_tau xk - rho)) =
      sk * (sk - 2) * (F_tau xk - rho) ^ 2 / ‖dk‖ ^ 2 := by
    rw [hpolyak]; field_simp; ring
  have hneg : sk * (sk - 2) * (F_tau xk - rho) ^ 2 / ‖dk‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hsk_pos.le (by linarith)) (sq_nonneg _)) (sq_nonneg _)
  linarith [sq_nonneg ‖xNext - (xk - alphak • dk)‖]

private theorem supportSet_subset_of_proj_near {n s : ℕ}
    {z y xTilde : EuclideanSpace ℝ (Fin n)} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hxTilde : xTilde ∈ sparseSet n s) (hproj : IsSparseProj s z y)
    (hsupp : ∀ j ∈ supportSet xTilde, m₀ / 2 < |z j|)
    (hout : ∀ l ∉ supportSet xTilde, |z l| < m₀ / 2) :
    supportSet xTilde ⊆ supportSet y := by
  by_contra hnot
  rw [Finset.subset_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨j₀, hj₀_in, hj₀_out⟩
  set J := supportSet y
  have hJ_card : J.card ≤ s := by simpa [J] using (isSparseProj_iff.mp hproj).1
  have hxT_card : (supportSet xTilde).card ≤ s := by simpa using hxTilde
  have hj₀_pos : 0 < z j₀ ^ 2 :=
    sq_pos_iff.mpr (abs_pos.mp ((half_pos hm₀).trans (hsupp j₀ hj₀_in)))
  by_cases hlt : J.card < s
  · have hsum := hproj.sum_compl_sq_le ((Finset.card_insert_le j₀ J).trans (by omega))
    have hsplit : ∑ i : Fin n, (if i ∈ J then (0 : ℝ) else z i ^ 2) =
        z j₀ ^ 2 + ∑ i : Fin n, (if i ∈ insert j₀ J then 0 else z i ^ 2) := by
      have hid : z j₀ ^ 2 = ∑ i : Fin n, (if i = j₀ then z i ^ 2 else 0) := by simp
      rw [hid, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = j₀ <;> simp [hi, hj₀_out]
    linarith
  · have hJ_eq : J.card = s := by omega
    have hnot_sub : ¬ J ⊆ supportSet xTilde := fun hsub ↦ by
      have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hj₀_in, hsub⟩)
      rw [Finset.card_insert_of_notMem hj₀_out, hJ_eq] at hcard; omega
    obtain ⟨j₁, hj₁_in, hj₁_out⟩ := Finset.not_subset.mp hnot_sub
    have hne : j₀ ≠ j₁ := fun h ↦ hj₁_out (h ▸ hj₀_in)
    set J' := insert j₀ (J.erase j₁)
    have hJ'_card : J'.card ≤ s := by
      have h1 : (J.erase j₁).card = J.card - 1 := Finset.card_erase_of_mem hj₁_in
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j₁, hj₁_in⟩
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hsum := hproj.sum_compl_sq_le hJ'_card
    have hbal : (∑ i : Fin n, (if i ∈ J then (0 : ℝ) else z i ^ 2)) + z j₁ ^ 2 =
        (∑ i : Fin n, (if i ∈ J' then (0 : ℝ) else z i ^ 2)) + z j₀ ^ 2 := by
      have hid1 : z j₁ ^ 2 = ∑ i : Fin n, (if i = j₁ then z i ^ 2 else 0) := by simp
      have hid0 : z j₀ ^ 2 = ∑ i : Fin n, (if i = j₀ then z i ^ 2 else 0) := by simp
      rw [hid1, hid0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi0 : i = j₀ <;> by_cases hi1 : i = j₁ <;>
          simp [J', hi0, hi1, hj₀_out, hj₁_in, hne, hne.symm]
    have hlt_sq : z j₁ ^ 2 < z j₀ ^ 2 :=
      sq_lt_sq.mpr ((hout j₁ hj₁_out).trans (hsupp j₀ hj₀_in))
    linarith

private theorem polyak_local_fejer_step {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk dk xNext xTilde : EuclideanSpace ℝ (Fin n)} {alphak sk beta rho m₀ : ℝ}
    (hm₀ : 0 < m₀) (hxTilde : xTilde ∈ sparseSet n s)
    (hm₀_le : ∀ j ∈ supportSet xTilde, m₀ ≤ |xTilde j|)
    (hsub : dk ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xk)
    (hproj : IsSparseProj s (xk - alphak • dk) xNext)
    (hpolyak : alphak = sk * (F_tau xk - rho) / ‖dk‖ ^ 2)
    (hrho_eq : F_tau xTilde = rho) (hrho_gt : rho < F_tau xk)
    (hsk_pos : 0 < sk) (hsk_le : sk ≤ beta) (hbeta : beta < 2)
    (hnear : ‖xk - xTilde‖ < m₀ / 6) :
    ‖xNext - xTilde‖ ^ 2 ≤ ‖xk - xTilde‖ ^ 2 := by
  have hsub_t : F_tau xk - rho ≤ ⟪dk, xk - xTilde⟫_ℝ := by
    have h1 := mem_erealSubdifferential_coe_iff.mp hsub xTilde
    rw [← neg_sub xk xTilde, inner_neg_right] at h1; linarith
  have hcs : ⟪dk, xk - xTilde⟫_ℝ ≤ ‖dk‖ * ‖xk - xTilde‖ := real_inner_le_norm _ _
  have hgap : 0 < F_tau xk - rho := sub_pos.mpr hrho_gt
  have hdn_pos : 0 < ‖dk‖ := by
    by_contra h; have h0 : ‖dk‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _); nlinarith
  have hdiv_le : (F_tau xk - rho) / ‖dk‖ ≤ ‖xk - xTilde‖ := (div_le_iff₀ hdn_pos).mpr (by linarith)
  have halpha : 0 ≤ alphak := by rw [hpolyak]; positivity
  have hstep_norm : ‖alphak • dk‖ ≤ 2 * ‖xk - xTilde‖ := by
    calc ‖alphak • dk‖ = alphak * ‖dk‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg halpha]
      _ = sk * ((F_tau xk - rho) / ‖dk‖) := by rw [hpolyak]; field_simp
      _ ≤ 2 * ‖xk - xTilde‖ := mul_le_mul (by linarith) hdiv_le (by positivity) zero_le_two
  set zk := xk - alphak • dk
  have hzk_near : ‖zk - xTilde‖ < m₀ / 2 := by
    have htri : ‖zk - xTilde‖ ≤ ‖xk - xTilde‖ + ‖alphak • dk‖ := by
      have hdiff : zk - xTilde = (xk - xTilde) - alphak • dk := by dsimp [zk]; abel
      rw [hdiff]; exact norm_sub_le _ _
    linarith
  have hcoord : ∀ i : Fin n, |zk i - xTilde i| ≤ ‖zk - xTilde‖ := fun i ↦ by
    have hsq : (zk i - xTilde i) ^ 2 ≤ ‖zk - xTilde‖ ^ 2 := by
      rw [norm_sq_sub_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (zk j - xTilde j)) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq
  have hsupp : ∀ j ∈ supportSet xTilde, m₀ / 2 < |zk j| := fun j hj ↦ by
    have htri := abs_add_le (xTilde j - zk j) (zk j)
    rw [sub_add_cancel, abs_sub_comm] at htri
    linarith [hm₀_le j hj, (hcoord j).trans_lt hzk_near]
  have hout : ∀ l ∉ supportSet xTilde, |zk l| < m₀ / 2 := fun l hl ↦ by
    simpa [eq_zero_of_notMem_supportSet hl] using (hcoord l).trans_lt hzk_near
  have hsub_supp := supportSet_subset_of_proj_near hm₀ hxTilde hproj hsupp hout
  have hortho : ⟪xNext - zk, xTilde⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    by_cases hi : i ∈ supportSet xTilde
    · simp [hproj.apply_eq_of_mem_supportSet (hsub_supp hi)]
    · simp [eq_zero_of_notMem_supportSet hi]
  exact polyak_step_norm_sq_le_of_ortho
    hsub hproj hpolyak hrho_eq hrho_gt hsk_pos hsk_le hbeta hortho

/-- Theorem 4.2, Part 3b (`main.tex:961`, `1005-1009`): for every sparsity level
$s \in \mathbb{N}$, the entire sequence $\{x^k\}$ converges to $\tilde{x} \in S$ and
$F_\tau(x^k) \to \rho$. -/
theorem psm_polyak_full_converges {n s : ℕ}
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ F_tau)
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {alpha sSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {L_tau rho beta : ℝ}
    (hsub : ∀ k ≥ 1,
      d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k))
    (hlip : ∀ k ≥ 1, ‖d k‖ ≤ L_tau) (hx : ∀ k ≥ 1, x k ∈ sparseSet n s)
    (hproj : ∀ k ≥ 1, IsSparseProj s (x k - alpha k • d k) (x (k + 1)))
    (hpolyak : ∀ k ≥ 1, alpha k = sSeq k * (F_tau (x k) - rho) / ‖d k‖ ^ 2)
    (hrho_low : F_tau xStar + L_tau * ‖xStar‖ ≤ rho)
    (hrho_gt : ∀ k ≥ 1, rho < F_tau (x k))
    (hs_pos : ∀ k ≥ 1, 0 < sSeq k) (hs_le : ∀ k ≥ 1, sSeq k ≤ beta) (hbeta : beta < 2)
    (hs_not_sum : ¬ Summable sSeq) :
    ∃ xTilde ∈ sparseSet n s,
      Tendsto x atTop (𝓝 xTilde) ∧ Tendsto (fun k ↦ F_tau (x k)) atTop (𝓝 rho) ∧
        F_tau xTilde = rho := by
  obtain ⟨phi, xTilde, hphi_mono, hxTilde_mem, hphi_lim, hxTilde_eq⟩ :=
    psm_polyak_subseq_converges hconv hsub hlip hx hproj hpolyak
      hrho_low hrho_gt hs_pos hs_le hbeta hs_not_sum
  have htail_anti : ∃ K ≥ 1,
      ∀ t : ℕ, ‖x (K + t + 1) - xTilde‖ ^ 2 ≤ ‖x (K + t) - xTilde‖ ^ 2 := by
    by_cases hx0 : xTilde = 0
    · refine ⟨1, le_rfl, fun t ↦ ?_⟩
      have ht1 : 1 ≤ 1 + t := Nat.le_add_right 1 t
      exact polyak_step_norm_sq_le_of_ortho (hsub _ ht1) (hproj _ ht1) (hpolyak _ ht1)
        hxTilde_eq (hrho_gt _ ht1) (hs_pos _ ht1) (hs_le _ ht1) hbeta (by simp [hx0])
    · have hne : (supportSet xTilde).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hx0 <| by ext j; exact eq_zero_of_notMem_supportSet (hemp ▸ Finset.notMem_empty j)
      set m₀ : ℝ := (supportSet xTilde).inf' hne fun j ↦ |xTilde j|
      have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff _).mpr fun j hj ↦
        abs_pos.mpr (mem_supportSet_iff.mp hj)
      have hm₀_le : ∀ j ∈ supportSet xTilde, m₀ ≤ |xTilde j| := fun j hj ↦ Finset.inf'_le _ hj
      have hloc : ∀ k ≥ 1, ‖x k - xTilde‖ < m₀ / 6 →
          ‖x (k + 1) - xTilde‖ ^ 2 ≤ ‖x k - xTilde‖ ^ 2 := fun k hk ↦
        polyak_local_fejer_step hm₀ hxTilde_mem hm₀_le (hsub _ hk) (hproj _ hk) (hpolyak _ hk)
          hxTilde_eq (hrho_gt _ hk) (hs_pos _ hk) (hs_le _ hk) hbeta
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hphi_lim (m₀ / 6) (by positivity)
      set i₀ := max N 1
      set K := phi i₀
      have hK1 : 1 ≤ K := (le_max_right N 1).trans (hphi_mono.id_le i₀)
      have hK_near : ‖x K - xTilde‖ < m₀ / 6 := by
        simpa [dist_eq_norm] using hN i₀ (le_max_left N 1)
      have hnear_all : ∀ t : ℕ, ‖x (K + t) - xTilde‖ < m₀ / 6 := fun t ↦ by
        induction t with
        | zero => simpa using hK_near
        | succ t ih =>
          have hsq := hloc (K + t) (hK1.trans (Nat.le_add_right K t)) ih
          have hnorm_le : ‖x (K + t + 1) - xTilde‖ ≤ ‖x (K + t) - xTilde‖ := by
            simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
          exact hnorm_le.trans_lt ih
      exact ⟨K, hK1, fun t ↦ hloc (K + t) (hK1.trans (Nat.le_add_right K t)) (hnear_all t)⟩
  obtain ⟨K, _, hK_anti⟩ := htail_anti
  have hant : Antitone (fun t : ℕ ↦ ‖x (t + K) - xTilde‖ ^ 2) :=
    antitone_nat_of_succ_le fun t ↦ by simpa [Nat.add_comm, Nat.add_assoc] using hK_anti t
  have hbdd : BddBelow (Set.range (fun t : ℕ ↦ ‖x (t + K) - xTilde‖ ^ 2)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact sq_nonneg _⟩
  set M : ℝ := ⨅ t : ℕ, ‖x (t + K) - xTilde‖ ^ 2
  have hM_lim : Tendsto (fun k ↦ ‖x k - xTilde‖ ^ 2) atTop (𝓝 M) :=
    (tendsto_add_atTop_iff_nat K).mp (tendsto_atTop_ciInf hant hbdd)
  have hsub_zero : Tendsto (fun i ↦ ‖x (phi i) - xTilde‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hphi_lim).pow 2
  have hM0 : M = 0 := tendsto_nhds_unique (hM_lim.comp hphi_mono.tendsto_atTop) hsub_zero
  rw [hM0] at hM_lim
  have hx_lim : Tendsto x atTop (𝓝 xTilde) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - xTilde‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hM_lim
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hcont : Continuous F_tau := (ConvexOn.locallyLipschitz hconv).continuous
  exact ⟨xTilde, hxTilde_mem, hx_lim, hxTilde_eq ▸ (hcont.tendsto xTilde).comp hx_lim, hxTilde_eq⟩

end PolyakConvergence

end Papers.arxiv_2605_16687
