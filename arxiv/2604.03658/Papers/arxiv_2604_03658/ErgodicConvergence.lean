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

public import Papers.arxiv_2604_03658.VariableMomentum

/-!
# Switching Regimes, Telescoping Inequalities, and Ergodic Convergence for Algorithm 2

Telescoping Lyapunov inequalities across the three momentum-switching scenarios of Algorithm 2
(always-negative large-momentum summation, small-momentum golden-ratio regime, and arbitrary
switching with boundary defect accumulation), uniform boundedness of initial Lyapunov constants on
restricted balls, and the $\mathcal{O}(k^{-1})$ ergodic convergence rate in restricted gap.

## Main declarations

- **Switching boundary defect and general telescoping**: `alg2SwitchStepDefect`,
  `alg2SwitchStepDefect_def`, `alg2SwitchStepDefect_apply`, `alg2SwitchDefect`,
  `alg2SwitchDefect_def`, `alg2SwitchDefect_apply`, `alg2Orbit_telescoping_general`.
- **Three switching scenarios**: `alg2AcceptedOrbit_no_reset_invariants`,
  `alg2Orbit_telescoping_of_no_reset`, `alg2Orbit_telescoping_of_small_phi`,
  `div_sub_one_anti`, `alg2Orbit_small_to_large_step1`, `alg2Orbit_large_step`,
  `alg2Orbit_small_to_large_two_step`, `alg2Orbit_large_to_small_step1`, `alg2Orbit_small_step`,
  `alg2Orbit_large_to_small_two_step`.
- **Uniform Lyapunov bound and ergodic convergence rate**:
  `exists_uniform_bound_on_restrictedBallDom`, `restrictedGap_ergodicAvg_le_div_sum`,
  `restrictedGap_ergodicAvg_le_div_nat`, `alg2Orbit_ergodic_convergence_of_no_reset`,
  `alg2Orbit_ergodic_convergence_of_small_phi`, `alg2Orbit_ergodic_convergence_of_bdd_switch`,
  `alg2Orbit_ergodic_convergence_rate_of_no_reset`,
  `alg2Orbit_ergodic_convergence_rate_of_small_phi`,
  `alg2Orbit_ergodic_convergence_rate_of_bdd_switch`.

## Source correspondence

Read against `main.tex` (`arXiv:2604.03658v1`):

- Section III (lines 471–522): Scenario (i) (`alg2AcceptedOrbit_no_reset_invariants`,
  `alg2Orbit_telescoping_of_no_reset`), Scenario (ii) (`alg2Orbit_telescoping_of_small_phi`),
  Scenario (iii) and Eqs. (15)–(18) (`div_sub_one_anti`, `alg2Orbit_small_to_large_step1`,
  `alg2Orbit_large_step`, `alg2Orbit_small_to_large_two_step`, `alg2Orbit_large_to_small_step1`,
  `alg2Orbit_small_step`, `alg2Orbit_large_to_small_two_step`), and Eq. (19)
  (`alg2SwitchStepDefect`, `alg2SwitchDefect`, `alg2Orbit_telescoping_general`).
- Theorem 3.1 (Section III, lines 526–533; Section V Appendix, lines 882–895):
  `exists_uniform_bound_on_restrictedBallDom`, `restrictedGap_ergodicAvg_le_div_sum`,
  `restrictedGap_ergodicAvg_le_div_nat`, `alg2Orbit_ergodic_convergence_of_no_reset`,
  `alg2Orbit_ergodic_convergence_of_small_phi`, `alg2Orbit_ergodic_convergence_of_bdd_switch`,
  and their Lipschitz $\mathcal{O}(k^{-1})$ corollaries.

## Formalization notes

- In Section III, Scenario (iii) (lines 494–521), $\mathrm{sum}^1 \le 0$ controls distance to a VI
  solution $x^*$ (where $\Psi(x^*, x^m) \ge 0$) rather than arbitrary $x \in \mathcal{U}$;
  `alg2Orbit_ergodic_convergence_of_bdd_switch` and
  `alg2Orbit_ergodic_convergence_rate_of_bdd_switch` state the Scenario (iii) ergodic bound under
  an explicit uniform upper bound `alg2SwitchDefect ... ≤ B` on $\mathcal{U}$.
- In Theorem 3.1 (lines 529–532, 894), dividing $M$ by $\sum_{i=1}^k \lambda_i \ge k \lambda_{\min}$
  gives $(M / \lambda_{\min}) / k$ (`restrictedGap_ergodicAvg_le_div_nat`).
- In the Section V (Appendix) proof of Theorem 3.1 (line 888), the intermediate fraction omits the
  weights $\lambda_i$ inside $\sum_{i=1}^k \lambda_i \Psi(x, x^i)$;
  `restrictedGap_ergodicAvg_le_div_sum` uses the weighted Jensen bound `meritPsi_ergodicAvg_le`.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal InnerProductSpace

namespace Papers.arxiv_2604_03658

open VariationalAnalysis

/-! ### 1. Telescoping helpers and general switching descent inequality -/

section TelescopingAndSwitching

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (f (i + 1) - f i) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hunion : Finset.Icc a (m + 1) = Finset.Icc a m ∪ {m + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
      Finset.sum_singleton, ih]
    ring

private lemma card_Icc_one (k : ℕ) (hk : 1 ≤ k) : (Finset.Icc 1 k).card = k := by
  rw [Nat.card_Icc]; omega

/-- Coefficient antitonicity $\frac{b}{b - 1} \le \frac{a}{a - 1}$ for $1 < a \le b$. -/
theorem div_sub_one_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Single-step switching and dissipation defect at accepted step `i` of Algorithm 2. -/
@[expose] noncomputable def alg2SwitchStepDefect (F : V → V) (g : V → EReal)
    (alpha phiBar lamBar : ℝ) (s : ℕ → MomentumSwitchState V) (x : V) (i : ℕ) : ℝ :=
  (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)) /
      (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)) - 1) -
    alg2AcceptedPhi F g alpha phiBar lamBar (s i) /
      (alg2AcceptedPhi F g alpha phiBar lamBar (s i) - 1)) * ‖(s (i + 1)).xBarPrev - x‖ ^ 2 +
    alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev (s (i + 1)).thetaPrev
      (alg2AcceptedPhi F g alpha phiBar lamBar (s i))
      (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)))
      (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev

/-- Definitional unfolding of `alg2SwitchStepDefect`. -/
theorem alg2SwitchStepDefect_def (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : ℕ → MomentumSwitchState V) (x : V) (i : ℕ) :
    alg2SwitchStepDefect F g alpha phiBar lamBar s x i =
      (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)) /
          (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)) - 1) -
        alg2AcceptedPhi F g alpha phiBar lamBar (s i) /
          (alg2AcceptedPhi F g alpha phiBar lamBar (s i) - 1)) * ‖(s (i + 1)).xBarPrev - x‖ ^ 2 +
        alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev (s (i + 1)).thetaPrev
          (alg2AcceptedPhi F g alpha phiBar lamBar (s i))
          (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)))
          (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev := rfl

/-- Pointwise evaluation formula for `alg2SwitchStepDefect`. -/
@[grind =] theorem alg2SwitchStepDefect_apply (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : ℕ → MomentumSwitchState V) (x : V) (i : ℕ) :
    alg2SwitchStepDefect F g alpha phiBar lamBar s x i =
      (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)) /
          (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)) - 1) -
        alg2AcceptedPhi F g alpha phiBar lamBar (s i) /
          (alg2AcceptedPhi F g alpha phiBar lamBar (s i) - 1)) * ‖(s (i + 1)).xBarPrev - x‖ ^ 2 +
        alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev (s (i + 1)).thetaPrev
          (alg2AcceptedPhi F g alpha phiBar lamBar (s i))
          (alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1)))
          (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev := rfl

/-- Cumulative switching and dissipation defect on `Finset.Icc k₀ (T - 1)` for Algorithm 2. -/
@[expose] noncomputable def alg2SwitchDefect (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : ℕ → MomentumSwitchState V) (x : V) (k₀ T : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k₀ (T - 1), alg2SwitchStepDefect F g alpha phiBar lamBar s x i

/-- Definitional unfolding of `alg2SwitchDefect`. -/
theorem alg2SwitchDefect_def (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : ℕ → MomentumSwitchState V) (x : V) (k₀ T : ℕ) :
    alg2SwitchDefect F g alpha phiBar lamBar s x k₀ T =
      ∑ i ∈ Finset.Icc k₀ (T - 1), alg2SwitchStepDefect F g alpha phiBar lamBar s x i := rfl

/-- Pointwise evaluation formula for `alg2SwitchDefect`. -/
@[grind =] theorem alg2SwitchDefect_apply (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : ℕ → MomentumSwitchState V) (x : V) (k₀ T : ℕ) :
    alg2SwitchDefect F g alpha phiBar lamBar s x k₀ T =
      ∑ i ∈ Finset.Icc k₀ (T - 1), alg2SwitchStepDefect F g alpha phiBar lamBar s x i := rfl

private lemma alg2AcceptedStep_no_reset_fields (F : V → V) (g : V → EReal)
    (alpha phiBar lamBar : ℝ) {st : MomentumSwitchState V} (hflg : st.flg = true)
    (hres : alg2ResetCondition F g alpha phiBar lamBar st = false) :
    let st' := alg2AcceptedStep F g alpha phiBar lamBar st
    st'.flg = true ∧ st'.phiCurr = phiBar ∧ st'.sum1 ≤ 0 ∧
      st'.sum1 = st.sum1 + alg2Term12 st.lamPrev st'.lamPrev st.thetaPrev st'.thetaPrev
        st.phiCurr phiBar st.xPrev st.xCurr st'.xCurr st'.xBarPrev := by
  intro st'
  have hnot : ¬ (st.flg = true ∧ 0 < st.sum1 +
      alg2Term12 st.lamPrev
        (adaptiveStepSize F alpha st.thetaPrev st.lamPrev lamBar st.xPrev st.xCurr)
        st.thetaPrev
        (alpha *
          adaptiveStepSize F alpha st.thetaPrev st.lamPrev lamBar st.xPrev st.xCurr / st.lamPrev)
        st.phiCurr phiBar st.xPrev st.xCurr
        (proximalOp g
          (Real.toNNReal
            (adaptiveStepSize F alpha st.thetaPrev st.lamPrev lamBar st.xPrev st.xCurr))
          (st.phiCurr⁻¹ • ((st.phiCurr - 1) • st.xCurr + st.xBarPrev) -
            adaptiveStepSize F alpha st.thetaPrev st.lamPrev lamBar st.xPrev st.xCurr • F st.xCurr))
        (st.phiCurr⁻¹ • ((st.phiCurr - 1) • st.xCurr + st.xBarPrev))) := by
    rw [← alg2ResetCondition_eq_true_iff]
    simp [hres]
  have hle0 := not_lt.mp fun hgt ↦ hnot ⟨hflg, hgt⟩
  have hstep : alg2AcceptedStep F g alpha phiBar lamBar st =
      alg2OuterStep F g alpha phiBar lamBar st := by
    rw [alg2AcceptedStep_def]; simp [hres]
  dsimp only [st']
  rw [hstep, alg2OuterStep_def]
  simp only [hle0, hflg, and_self, true_or, ↓reduceIte]

/-- **Invariants of Algorithm 2 without restarts**: if `alg2ResetCondition` stays `false` for all
$k < T$, then for all $k \le T$ the algorithm remains in mode `flg = true` with
$\phi_k = \bar{\phi}$ and $\mathrm{sum}_k^1 \le 0$, accumulating `alg2Term12` at every step. -/
theorem alg2AcceptedOrbit_no_reset_invariants {F : V → V} {g : V → EReal}
    {alpha phiBar lamBar lam0 : ℝ} (x0 x1 xBar0 : V) {T : ℕ}
    (hno : ∀ k < T, alg2ResetCondition F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = false) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (∀ k ≤ T, (s k).flg = true ∧ (s k).phiCurr = phiBar ∧ (s k).sum1 ≤ 0) ∧
      (∀ k < T, alg2AcceptedPhi F g alpha phiBar lamBar (s k) = phiBar) ∧
      (∀ k < T, (s (k + 1)).sum1 = (s k).sum1 +
        alg2Term12 (s k).lamPrev (s (k + 1)).lamPrev (s k).thetaPrev (s (k + 1)).thetaPrev
          phiBar phiBar (s k).xPrev (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev) := by
  intro s
  have hinv : ∀ k ≤ T, (s k).flg = true ∧ (s k).phiCurr = phiBar ∧ (s k).sum1 ≤ 0 := by
    intro k hk
    induction k with
    | zero => simp [s, alg2Init_def]
    | succ m ih =>
      have hm : m < T := Nat.lt_of_succ_le hk
      obtain ⟨hflg_m, _, _⟩ := ih hm.le
      obtain ⟨h1, h2, h3, _⟩ := alg2AcceptedStep_no_reset_fields F g alpha phiBar lamBar hflg_m
        (hno m hm)
      dsimp only [s]; rw [alg2AcceptedOrbit_succ]; exact ⟨h1, h2, h3⟩
  refine ⟨hinv, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [alg2AcceptedPhi_def, hno k hk]; simp [(hinv k hk.le).2.1]
  · obtain ⟨hflg_k, hphi_k, _⟩ := hinv k hk.le
    have h4 := (alg2AcceptedStep_no_reset_fields F g alpha phiBar lamBar hflg_k (hno k hk)).2.2.2
    dsimp only [s] at h4 ⊢
    rw [alg2AcceptedOrbit_succ, h4, hphi_k]

section CompleteHilbert

variable [CompleteSpace V]

private lemma alg2Orbit_step_split {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {i : ℕ} (hi : 1 ≤ i)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    let phi_i := alg2AcceptedPhi F g alpha phiBar lamBar (s i)
    let phi_next := alg2AcceptedPhi F g alpha phiBar lamBar (s (i + 1))
    (phi_next / (phi_next - 1)) * ‖(s (i + 2)).xBarPrev - x‖ ^ 2 +
        ((s (i + 1)).thetaPrev / 2) * ‖(s (i + 1)).xCurr - (s (i + 1)).xPrev‖ ^ 2 +
        2 * (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
      (phi_i / (phi_i - 1)) * ‖(s (i + 1)).xBarPrev - x‖ ^ 2 +
        ((s i).thetaPrev / 2) * ‖(s i).xCurr - (s i).xPrev‖ ^ 2 +
        alg2SwitchStepDefect F g alpha phiBar lamBar s x i := by
  intro s phi_i phi_next
  have h1 := alg2AcceptedOrbit_step_ineq (F := F) hg hF halpha hphiBar hlam0 hlamBar
    (x0 := x0) (x1 := x1) (xBar0 := xBar0) (Or.inl hi) hx
  dsimp only [s, phi_i, phi_next] at h1 ⊢
  have hxP : (s (i + 1)).xPrev = (s i).xCurr := by
    dsimp only [s]
    rw [alg2AcceptedOrbit_succ]
    exact (alg2AcceptedStep_fields F g alpha phiBar lamBar (s i)).2.2.1
  rw [hxP, alg2SwitchStepDefect_apply]
  linarith

/-- **General telescoping inequality for Algorithm 2**: for any $1 \le k_0 \le T$ and any
$x \in \mathrm{dom}\, g$, telescoping the variable-momentum one-step descent inequality from
$k_0$ to $T$ yields the Lyapunov bound with cumulative switching defect `alg2SwitchDefect`. -/
theorem alg2Orbit_telescoping_general {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V)
    {k₀ T : ℕ} (hk₀ : 1 ≤ k₀) (hk₀T : k₀ ≤ T) {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    let phi_k₀ := alg2AcceptedPhi F g alpha phiBar lamBar (s k₀)
    let phi_T := alg2AcceptedPhi F g alpha phiBar lamBar (s T)
    (phi_T / (phi_T - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 +
        ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 +
        2 * ∑ i ∈ Finset.Icc k₀ (T - 1), (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
      (phi_k₀ / (phi_k₀ - 1)) * ‖(s (k₀ + 1)).xBarPrev - x‖ ^ 2 +
        ((s k₀).thetaPrev / 2) * ‖(s k₀).xCurr - (s k₀).xPrev‖ ^ 2 +
        alg2SwitchDefect F g alpha phiBar lamBar s x k₀ T := by
  intro s phi_k₀ phi_T
  rcases eq_or_lt_of_le hk₀T with rfl | hlt
  · simp [phi_T, phi_k₀, alg2SwitchDefect_apply, Finset.Icc_eq_empty (by omega : ¬ k₀ ≤ k₀ - 1)]
  · have hT1 : 1 ≤ T := le_trans hk₀ hk₀T
    let A : ℕ → ℝ := fun i ↦
      (alg2AcceptedPhi F g alpha phiBar lamBar (s i) /
        (alg2AcceptedPhi F g alpha phiBar lamBar (s i) - 1)) * ‖(s (i + 1)).xBarPrev - x‖ ^ 2
    let B : ℕ → ℝ := fun i ↦ ((s i).thetaPrev / 2) * ‖(s i).xCurr - (s i).xPrev‖ ^ 2
    have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.Icc k₀ (T - 1)) ↦
      alg2Orbit_step_split (F := F) hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0
        (le_trans hk₀ (Finset.mem_Icc.mp hi).1) hx
    simp only [Finset.sum_add_distrib] at hsum
    have hsumA :
        (∑ i ∈ Finset.Icc k₀ (T - 1), A (i + 1)) - (∑ i ∈ Finset.Icc k₀ (T - 1), A i) =
          A T - A k₀ := by
      rw [← Finset.sum_sub_distrib]
      simpa [Nat.sub_add_cancel hT1] using sum_Icc_sub_succ A (by omega : k₀ ≤ T - 1)
    have hsumB :
        (∑ i ∈ Finset.Icc k₀ (T - 1), B (i + 1)) - (∑ i ∈ Finset.Icc k₀ (T - 1), B i) =
          B T - B k₀ := by
      rw [← Finset.sum_sub_distrib]
      simpa [Nat.sub_add_cancel hT1] using sum_Icc_sub_succ B (by omega : k₀ ≤ T - 1)
    rw [alg2SwitchDefect_apply]
    have hAT : A T = (phi_T / (phi_T - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 := rfl
    have hAk₀ : A k₀ = (phi_k₀ / (phi_k₀ - 1)) * ‖(s (k₀ + 1)).xBarPrev - x‖ ^ 2 := rfl
    have hBT : B T = ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 := rfl
    have hBk₀ : B k₀ = ((s k₀).thetaPrev / 2) * ‖(s k₀).xCurr - (s k₀).xPrev‖ ^ 2 := rfl
    rw [hAT, hAk₀] at hsumA
    rw [hBT, hBk₀] at hsumB
    dsimp only [A, B, s] at hsumA hsumB
    simp_rw [mul_assoc] at hsum
    rw [← Finset.mul_sum] at hsum
    linarith

/-! ### 2. Scenario (i): always-negative large-momentum summation -/

/-- **Telescoping inequality in the no-reset regime**: if `alg2ResetCondition` stays `false` for
all $k \le T$ ($T \ge 2$), then $\mathrm{sum}_T^1 \le 0$ and the large-momentum Lyapunov inequality
holds with uniform initial bound independent of $T$. -/
theorem alg2Orbit_telescoping_of_no_reset {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V)
    {T : ℕ} (hT : 2 ≤ T)
    (hno : ∀ k ≤ T, alg2ResetCondition F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = false)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (s T).sum1 ≤ 0 ∧
      (phiBar / (phiBar - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 +
          ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 +
          2 * ∑ i ∈ Finset.Icc 1 (T - 1), (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
        (phiBar / (phiBar - 1)) * ‖(s 2).xBarPrev - x‖ ^ 2 +
          ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 + (s T).sum1 - (s 1).sum1 ∧
      (phiBar / (phiBar - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 +
          2 * ∑ i ∈ Finset.Icc 1 (T - 1), (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
        (phiBar / (phiBar - 1)) * ‖(s 2).xBarPrev - x‖ ^ 2 - (s 1).sum1 := by
  intro s
  have hno' : ∀ k < T + 1, alg2ResetCondition F g alpha phiBar lamBar (s k) = false :=
    fun k hk ↦ hno k (Nat.lt_succ_iff.mp hk)
  obtain ⟨hinv, hphi_eq, hsum1_rec⟩ := alg2AcceptedOrbit_no_reset_invariants x0 x1 xBar0 hno'
  have hsumT_le : (s T).sum1 ≤ 0 := (hinv T (Nat.le_succ T)).2.2
  have hgen := alg2Orbit_telescoping_general hg hF halpha hphiBar hlam0 hlamBar
    x0 x1 xBar0 le_rfl (by omega : 1 ≤ T) hx
  dsimp only [s] at hgen ⊢
  rw [hphi_eq 1 (by omega), hphi_eq T (Nat.lt_succ_self T)] at hgen
  have hdef_sum : alg2SwitchDefect F g alpha phiBar lamBar s x 1 T =
      ∑ i ∈ Finset.Icc 1 (T - 1),
        alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev (s (i + 1)).thetaPrev phiBar phiBar
          (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev := by
    rw [alg2SwitchDefect_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i < T := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [alg2SwitchStepDefect_apply]
    rw [hphi_eq i (by omega), hphi_eq (i + 1) (by omega), sub_self, zero_mul, zero_add]
  have hterm_eq : ∀ i ∈ Finset.Icc 1 (T - 1),
      alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev (s (i + 1)).thetaPrev phiBar phiBar
        (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev =
      ((s (i + 1)).sum1 - (s i).sum1) +
        (((s (i + 1)).thetaPrev / 2) * ‖(s (i + 1)).xCurr - (s (i + 1)).xPrev‖ ^ 2 -
          ((s i).thetaPrev / 2) * ‖(s i).xCurr - (s i).xPrev‖ ^ 2) := by
    intro i hi
    have hiT : i < T := by have := (Finset.mem_Icc.mp hi).2; omega
    have hxP : (s (i + 1)).xPrev = (s i).xCurr := by
      dsimp only [s]
      rw [alg2AcceptedOrbit_succ]
      exact (alg2AcceptedStep_fields F g alpha phiBar lamBar (s i)).2.2.1
    have h12 := alg2Term12_eq_add_alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev
      (s i).thetaPrev (s (i + 1)).thetaPrev phiBar phiBar
      (s i).xPrev (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev
    have hrec := hsum1_rec i (by omega)
    rw [hxP]; linarith
  have hsum13 :
      ∑ i ∈ Finset.Icc 1 (T - 1),
        alg2Term13 (s i).lamPrev (s (i + 1)).lamPrev (s (i + 1)).thetaPrev phiBar phiBar
          (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev =
      ((s T).sum1 - (s 1).sum1) +
        (((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 -
          ((s 1).thetaPrev / 2) * ‖(s 1).xCurr - (s 1).xPrev‖ ^ 2) := by
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    have hs1 := sum_Icc_sub_succ (fun i ↦ (s i).sum1) (by omega : 1 ≤ T - 1)
    have hs2 := sum_Icc_sub_succ
      (fun i ↦ ((s i).thetaPrev / 2) * ‖(s i).xCurr - (s i).xPrev‖ ^ 2) (by omega : 1 ≤ T - 1)
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ T)] at hs1 hs2
    rw [hs1, hs2]
  have hineq1 :
      (phiBar / (phiBar - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 +
          ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 +
          2 * ∑ i ∈ Finset.Icc 1 (T - 1), (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
        (phiBar / (phiBar - 1)) * ‖(s 2).xBarPrev - x‖ ^ 2 +
          ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 + (s T).sum1 - (s 1).sum1 := by
    rw [hdef_sum, hsum13] at hgen; linarith
  have hthetaT : 0 < (s T).thetaPrev :=
    (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0 T).2.2.2.1
  have hkin_nonneg : 0 ≤ ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 := by positivity
  refine ⟨hsumT_le, hineq1, by linarith⟩

/-! ### 3. Scenario (ii): small-momentum golden-ratio regime -/

/-- **Telescoping inequality in the small-momentum regime**: when $\phi_k = \alpha \in (1, \varphi]$
for all $k_0 \le k \le T$ ($1 \le k_0 \le T$), the switching defect is bounded above by the
negative golden-ratio dissipation $-\sum_{i=k_0}^{T-1} \theta_{i+1} \|x^i - \bar{x}^i\|^2 \le 0$. -/
theorem alg2Orbit_telescoping_of_small_phi {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha1 : 1 < alpha)
    (hphiBar : 1 < phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V)
    {k₀ T : ℕ} (hk₀ : 1 ≤ k₀) (hk₀T : k₀ ≤ T)
    (hphi_small : ∀ k, k₀ ≤ k → k ≤ T →
      alg2AcceptedPhi F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = alpha)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (alpha / (alpha - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 +
        ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 +
        2 * ∑ i ∈ Finset.Icc k₀ (T - 1), (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
      (alpha / (alpha - 1)) * ‖(s (k₀ + 1)).xBarPrev - x‖ ^ 2 +
        ((s k₀).thetaPrev / 2) * ‖(s k₀).xCurr - (s k₀).xPrev‖ ^ 2 -
        ∑ i ∈ Finset.Icc k₀ (T - 1),
          (s (i + 1)).thetaPrev * ‖(s i).xCurr - (s (i + 1)).xBarPrev‖ ^ 2 ∧
      (alpha / (alpha - 1)) * ‖(s (T + 1)).xBarPrev - x‖ ^ 2 +
          ((s T).thetaPrev / 2) * ‖(s T).xCurr - (s T).xPrev‖ ^ 2 +
          2 * ∑ i ∈ Finset.Icc k₀ (T - 1), (s (i + 1)).lamPrev * meritPsi F g x (s i).xCurr ≤
        (alpha / (alpha - 1)) * ‖(s (k₀ + 1)).xBarPrev - x‖ ^ 2 +
          ((s k₀).thetaPrev / 2) * ‖(s k₀).xCurr - (s k₀).xPrev‖ ^ 2 := by
  intro s
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha1
  have hgen := alg2Orbit_telescoping_general hg hF halpha1 hphiBar hlam0 hlamBar
    x0 x1 xBar0 hk₀ hk₀T hx
  dsimp only [s] at hgen ⊢
  rw [hphi_small k₀ le_rfl hk₀T, hphi_small T hk₀T le_rfl] at hgen
  have hdef_le : alg2SwitchDefect F g alpha phiBar lamBar s x k₀ T ≤
      -∑ i ∈ Finset.Icc k₀ (T - 1),
        (s (i + 1)).thetaPrev * ‖(s i).xCurr - (s (i + 1)).xBarPrev‖ ^ 2 := by
    rw [alg2SwitchDefect_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_bounds := Finset.mem_Icc.mp hi
    rw [alg2SwitchStepDefect_apply]
    rw [hphi_small i hi_bounds.1 (by omega), hphi_small (i + 1) (by omega) (by omega),
      sub_self, zero_mul, zero_add]
    have hinv_i :=
      alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0 i
    have hfields := alg2AcceptedStep_fields F g alpha phiBar lamBar (s i)
    have hlam_eq : (s (i + 1)).lamPrev =
        adaptiveStepSize F alpha (s i).thetaPrev (s i).lamPrev lamBar (s i).xPrev (s i).xCurr := by
      dsimp only [s]
      rw [alg2AcceptedOrbit_succ]; exact hfields.2.2.2.1
    have htheta_eq : (s (i + 1)).thetaPrev = alpha * (s (i + 1)).lamPrev / (s i).lamPrev := by
      dsimp only [s]
      rw [alg2AcceptedOrbit_succ, hfields.2.2.2.2.1, hfields.2.2.2.1]
    have hlam_le : (s (i + 1)).lamPrev ≤ (1 / alpha + 1 / alpha ^ 2) * (s i).lamPrev := by
      rw [hlam_eq]; exact adaptiveStepSize_le_rho_mul _ _ _ _ _ _ _
    have h13 := alg2Term13_le_neg_theta_norm_sq halpha_pos hinv_i.2.2.1 hlam_le htheta_eq
      (s i).xCurr (s (i + 1)).xCurr (s (i + 1)).xBarPrev
    linarith
  have hdiss_nonneg : 0 ≤ ∑ i ∈ Finset.Icc k₀ (T - 1),
      (s (i + 1)).thetaPrev * ‖(s i).xCurr - (s (i + 1)).xBarPrev‖ ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have htheta_i1 := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
      x0 x1 xBar0 (i + 1)).2.2.2.1
    positivity
  refine ⟨by linarith, by linarith⟩

/-! ### 4. Scenario (iii): two-step switching inequalities -/

/-- **Small-to-large momentum switch (first step)**: when $\phi_k = \alpha$ and
$\phi_{k+1} = \bar{\phi}$ ($1 < \alpha \le \bar{\phi}$), splitting
$\frac{\alpha}{\alpha - 1} - \frac{\bar{\phi}}{\bar{\phi} - 1} \ge 0$ yields the first switching
step inequality. -/
theorem alg2Orbit_small_to_large_step1 {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k)
    (hphi_k : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = alpha)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      phiBar)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (alpha / (alpha - 1) - phiBar / (phiBar - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        (phiBar / (phiBar - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 +
        ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s (k + 1)).xPrev‖ ^ 2 +
        2 * (s (k + 1)).lamPrev * meritPsi F g x (s k).xCurr ≤
      (alpha / (alpha - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 +
        alg2Term13 (s k).lamPrev (s (k + 1)).lamPrev (s (k + 1)).thetaPrev alpha phiBar
          (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev := by
  have h1 := alg2Orbit_step_split (F := F) hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0 hk hx
  dsimp only at h1 ⊢; rw [alg2SwitchStepDefect_apply] at h1
  rw [hphi_k, hphi_k1] at h1; linarith

/-- **Large-momentum continuation step**: when $\phi_{k+1} = \phi_{k+2} = \bar{\phi}$, the step
from $k + 1$ to $k + 2$ preserves the $\frac{\bar{\phi}}{\bar{\phi} - 1}$ Lyapunov coefficient. -/
theorem alg2Orbit_large_step {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      phiBar)
    (hphi_k2 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 2)) =
      phiBar)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (phiBar / (phiBar - 1)) * ‖(s (k + 3)).xBarPrev - x‖ ^ 2 +
        ((s (k + 2)).thetaPrev / 2) * ‖(s (k + 2)).xCurr - (s (k + 2)).xPrev‖ ^ 2 +
        2 * (s (k + 2)).lamPrev * meritPsi F g x (s (k + 1)).xCurr ≤
      (phiBar / (phiBar - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 +
        ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s (k + 1)).xPrev‖ ^ 2 +
        alg2Term13 (s (k + 1)).lamPrev (s (k + 2)).lamPrev (s (k + 2)).thetaPrev phiBar phiBar
          (s (k + 1)).xCurr (s (k + 2)).xCurr (s (k + 2)).xBarPrev := by
  have h1 := alg2Orbit_step_split (F := F) hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0
    (i := k + 1) (by omega) hx
  dsimp only at h1 ⊢; rw [alg2SwitchStepDefect_apply] at h1
  rw [hphi_k1, hphi_k2] at h1; linarith

/-- **Two-step small-to-large switching inequality**: combining `alg2Orbit_small_to_large_step1`
and `alg2Orbit_large_step` telescopes across the transition $(\alpha, \bar{\phi}, \bar{\phi})$. -/
theorem alg2Orbit_small_to_large_two_step {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k)
    (hphi_k : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = alpha)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      phiBar)
    (hphi_k2 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 2)) =
      phiBar)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (alpha / (alpha - 1) - phiBar / (phiBar - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        (phiBar / (phiBar - 1)) * ‖(s (k + 3)).xBarPrev - x‖ ^ 2 +
        ((s (k + 2)).thetaPrev / 2) * ‖(s (k + 2)).xCurr - (s (k + 2)).xPrev‖ ^ 2 +
        2 * (s (k + 1)).lamPrev * meritPsi F g x (s k).xCurr +
        2 * (s (k + 2)).lamPrev * meritPsi F g x (s (k + 1)).xCurr ≤
      (alpha / (alpha - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 +
        alg2Term13 (s k).lamPrev (s (k + 1)).lamPrev (s (k + 1)).thetaPrev alpha phiBar
          (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev +
        alg2Term13 (s (k + 1)).lamPrev (s (k + 2)).lamPrev (s (k + 2)).thetaPrev phiBar phiBar
          (s (k + 1)).xCurr (s (k + 2)).xCurr (s (k + 2)).xBarPrev := by
  have h1 := alg2Orbit_small_to_large_step1 hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0 hk
    hphi_k hphi_k1 hx
  have h2 := alg2Orbit_large_step hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0 hk
    hphi_k1 hphi_k2 hx
  dsimp only at h1 h2 ⊢; linarith

/-- **Large-to-small momentum switch (first step)**: when $\phi_k = \bar{\phi}$ and
$\phi_{k+1} = \alpha$, splitting $\frac{\bar{\phi}}{\bar{\phi} - 1} - \frac{\alpha}{\alpha - 1}$
yields the downward switching step inequality. -/
theorem alg2Orbit_large_to_small_step1 {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k)
    (hphi_k : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = phiBar)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      alpha)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (phiBar / (phiBar - 1) - alpha / (alpha - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        (alpha / (alpha - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 +
        ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s (k + 1)).xPrev‖ ^ 2 +
        2 * (s (k + 1)).lamPrev * meritPsi F g x (s k).xCurr ≤
      (phiBar / (phiBar - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 +
        alg2Term13 (s k).lamPrev (s (k + 1)).lamPrev (s (k + 1)).thetaPrev phiBar alpha
          (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev := by
  have h1 := alg2Orbit_step_split (F := F) hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0 hk hx
  dsimp only at h1 ⊢; rw [alg2SwitchStepDefect_apply] at h1
  rw [hphi_k, hphi_k1] at h1; linarith

/-- **Small-momentum continuation step**: when $\phi_{k+1} = \phi_{k+2} = \alpha$, the step
from $k + 1$ to $k + 2$ preserves the $\frac{\alpha}{\alpha - 1}$ Lyapunov coefficient. -/
theorem alg2Orbit_small_step {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      alpha)
    (hphi_k2 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 2)) =
      alpha)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (alpha / (alpha - 1)) * ‖(s (k + 3)).xBarPrev - x‖ ^ 2 +
        ((s (k + 2)).thetaPrev / 2) * ‖(s (k + 2)).xCurr - (s (k + 2)).xPrev‖ ^ 2 +
        2 * (s (k + 2)).lamPrev * meritPsi F g x (s (k + 1)).xCurr ≤
      (alpha / (alpha - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 +
        ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s (k + 1)).xPrev‖ ^ 2 +
        alg2Term13 (s (k + 1)).lamPrev (s (k + 2)).lamPrev (s (k + 2)).thetaPrev alpha alpha
          (s (k + 1)).xCurr (s (k + 2)).xCurr (s (k + 2)).xBarPrev := by
  have h1 := alg2Orbit_step_split (F := F) hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0
    (i := k + 1) (by omega) hx
  dsimp only at h1 ⊢; rw [alg2SwitchStepDefect_apply] at h1
  rw [hphi_k1, hphi_k2] at h1; linarith

/-- **Two-step large-to-small switching inequality**: combining `alg2Orbit_large_to_small_step1`
and `alg2Orbit_small_step` telescopes across the transition $(\bar{\phi}, \alpha, \alpha)$. -/
theorem alg2Orbit_large_to_small_two_step {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k)
    (hphi_k : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = phiBar)
    (hphi_k1 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 1)) =
      alpha)
    (hphi_k2 : alg2AcceptedPhi F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) (k + 2)) =
      alpha)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (phiBar / (phiBar - 1) - alpha / (alpha - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        (alpha / (alpha - 1)) * ‖(s (k + 3)).xBarPrev - x‖ ^ 2 +
        ((s (k + 2)).thetaPrev / 2) * ‖(s (k + 2)).xCurr - (s (k + 2)).xPrev‖ ^ 2 +
        2 * (s (k + 1)).lamPrev * meritPsi F g x (s k).xCurr +
        2 * (s (k + 2)).lamPrev * meritPsi F g x (s (k + 1)).xCurr ≤
      (phiBar / (phiBar - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 +
        alg2Term13 (s k).lamPrev (s (k + 1)).lamPrev (s (k + 1)).thetaPrev phiBar alpha
          (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev +
        alg2Term13 (s (k + 1)).lamPrev (s (k + 2)).lamPrev (s (k + 2)).thetaPrev alpha alpha
          (s (k + 1)).xCurr (s (k + 2)).xCurr (s (k + 2)).xBarPrev := by
  have h1 := alg2Orbit_large_to_small_step1 hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0 hk
    hphi_k hphi_k1 hx
  have h2 := alg2Orbit_small_step hg hF halpha hphiBar hlam0 hlamBar x0 x1 xBar0 hk
    hphi_k1 hphi_k2 hx
  dsimp only at h1 h2 ⊢; linarith

end CompleteHilbert

end TelescopingAndSwitching

/-! ### 5. Uniform Lyapunov bound and Theorem 3.1 ergodic convergence rate -/

section ErgodicRate

/-- **Uniform upper bound on the initial Lyapunov energy** over the bounded restricted domain
$\mathcal{U} = \mathrm{dom}\, g \cap \overline{B}(\hat{x}, r)$. -/
theorem exists_uniform_bound_on_restrictedBallDom {V : Type*} [NormedAddCommGroup V]
    (g : V → EReal) (xHat : V) {r c : ℝ} (hc : 0 < c)
    (xBar1 x1 x0 : V) (theta1 : ℝ) :
    ∃ M > 0, ∀ x ∈ restrictedBallDom g xHat r,
      c * ‖xBar1 - x‖ ^ 2 + (theta1 / 2) * ‖x1 - x0‖ ^ 2 ≤ M := by
  let R : ℝ := ‖xBar1 - xHat‖ + r
  refine ⟨c * R ^ 2 + max 0 ((theta1 / 2) * ‖x1 - x0‖ ^ 2) + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_ball : ‖x - xHat‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
  have hnorm_le : ‖xBar1 - x‖ ≤ R := by
    calc ‖xBar1 - x‖ = ‖(xBar1 - xHat) - (x - xHat)‖ := by congr 1; abel
      _ ≤ ‖xBar1 - xHat‖ + ‖x - xHat‖ := norm_sub_le _ _
      _ ≤ ‖xBar1 - xHat‖ + r := add_le_add_right hx_ball _
  have hc_le : c * ‖xBar1 - x‖ ^ 2 ≤ c * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hc.le
  linarith [le_max_right (0 : ℝ) ((theta1 / 2) * ‖x1 - x0‖ ^ 2)]

private lemma alg2Orbit_div_nat_of_div_sum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : V → V} {g : V → EReal}
    {alpha phiBar lamBar lam0 L M : ℝ} (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (hL : 0 < L) (hM : 0 ≤ M)
    (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hlip : let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
      let xSeq : ℕ → V := fun j ↦ if j = 0 then x0 else (s (j - 1)).xCurr
      ∀ j : ℕ, 1 ≤ j → ‖F (xSeq j) - F (xSeq (j - 1))‖ ≤ L * ‖xSeq j - xSeq (j - 1)‖)
    (hdiv_sum :
      let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        M / ∑ i ∈ Finset.Icc 1 k, (s (i + 1)).lamPrev) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    restrictedGap F g xHat r
        (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
      (M / lamLowerBound alpha 1 lam0 lamBar L) / (k : ℝ) := by
  intro s
  let lamMin : ℝ := lamLowerBound alpha 1 lam0 lamBar L
  have hlamMin_pos : 0 < lamMin :=
    lamLowerBound_pos (zero_lt_one.trans halpha1) zero_lt_one hlam0 hlamBar hL
  have hlam_ge := (alg2AcceptedOrbit_lam_bounds (F := F) (g := g) (phiBar := phiBar)
    halpha1 halpha2 hlam0 hlamBar x0 x1 xBar0 hL hlip).1
  have hsum_ge : (k : ℝ) * lamMin ≤ ∑ i ∈ Finset.Icc 1 k, (s (i + 1)).lamPrev := by
    have h := Finset.sum_le_sum (s := Finset.Icc 1 k) (fun i _ ↦ hlam_ge (i + 1))
    rwa [Finset.sum_const, card_Icc_one k hk, nsmul_eq_mul] at h
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : M / ∑ i ∈ Finset.Icc 1 k, (s (i + 1)).lamPrev ≤ M / ((k : ℝ) * lamMin) :=
    div_le_div_of_nonneg_left hM (mul_pos hk_pos hlamMin_pos) hsum_ge
  have hrew : M / ((k : ℝ) * lamMin) = (M / lamMin) / (k : ℝ) := by
    field_simp [hlamMin_pos.ne', hk_pos.ne']
  dsimp only [s] at hdiv_sum
  linarith

section FiniteDimErgodic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Weighted-sum ergodic gap bound**: if $g \in \Gamma_0(V)$, $F$ is continuous, $k \ge 1$,
$\lambda_i > 0$, $x^i \in \mathrm{dom}\, g$, and $\sum_{i=1}^k \lambda_i \Psi(x, x^i) \le M$ for all
$x \in \mathrm{dom}\, g \cap \overline{B}(\hat{x}, r)$, then
$e_r(X_k) \le M / \sum_{i=1}^k \lambda_i$. -/
theorem restrictedGap_ergodicAvg_le_div_sum {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_cont : Continuous F) {xHat : V} {r M : ℝ}
    (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) {lam : ℕ → ℝ} {xSeq : ℕ → V} {k : ℕ} (hk : 1 ≤ k)
    (hlam : ∀ i ∈ Finset.Icc 1 k, 0 < lam i)
    (hx : ∀ i ∈ Finset.Icc 1 k, g (xSeq i) ≠ ⊤)
    (hbound : ∀ x ∈ restrictedBallDom g xHat r,
      ∑ i ∈ Finset.Icc 1 k, lam i * meritPsi F g x (xSeq i) ≤ M) :
    restrictedGap F g xHat r (ergodicAvg lam xSeq k) ≤ M / ∑ i ∈ Finset.Icc 1 k, lam i := by
  rw [restrictedGap_le_iff hxHat hr
    (bddAbove_image_meritPsi_restrictedBallDom hg hF_cont xHat hr _)]
  intro x hx_mem
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 k, lam i :=
    Finset.sum_pos hlam ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  exact (meritPsi_ergodicAvg_le hg hk hlam hx x).trans
    (div_le_div_of_nonneg_right (hbound x hx_mem) hsum_pos.le)

/-- **$\mathcal{O}(k^{-1})$ ergodic convergence rate**: under a uniform positive lower bound
$0 < \lambda_{\min} \le \lambda_i$ and $M \ge 0$, `restrictedGap_ergodicAvg_le_div_sum` yields
$e_r(X_k) \le (M / \lambda_{\min}) / k$. -/
theorem restrictedGap_ergodicAvg_le_div_nat {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_cont : Continuous F) {xHat : V} {r M lamMin : ℝ}
    (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) (hM : 0 ≤ M) (hlamMin : 0 < lamMin)
    {lam : ℕ → ℝ} {xSeq : ℕ → V} {k : ℕ} (hk : 1 ≤ k)
    (hlam_ge : ∀ i ∈ Finset.Icc 1 k, lamMin ≤ lam i)
    (hx : ∀ i ∈ Finset.Icc 1 k, g (xSeq i) ≠ ⊤)
    (hbound : ∀ x ∈ restrictedBallDom g xHat r,
      ∑ i ∈ Finset.Icc 1 k, lam i * meritPsi F g x (xSeq i) ≤ M) :
    restrictedGap F g xHat r (ergodicAvg lam xSeq k) ≤ (M / lamMin) / (k : ℝ) := by
  have h1 := restrictedGap_ergodicAvg_le_div_sum hg hF_cont hxHat hr hk
    (fun i hi ↦ lt_of_lt_of_le hlamMin (hlam_ge i hi)) hx hbound
  have hsum_ge : (k : ℝ) * lamMin ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
    have h := Finset.sum_le_sum hlam_ge
    rwa [Finset.sum_const, card_Icc_one k hk, nsmul_eq_mul] at h
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : M / ∑ i ∈ Finset.Icc 1 k, lam i ≤ M / ((k : ℝ) * lamMin) :=
    div_le_div_of_nonneg_left hM (mul_pos hk_pos hlamMin) hsum_ge
  have hrew : M / ((k : ℝ) * lamMin) = (M / lamMin) / (k : ℝ) := by
    field_simp [hlamMin.ne', hk_pos.ne']
  linarith

/-- **Ergodic convergence of Algorithm 2 in Scenario (i) (no-reset regime)**: for any horizon
$k \ge 1$ without resets up to $k + 1$, the ergodic iterate average satisfies the restricted-gap
bound with a constant $M > 0$ independent of $k$. -/
theorem alg2Orbit_ergodic_convergence_of_no_reset {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : Continuous F) {alpha phiBar lamBar lam0 : ℝ}
    (halpha : 1 < alpha) (hphiBar : 1 < phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ M > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ j ≤ k + 1, alg2ResetCondition F g alpha phiBar lamBar (s j) = false) →
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        M / ∑ i ∈ Finset.Icc 1 k, (s (i + 1)).lamPrev := by
  intro s
  have hc_pos : 0 < phiBar / (phiBar - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_uniform_bound_on_restrictedBallDom g xHat hc_pos
    (s 2).xBarPrev x0 x0 0
  let M : ℝ := (M₀ + max 0 (-(s 1).sum1)) / 2
  refine ⟨M, by positivity, fun k hk hno ↦ ?_⟩
  have hlam_pos : ∀ i ∈ Finset.Icc 1 k, 0 < (s (i + 1)).lamPrev := fun i _ ↦
    (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0
      (i + 1)).2.2.1
  have hx_dom : ∀ i ∈ Finset.Icc 1 k, g (s i).xCurr ≠ ⊤ := fun i hi ↦
    (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0 i).2.2.2.2
      (Finset.mem_Icc.mp hi).1
  refine restrictedGap_ergodicAvg_le_div_sum hg hF_cont hxHat hr hk hlam_pos hx_dom
    fun x hx_mem ↦ ?_
  obtain ⟨_, _, htel⟩ := alg2Orbit_telescoping_of_no_reset hg hF_mono halpha hphiBar
    hlam0 hlamBar x0 x1 xBar0 (T := k + 1) (by omega) hno hx_mem.1
  dsimp only [s] at htel ⊢
  simp only [Nat.add_sub_cancel] at htel
  have hlyap_nonneg : 0 ≤ (phiBar / (phiBar - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 := by
    positivity
  have hM₀_x := hM₀ x hx_mem
  simp only [zero_div, zero_mul, add_zero] at hM₀_x
  have hle_max : -(s 1).sum1 ≤ max 0 (-(s 1).sum1) := le_max_right _ _
  dsimp only [M]; linarith

/-- **Ergodic convergence of Algorithm 2 in Scenario (ii) (small-momentum regime)**: when
$\phi_j = \alpha \in (1, \varphi]$ for all $1 \le j \le k + 1$, the ergodic average satisfies the
restricted-gap bound with constant $M > 0$ independent of $k$. -/
theorem alg2Orbit_ergodic_convergence_of_small_phi {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : Continuous F) {alpha phiBar lamBar lam0 : ℝ}
    (halpha1 : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ M > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ j, 1 ≤ j → j ≤ k + 1 → alg2AcceptedPhi F g alpha phiBar lamBar (s j) = alpha) →
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        M / ∑ i ∈ Finset.Icc 1 k, (s (i + 1)).lamPrev := by
  intro s
  have hc_pos : 0 < alpha / (alpha - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_uniform_bound_on_restrictedBallDom g xHat hc_pos
    (s 2).xBarPrev (s 1).xCurr (s 1).xPrev (s 1).thetaPrev
  refine ⟨M₀ / 2, by positivity, fun k hk hphi_small ↦ ?_⟩
  have hlam_pos : ∀ i ∈ Finset.Icc 1 k, 0 < (s (i + 1)).lamPrev := fun i _ ↦
    (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0
      (i + 1)).2.2.1
  have hx_dom : ∀ i ∈ Finset.Icc 1 k, g (s i).xCurr ≠ ⊤ := fun i hi ↦
    (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0 i).2.2.2.2
      (Finset.mem_Icc.mp hi).1
  refine restrictedGap_ergodicAvg_le_div_sum hg hF_cont hxHat hr hk hlam_pos hx_dom
    fun x hx_mem ↦ ?_
  obtain ⟨_, htel⟩ := alg2Orbit_telescoping_of_small_phi hg hF_mono halpha1 hphiBar
    hlam0 hlamBar x0 x1 xBar0 le_rfl (by omega : 1 ≤ k + 1) hphi_small hx_mem.1
  dsimp only [s] at htel ⊢
  simp only [Nat.add_sub_cancel] at htel
  have htheta_k1 := (alg2AcceptedOrbit_invariants (F := F) hg halpha1 hphiBar hlam0 hlamBar
    x0 x1 xBar0 (k + 1)).2.2.2.1
  have hlyap_nonneg : 0 ≤ (alpha / (alpha - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 := by positivity
  have hkin_nonneg :
      0 ≤ ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s (k + 1)).xPrev‖ ^ 2 := by
    positivity
  have hM₀_x := hM₀ x hx_mem
  linarith

/-- **Ergodic convergence of Algorithm 2 in Scenario (iii) (general switching with bounded
defect)**: whenever the cumulative switching defect `alg2SwitchDefect s x 1 (k + 1)` is bounded
above by $B \ge 0$ on $\mathcal{U}$, the ergodic average satisfies the restricted-gap bound. -/
theorem alg2Orbit_ergodic_convergence_of_bdd_switch {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : Continuous F) {alpha phiBar lamBar lam0 B : ℝ}
    (halpha : 1 < alpha) (halpha_le : alpha ≤ phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (hB : 0 ≤ B) (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ M > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ x ∈ restrictedBallDom g xHat r,
        alg2SwitchDefect F g alpha phiBar lamBar s x 1 (k + 1) ≤ B) →
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        M / ∑ i ∈ Finset.Icc 1 k, (s (i + 1)).lamPrev := by
  intro s
  have hphiBar : 1 < phiBar := lt_of_lt_of_le halpha halpha_le
  have hc_pos : 0 < alpha / (alpha - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_uniform_bound_on_restrictedBallDom g xHat hc_pos
    (s 2).xBarPrev (s 1).xCurr (s 1).xPrev (s 1).thetaPrev
  refine ⟨(M₀ + B) / 2, by positivity, fun k hk hdef ↦ ?_⟩
  have hlam_pos : ∀ i ∈ Finset.Icc 1 k, 0 < (s (i + 1)).lamPrev := fun i _ ↦
    (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0
      (i + 1)).2.2.1
  have hx_dom : ∀ i ∈ Finset.Icc 1 k, g (s i).xCurr ≠ ⊤ := fun i hi ↦
    (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0 i).2.2.2.2
      (Finset.mem_Icc.mp hi).1
  refine restrictedGap_ergodicAvg_le_div_sum hg hF_cont hxHat hr hk hlam_pos hx_dom
    fun x hx_mem ↦ ?_
  have hgen := alg2Orbit_telescoping_general hg hF_mono halpha hphiBar hlam0 hlamBar
    x0 x1 xBar0 le_rfl (by omega : 1 ≤ k + 1) hx_mem.1
  dsimp only [s] at hgen ⊢
  simp only [Nat.add_sub_cancel] at hgen
  have hphi_k1_gt : 1 < alg2AcceptedPhi F g alpha phiBar lamBar (s (k + 1)) := by
    rcases (alg2AcceptedStep_fields F g alpha phiBar lamBar (s (k + 1))).2.1 with hp | hp <;>
      rw [hp]
    · exact (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar
        x0 x1 xBar0 (k + 1)).2.1
    · exact halpha
  have hphi_1_ge : alpha ≤ alg2AcceptedPhi F g alpha phiBar lamBar (s 1) := by
    rcases (alg2AcceptedStep_fields F g alpha phiBar lamBar (s 1)).2.1 with hp | hp
    · rw [hp]
      rcases (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar
        x0 x1 xBar0 1).1 with hpb | ha
      · rw [hpb]; exact halpha_le
      · rw [ha]
    · rw [hp]
  have hcoef_1 := div_sub_one_anti halpha hphi_1_ge
  have htheta_k1 := (alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar
    x0 x1 xBar0 (k + 1)).2.2.2.1
  have hlyap_nonneg :
      0 ≤ (alg2AcceptedPhi F g alpha phiBar lamBar (s (k + 1)) /
          (alg2AcceptedPhi F g alpha phiBar lamBar (s (k + 1)) - 1)) *
        ‖(s (k + 2)).xBarPrev - x‖ ^ 2 := by
    have hden : 0 < alg2AcceptedPhi F g alpha phiBar lamBar (s (k + 1)) - 1 := by linarith
    have hnum : 0 < alg2AcceptedPhi F g alpha phiBar lamBar (s (k + 1)) := by linarith
    positivity
  have hkin_nonneg :
      0 ≤ ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s (k + 1)).xPrev‖ ^ 2 := by positivity
  have hrhs_le :
      (alg2AcceptedPhi F g alpha phiBar lamBar (s 1) /
          (alg2AcceptedPhi F g alpha phiBar lamBar (s 1) - 1)) * ‖(s 2).xBarPrev - x‖ ^ 2 ≤
        (alpha / (alpha - 1)) * ‖(s 2).xBarPrev - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef_1 (sq_nonneg _)
  have hM₀_x := hM₀ x hx_mem
  have hdef_x := hdef x hx_mem
  linarith

/-- **$\mathcal{O}(k^{-1})$ ergodic rate for Algorithm 2 in Scenario (i) under Lipschitz
continuity**: combining `alg2Orbit_ergodic_convergence_of_no_reset` with Malitsky's step-size lower
bound `lamLowerBound` yields $e_r(X_k) \le C / k$. -/
theorem alg2Orbit_ergodic_convergence_rate_of_no_reset {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : Continuous F) {alpha phiBar lamBar lam0 L : ℝ}
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (hL : 0 < L)
    (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r)
    (hlip : let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
      let xSeq : ℕ → V := fun j ↦ if j = 0 then x0 else (s (j - 1)).xCurr
      ∀ j : ℕ, 1 ≤ j → ‖F (xSeq j) - F (xSeq (j - 1))‖ ≤ L * ‖xSeq j - xSeq (j - 1)‖) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ j ≤ k + 1, alg2ResetCondition F g alpha phiBar lamBar (s j) = false) →
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        C / (k : ℝ) := by
  intro s
  obtain ⟨M, hM_pos, hM⟩ := alg2Orbit_ergodic_convergence_of_no_reset hg hF_mono hF_cont
    halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0 hxHat hr
  have hlamMin_pos : 0 < lamLowerBound alpha 1 lam0 lamBar L :=
    lamLowerBound_pos (zero_lt_one.trans halpha1) zero_lt_one hlam0 hlamBar hL
  exact ⟨M / lamLowerBound alpha 1 lam0 lamBar L, div_pos hM_pos hlamMin_pos,
    fun k hk hno ↦ alg2Orbit_div_nat_of_div_sum halpha1 halpha2 hlam0 hlamBar hL hM_pos.le
      x0 x1 xBar0 hk hlip (hM k hk hno)⟩

/-- **$\mathcal{O}(k^{-1})$ ergodic rate for Algorithm 2 in Scenario (ii) under Lipschitz
continuity**: combining `alg2Orbit_ergodic_convergence_of_small_phi` with `lamLowerBound` yields
$e_r(X_k) \le C / k$. -/
theorem alg2Orbit_ergodic_convergence_rate_of_small_phi {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : Continuous F) {alpha phiBar lamBar lam0 L : ℝ}
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (hL : 0 < L)
    (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r)
    (hlip : let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
      let xSeq : ℕ → V := fun j ↦ if j = 0 then x0 else (s (j - 1)).xCurr
      ∀ j : ℕ, 1 ≤ j → ‖F (xSeq j) - F (xSeq (j - 1))‖ ≤ L * ‖xSeq j - xSeq (j - 1)‖) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ j, 1 ≤ j → j ≤ k + 1 → alg2AcceptedPhi F g alpha phiBar lamBar (s j) = alpha) →
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        C / (k : ℝ) := by
  intro s
  obtain ⟨M, hM_pos, hM⟩ := alg2Orbit_ergodic_convergence_of_small_phi hg hF_mono hF_cont
    halpha1 hphiBar hlam0 hlamBar x0 x1 xBar0 hxHat hr
  have hlamMin_pos : 0 < lamLowerBound alpha 1 lam0 lamBar L :=
    lamLowerBound_pos (zero_lt_one.trans halpha1) zero_lt_one hlam0 hlamBar hL
  exact ⟨M / lamLowerBound alpha 1 lam0 lamBar L, div_pos hM_pos hlamMin_pos,
    fun k hk hphi_small ↦ alg2Orbit_div_nat_of_div_sum halpha1 halpha2 hlam0 hlamBar hL hM_pos.le
      x0 x1 xBar0 hk hlip (hM k hk hphi_small)⟩

/-- **$\mathcal{O}(k^{-1})$ ergodic rate for Algorithm 2 in Scenario (iii) under Lipschitz
continuity**: combining `alg2Orbit_ergodic_convergence_of_bdd_switch` with `lamLowerBound` yields
$e_r(X_k) \le C / k$. -/
theorem alg2Orbit_ergodic_convergence_rate_of_bdd_switch {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : Continuous F) {alpha phiBar lamBar lam0 L B : ℝ}
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio) (halpha_le : alpha ≤ phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (hL : 0 < L) (hB : 0 ≤ B)
    (x0 x1 xBar0 : V) {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r)
    (hlip : let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
      let xSeq : ℕ → V := fun j ↦ if j = 0 then x0 else (s (j - 1)).xCurr
      ∀ j : ℕ, 1 ≤ j → ‖F (xSeq j) - F (xSeq (j - 1))‖ ≤ L * ‖xSeq j - xSeq (j - 1)‖) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ x ∈ restrictedBallDom g xHat r,
        alg2SwitchDefect F g alpha phiBar lamBar s x 1 (k + 1) ≤ B) →
      restrictedGap F g xHat r
          (ergodicAvg (fun i ↦ (s (i + 1)).lamPrev) (fun i ↦ (s i).xCurr) k) ≤
        C / (k : ℝ) := by
  intro s
  obtain ⟨M, hM_pos, hM⟩ := alg2Orbit_ergodic_convergence_of_bdd_switch hg hF_mono hF_cont
    halpha1 halpha_le hlam0 hlamBar hB x0 x1 xBar0 hxHat hr
  have hlamMin_pos : 0 < lamLowerBound alpha 1 lam0 lamBar L :=
    lamLowerBound_pos (zero_lt_one.trans halpha1) zero_lt_one hlam0 hlamBar hL
  exact ⟨M / lamLowerBound alpha 1 lam0 lamBar L, div_pos hM_pos hlamMin_pos,
    fun k hk hdef ↦ alg2Orbit_div_nat_of_div_sum halpha1 halpha2 hlam0 hlamBar hL hM_pos.le
      x0 x1 xBar0 hk hlip (hM k hk hdef)⟩

end FiniteDimErgodic

end ErgodicRate

end Papers.arxiv_2604_03658
