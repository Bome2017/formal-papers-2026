module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Calculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step Taylor Estimate, One-Round Cancellation, and Potential Telescope Bound

This module proves the finite-step Taylor bound and the single-round and cumulative potential
estimates for **Multiplicatively Optimistic Regret Matching** (`MORM`) under standard Lean axioms:

- **One-step Taylor bound**: `Papers.arxiv_2609_21976.potential_add_smul_le` establishing
  $\Psi(\vec{U} + \eta \vec{u}) - \Psi(\vec{U}) \le \eta \langle \nabla \Psi(\vec{U}), \vec{u}
  \rangle + \frac{2\eta^2}{3} \sum_a \partial_a \Psi(\vec{U}) \vec{u}[a]^2$ for
  $\|\vec{u}\|_\infty \le 1$ and $0 < \eta \le 1/8$.
- **One-round optimistic potential inequality**:
  `Papers.arxiv_2609_21976.one_round_potential_change_sharp` (with coefficient
  $-\frac{4\eta^2}{3}$) and `Papers.arxiv_2609_21976.one_round_potential_change` (with
  coefficient $-\eta^2$), valid locally on any single round even when the learning rate varies
  across rounds.
- **Cumulative potential telescope bound**:
  `Papers.arxiv_2609_21976.potential_telescope_bound` proving
  $\Psi(\eta \vec{U}^{(T+1)}) + \eta^2 \sum_{t=1}^T \sum_a \partial_a \Psi(\eta \vec{U}^{(t)})
  \vec{u}^{(t)}[a]^2 \le 3c + 6\eta^2 \sum_{t=1}^T \|\vec{u}^{(t)} - \vec{u}^{(t-1)}\|_\infty^2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 4.1: Lemma `\label{lem:taylor}`.
- Section 4.2: Lemma `\label{lem:one-round}` and Lemma
  `\label{lem:budget}` (`\eqref{eq:budget}`).
- Appendix B.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real MeasureTheory

/-! ### Finite-Step Taylor Bound -/

section TaylorBound

/-- One-step Taylor bound: for every $\vec{U}, \vec{u} \in \mathbb{R}^A$ with
$\|\vec{u}\|_\infty \le 1$ and $0 < \eta \le 1/8$,
$\Psi(\vec{U} + \eta \vec{u}) - \Psi(\vec{U}) \le \eta \langle \nabla \Psi(\vec{U}), \vec{u} \rangle
+ \frac{2\eta^2}{3} \sum_a \partial_a \Psi(\vec{U}) \vec{u}[a]^2$. -/
theorem potential_add_smul_le {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) {u : A → ℝ} (hu : ‖u‖ ≤ 1) {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    potential c (U + η • u) - potential c U ≤
      η * (∑ a, gradPotential c U a * u a) +
        (2 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c U a * u a ^ 2 := by
  have hc1 : 1 < c := by linarith
  let v : A → ℝ := η • u
  let M : ℝ := (4 / 3 : ℝ) * ∑ a, gradPotential c U a * v a ^ 2
  let φ : ℝ → ℝ := fun θ ↦ potential c (U + θ • v)
  let φ' : ℝ → ℝ := fun θ ↦ ∑ a, gradPotential c (U + θ • v) a * v a
  let g : ℝ → ℝ := fun θ ↦ φ θ - φ 0 - θ * φ' 0 - (θ ^ 2 / 2) * M
  let g' : ℝ → ℝ := fun θ ↦ φ' θ - φ' 0 - θ * M
  have hg : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := by
    intro θ
    have h1 := (hasDerivAt_potential_line hc1 U v θ).sub_const (φ 0)
    have h2 := h1.sub ((hasDerivAt_id θ).mul_const (φ' 0))
    have h3 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * M) (θ * M) θ := by
      simpa [mul_comm] using (((hasDerivAt_pow 2 θ).div_const 2).mul_const M)
    convert h2.sub h3 using 1
    · ext t; rfl
    · dsimp [g', φ']; ring
  have hg'_right : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g' (lineRightSecondDeriv c (U + θ • v) v - M) (Set.Ioi θ) θ := by
    intro θ _
    have h1 := (hasDerivWithinAt_potential_line_deriv hc1 U v θ).sub_const (φ' 0)
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ t * M) M (Set.Ioi θ) θ := by
      simpa using ((hasDerivAt_id θ).mul_const M).hasDerivWithinAt
    exact h1.sub h2
  have hg'_bound : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, lineRightSecondDeriv c (U + θ • v) v - M ≤ 0 := by
    intro θ hθ
    have hcurv := (lineRightSecondDeriv_nonneg_le hc (U + θ • v) v).2
    have hseg : ∑ a, gradPotential c (U + θ • v) a * v a ^ 2 ≤ M := by
      dsimp [M]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hgp := gradPotential_add_smul_le_four_thirds hc U hu hη0.le hη8 hθ.1.le hθ.2.le a
      rw [show (U + (θ * η) • u) = U + θ • v by simp [v, mul_smul]] at hgp
      nlinarith [sq_nonneg (v a)]
    linarith
  have hg'_cont : Continuous g' := by
    have hcont_gp : Continuous (gradPotential c (A := A)) :=
      (locallyLipschitz_gradPotential hc).continuous
    have hcont_line : Continuous (fun t : ℝ ↦ U + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont_φ' : Continuous φ' := by
      dsimp [φ']
      classical
      refine Finset.univ.induction_on (by simpa using continuous_const) fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply a).comp (hcont_gp.comp hcont_line)).mul continuous_const).add ih
    exact (hcont_φ'.sub continuous_const).sub (continuous_id.mul continuous_const)
  have hg'_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g' θ ≤ 0 := by
    intro θ hθ
    have hint : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 θ) := integrableOn_zero
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hθ.1
      hg'_cont.continuousOn (fun x hx ↦ hg'_right x ⟨hx.1, hx.2.trans_le hθ.2⟩) hint
      (fun x hx ↦ hg'_bound x ⟨hx.1, hx.2.trans_le hθ.2⟩)
    simp only [intervalIntegral.integral_zero] at hsub
    have hg'0 : g' 0 = 0 := by simp [g']
    linarith
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
  have hg1 : g 1 ≤ 0 := by
    have hint : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) := integrableOn_zero
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
      hg_cont.continuousOn (fun x _ ↦ (hg x).hasDerivWithinAt) hint
      (fun x hx ↦ hg'_le x (Set.Ioo_subset_Icc_self hx))
    simp only [intervalIntegral.integral_zero] at hsub
    have hg0 : g 0 = 0 := by simp [g]
    linarith
  have hfinal : φ 1 - φ 0 ≤ φ' 0 + (1 / 2 : ℝ) * M := by
    dsimp [g] at hg1
    linarith
  have hv_sum : ∑ a, gradPotential c U a * v a = η * ∑ a, gradPotential c U a * u a := by
    simp only [v, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hv_sq_sum : (1 / 2 : ℝ) * M = (2 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c U a * u a ^ 2 := by
    simp only [M, v, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  simpa only [φ, φ', one_smul, zero_smul, add_zero, hv_sum, hv_sq_sum] using hfinal

end TaylorBound

/-! ### One-Round Optimistic Cancellation and Cumulative Potential Telescope -/

section OneRoundAndTelescope

/-- Sharp single-round potential change bound with coefficient $-4\eta^2/3$ for any single MORM
round with $c \ge 2$, $0 < \eta \le 1/16$, $\|\vec{u}_{\mathrm{prev}}\|_\infty \le 1$, and observed
utility vector $\vec{\nu} \in [0, 1]^A$. -/
theorem one_round_potential_change_sharp {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η)
    (hη16 : η ≤ 1 / 16) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) {uPrev ν : A → ℝ} (huPrev : ‖uPrev‖ ≤ 1)
    (hν : ∀ a, ν a ∈ Set.Icc (0 : ℝ) 1) :
    let x := mormResponse c η U uPrev
    let u := centeredUtility x ν
    potential c (η • (U + u)) - potential c (η • U) ≤
      2 * η ^ 2 * (∑ a, gradPotential c (η • U) a * (u a - uPrev a) ^ 2) -
        (4 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
  intro x u
  have hc1 : 1 < c := by linarith
  have hη8 : η ≤ 1 / 8 := by linarith
  have hu : ‖u‖ ≤ 1 := norm_centeredUtility_le_one x hν
  let w : A → ℝ := fun a ↦ gradPotential c (η • U) a * (1 + 4 * η * uPrev a)
  have hw_pos : ∀ a : A, 0 < w a := by
    intro a
    have hub : -1 ≤ uPrev a :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm uPrev a).trans huPrev)).1
    exact mul_pos (gradPotential_pos hc1 (η • U) a) (by nlinarith)
  have hZ_pos : 0 < ∑ b, w b := Finset.sum_pos (fun b _ ↦ hw_pos b) Finset.univ_nonempty
  have hx_weights : ∀ a : A, x.weights a = w a / ∑ b, w b := by
    intro a
    change (mormResponse c η U uPrev).weights a = w a / ∑ b, w b
    rw [mormResponse_eq_gradPotential hc1 η U uPrev]
    exact weights_normalizePositiveWeights_of_pos hw_pos a
  have hcenter : ∑ a, w a * u a = 0 := by
    have h0 : ∑ a, x.weights a * u a = 0 := inner_weights_centeredUtility x ν
    have hdiv : ∑ a, w a * u a = (∑ b, w b) * ∑ a, x.weights a * u a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hx_weights a]
      field_simp [hZ_pos.ne']
    rw [hdiv, h0, mul_zero]
  have hlin_cancel :
      ∑ a, gradPotential c (η • U) a * u a =
        -4 * η * ∑ a, gradPotential c (η • U) a * uPrev a * u a := by
    have hexpand : ∑ a, w a * u a =
        (∑ a, gradPotential c (η • U) a * u a) +
          4 * η * ∑ a, gradPotential c (η • U) a * uPrev a * u a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [w]
      ring
    linarith
  have htaylor := potential_add_smul_le hc (η • U) hu hη0 hη8
  rw [← smul_add] at htaylor
  have hquad :
      -4 * η ^ 2 * (∑ a, gradPotential c (η • U) a * uPrev a * u a) ≤
        2 * η ^ 2 * (∑ a, gradPotential c (η • U) a * (u a - uPrev a) ^ 2) -
          2 * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
    have hsum_id :
        -4 * (∑ a, gradPotential c (η • U) a * uPrev a * u a) =
          2 * (∑ a, gradPotential c (η • U) a * (u a - uPrev a) ^ 2) -
            2 * (∑ a, gradPotential c (η • U) a * u a ^ 2) -
            2 * ∑ a, gradPotential c (η • U) a * uPrev a ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hdrop : 0 ≤ ∑ a, gradPotential c (η • U) a * uPrev a ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (gradPotential_pos hc1 (η • U) a).le (sq_nonneg _)
    nlinarith
  calc
    potential c (η • (U + u)) - potential c (η • U)
      ≤ η * (∑ a, gradPotential c (η • U) a * u a) +
          (2 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := htaylor
    _ = -4 * η ^ 2 * (∑ a, gradPotential c (η • U) a * uPrev a * u a) +
          (2 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
        rw [hlin_cancel]; ring
    _ ≤ (2 * η ^ 2 * (∑ a, gradPotential c (η • U) a * (u a - uPrev a) ^ 2) -
          2 * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2) +
          (2 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 :=
        add_le_add_left hquad _
    _ = 2 * η ^ 2 * (∑ a, gradPotential c (η • U) a * (u a - uPrev a) ^ 2) -
          (4 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by ring

/-- One-round potential change bound (local to a single round, valid even when the learning rate
varies across rounds):
$\Psi(\eta \vec{U}^{(t+1)}) - \Psi(\eta \vec{U}^{(t)}) \le 2\eta^2 \sum_a \partial_a \Psi(\eta
\vec{U}^{(t)}) (\vec{u}^{(t)}[a] - \vec{u}^{(t-1)}[a])^2 - \eta^2 \sum_a \partial_a \Psi(\eta
\vec{U}^{(t)}) \vec{u}^{(t)}[a]^2$. -/
theorem one_round_potential_change {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η)
    (hη16 : η ≤ 1 / 16) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) {uPrev ν : A → ℝ} (huPrev : ‖uPrev‖ ≤ 1)
    (hν : ∀ a, ν a ∈ Set.Icc (0 : ℝ) 1) :
    let x := mormResponse c η U uPrev
    let u := centeredUtility x ν
    potential c (η • (U + u)) - potential c (η • U) ≤
      2 * η ^ 2 * (∑ a, gradPotential c (η • U) a * (u a - uPrev a) ^ 2) -
        η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
  intro x u
  have hc1 : 1 < c := by linarith
  have hsharp := one_round_potential_change_sharp hc hη0 hη16 U huPrev hν
  have hnn : 0 ≤ ∑ a, gradPotential c (η • U) a * u a ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (gradPotential_pos hc1 (η • U) a).le (sq_nonneg _)
  nlinarith

/-- Specialization of `one_round_potential_change` to round $t \ge 1$ of an open-loop fixed-rate
MORM trajectory. -/
theorem openLoop_one_round_potential_change {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η)
    (hη16 : η ≤ 1 / 16) {A : Type*} [Fintype A] [Nonempty A]
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) :
    potential c (η • openLoopCumUtil c η ν (t + 1)) -
        potential c (η • openLoopCumUtil c η ν t) ≤
      2 * η ^ 2 * (∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
          (openLoopCenteredUtil c η ν t a - openLoopCenteredUtil c η ν (t - 1) a) ^ 2) -
        η ^ 2 * ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
          openLoopCenteredUtil c η ν t a ^ 2 := by
  rw [openLoopCumUtil_succ c η ν ht, openLoopCenteredUtil_eq c η ν ht, openLoopStrategy_def]
  exact one_round_potential_change hc hη0 hη16 (openLoopCumUtil c η ν t)
    (norm_openLoopCenteredUtil_le_one c η hν (t - 1)) (hν t ht)

/-- Cumulative potential telescope bound for fixed-rate MORM ($0 < \eta \le 1/16$,
$c = 2 + \log d$, $d \ge 2$, $1 \le |\mathcal{A}| \le d$):
$\Psi(\eta \vec{U}^{(T+1)}) + \eta^2 \sum_{t=1}^T \sum_a \partial_a \Psi(\eta \vec{U}^{(t)})
\vec{u}^{(t)}[a]^2 \le 3c + 6\eta^2 \sum_{t=1}^T \|\vec{u}^{(t)} - \vec{u}^{(t-1)}\|_\infty^2$. -/
theorem potential_telescope_bound {d : ℕ} (hd : 2 ≤ d) {A : Type*} [Fintype A] [Nonempty A]
    (hcard : Fintype.card A ≤ d) {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    let c := mormScale d
    potential c (η • openLoopCumUtil c η ν (T + 1)) +
        η ^ 2 * ∑ t ∈ Finset.Ico 1 (T + 1),
          ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
            openLoopCenteredUtil c η ν t a ^ 2 ≤
      3 * c + 6 * η ^ 2 * ∑ t ∈ Finset.Ico 1 (T + 1),
        ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 := by
  intro c
  have hc2 : 2 ≤ c := (two_lt_mormScale hd).le
  have hc1 : 1 < c := by linarith
  have hstep : ∀ t : ℕ, 1 ≤ t →
      (potential c (η • openLoopCumUtil c η ν (t + 1)) -
          potential c (η • openLoopCumUtil c η ν t)) +
        η ^ 2 * ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
          openLoopCenteredUtil c η ν t a ^ 2 ≤
        6 * η ^ 2 * ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 := by
    intro t ht
    have h1 := openLoop_one_round_potential_change hc2 hη0 hη16 hν ht
    have hmass :
        ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
            (openLoopCenteredUtil c η ν t a - openLoopCenteredUtil c η ν (t - 1) a) ^ 2 ≤
          3 * ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 := by
      let diff := openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)
      calc
        ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a * (diff a) ^ 2
          ≤ ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a * ‖diff‖ ^ 2 := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_
                (gradPotential_pos hc1 _ a).le
              have ha : |diff a| ≤ ‖diff‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm diff a
              nlinarith [abs_nonneg (diff a), sq_abs (diff a)]
        _ = (∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a) * ‖diff‖ ^ 2 := by
              rw [← Finset.sum_mul]
        _ ≤ 3 * ‖diff‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (sum_gradPotential_le_three hd hcard _) (sq_nonneg _)
    nlinarith
  have htele :
      potential c (η • openLoopCumUtil c η ν (T + 1)) - potential c (0 : A → ℝ) +
        η ^ 2 * ∑ t ∈ Finset.Ico 1 (T + 1),
          ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
            openLoopCenteredUtil c η ν t a ^ 2 ≤
      6 * η ^ 2 * ∑ t ∈ Finset.Ico 1 (T + 1),
        ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 := by
    induction T with
    | zero =>
        simp
    | succ T ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1), mul_add, mul_add]
        have hs := hstep (T + 1) (by omega)
        linarith
  have hzero : potential c (0 : A → ℝ) < 3 * c := potential_zero_lt_three_mul hd hcard
  linarith

end OneRoundAndTelescope

end Papers.arxiv_2609_21976
