module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21470.StrongConvexity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# PPI-SVRG++: Epoch Doubling, Second-Moment Bounds, and Unbiased General-Convex Convergence

Formalizes the epoch-doubling schedule, unconstrained Algorithm 2 (`PPI-SVRG++`) rollout,
PPI snapshot bias $\Delta_{\mathrm{PPI}}$, general and conditional-expectation second-moment
bounds, epoch-doubling telescoping, and unconstrained unbiased $O(1/T)$ convergence under
general convexity from Sections 4.2 and 5.2 and Appendix B of `arXiv:2601.21470v1`.
The projected domain-diameter convergence theorem for nonzero PPI bias $\epsilon_{\mathrm{bias}}
> 0$ is formalized in `Papers.arxiv_2601_21470.ProjectedGeneralConvexity`.

## Main declarations

* `Papers.arxiv_2601_21470.ppiSvrgPlusEpochLen`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusTotalIter`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusTotalIter_eq`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusTotalIter_lt_two_mul_last`: epoch-doubling schedule
  $m_s = m_0 \cdot 2^{s-1}$ and total iteration bounds.
* `Papers.arxiv_2601_21470.ppiSvrgPlusSnap`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusNextStart`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusAvgSnapGap`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusAvgSnapGap_le_epochGap`: Algorithm 2 averaged snapshot and
  Jensen suboptimality bound.
* `Papers.arxiv_2601_21470.ppiBias`,
  `Papers.arxiv_2601_21470.empMean_ppiSvrgDir_eq_add_ppiBias`,
  `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le_with_bias`,
  `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le_general_with_bias`,
  `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le_four_mul_lam_with_bias`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_one_step_descent_general`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_one_step_descent`: PPI bias, second-moment bounds (both
  without and with $\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$), and single-iteration descent
  inequalities.
* `Papers.arxiv_2601_21470.ppiSvrgPlus_doubling_lhs_eq_general`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_telescoping_bound_general`,
  `Papers.arxiv_2601_21470.PpiSvrgPlusHist`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusState`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusExpGap`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_convergence_unbiased_general`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_convergence_unbiased`: epoch-doubling telescoping and
  unconstrained unbiased $O(1/T)$ convergence theorems.

## Source correspondence

From `arXiv:2601.21470`, Sections 4.2 and 5.2 and Appendix B:

* `\label{alg:ppi_svrg_plus}`, `\label{eq:update_ppi_plus}`:
  `Papers.arxiv_2601_21470.ppiSvrgPlusEpochLen`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusTotalIter`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusSnap`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusNextStart`,
  `Papers.arxiv_2601_21470.PpiSvrgPlusHist`,
  `Papers.arxiv_2601_21470.ppiSvrgPlusState`.
* `\label{eq:one_step_descent}`:
  `Papers.arxiv_2601_21470.ppiBias`,
  `Papers.arxiv_2601_21470.empSecondMoment_ppiSvrgDir_le_general_with_bias`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_one_step_descent_general`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_one_step_descent`.
* `\label{thm:convergence_ppi_plus}`,
  `\label{rem:comparison_svrg}`:
  `Papers.arxiv_2601_21470.ppiSvrgPlus_telescoping_bound_general`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_convergence_unbiased_general`,
  `Papers.arxiv_2601_21470.ppiSvrgPlus_convergence_unbiased`.

## Formalization notes

See `Papers/arxiv_2601_21470/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2601_21470/Counterexamples.lean`: when $\epsilon_{\mathrm{bias}} > 0$, unconstrained
Algorithm 2 can diverge linearly in $T$; the repaired convergence theorem for nonzero
$\epsilon_{\mathrm{bias}}$ on a closed ball of diameter $D$ is proved in
`Papers.arxiv_2601_21470.ProjectedGeneralConvexity`.
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### Epoch-doubling schedule $m_s = m_0 \cdot 2^{s-1}$ and total iteration bounds -/

section EpochDoublingSchedule

/-- Epoch length $m_{k+1} = m_0 \cdot 2^k$ of the $(k+1)$-th outer epoch ($k = s - 1 \ge 0$) in
Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusEpochLen (m₀ k : ℕ) : ℕ :=
  m₀ * 2 ^ k

/-- Defining formula for `ppiSvrgPlusEpochLen`. -/
theorem ppiSvrgPlusEpochLen_def (m₀ k : ℕ) :
    ppiSvrgPlusEpochLen m₀ k = m₀ * 2 ^ k := by rfl

/-- The initial epoch ($k = 0$, $s = 1$) has length $m_1 = m_0$. -/
@[simp, grind =]
theorem ppiSvrgPlusEpochLen_zero (m₀ : ℕ) :
    ppiSvrgPlusEpochLen m₀ 0 = m₀ := by
  simp [ppiSvrgPlusEpochLen]

/-- Epoch doubling property $m_{s+1} = 2 m_s$: each outer epoch doubles the inner-loop length. -/
theorem ppiSvrgPlusEpochLen_succ (m₀ k : ℕ) :
    ppiSvrgPlusEpochLen m₀ (k + 1) = 2 * ppiSvrgPlusEpochLen m₀ k := by
  simp only [ppiSvrgPlusEpochLen, pow_succ]
  ring

/-- Real-cast epoch doubling property $(m_{s+1} : \mathbb{R}) = 2 (m_s : \mathbb{R})$. -/
theorem cast_ppiSvrgPlusEpochLen_succ (m₀ k : ℕ) :
    (ppiSvrgPlusEpochLen m₀ (k + 1) : ℝ) = 2 * (ppiSvrgPlusEpochLen m₀ k : ℝ) := by
  rw [ppiSvrgPlusEpochLen_succ, Nat.cast_mul, Nat.cast_ofNat]

/-- Every epoch length $m_{k+1} = m_0 \cdot 2^k$ is positive whenever $m_0 > 0$. -/
theorem ppiSvrgPlusEpochLen_pos {m₀ : ℕ} (hm₀ : 0 < m₀) (k : ℕ) :
    0 < ppiSvrgPlusEpochLen m₀ k :=
  Nat.mul_pos hm₀ (Nat.pow_pos (by decide))

/-- Total number of inner iterations $T = \sum_{s=1}^S m_s = \sum_{k=0}^{S-1} m_0 \cdot 2^k$ over
$S$ outer epochs of Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusTotalIter (m₀ S : ℕ) : ℕ :=
  ∑ k ∈ range S, ppiSvrgPlusEpochLen m₀ k

/-- Defining formula for `ppiSvrgPlusTotalIter`. -/
theorem ppiSvrgPlusTotalIter_def (m₀ S : ℕ) :
    ppiSvrgPlusTotalIter m₀ S = ∑ k ∈ range S, ppiSvrgPlusEpochLen m₀ k := by rfl

/-- At $S = 0$ epochs, the total inner iteration count is `0`. -/
@[simp, grind =]
theorem ppiSvrgPlusTotalIter_zero (m₀ : ℕ) :
    ppiSvrgPlusTotalIter m₀ 0 = 0 := by
  simp [ppiSvrgPlusTotalIter]

/-- Adding epoch $S + 1$ appends `ppiSvrgPlusEpochLen m₀ S` inner steps. -/
theorem ppiSvrgPlusTotalIter_succ (m₀ S : ℕ) :
    ppiSvrgPlusTotalIter m₀ (S + 1) =
      ppiSvrgPlusTotalIter m₀ S + ppiSvrgPlusEpochLen m₀ S :=
  sum_range_succ (ppiSvrgPlusEpochLen m₀) S

/-- Exact geometric-series identity $T + m_0 = m_0 \cdot 2^S$ for the total inner iterations over
$S$ epochs. -/
theorem ppiSvrgPlusTotalIter_add_init_eq (m₀ S : ℕ) :
    ppiSvrgPlusTotalIter m₀ S + m₀ = m₀ * 2 ^ S := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [ppiSvrgPlusTotalIter_succ, ppiSvrgPlusEpochLen_def, add_right_comm, ih, pow_succ]
    ring

/-- Closed-form geometric-series formula $T = \sum_{s=1}^S m_0 2^{s-1} = m_0 (2^S - 1)$
(Appendix B Step 5). -/
theorem ppiSvrgPlusTotalIter_eq (m₀ S : ℕ) :
    ppiSvrgPlusTotalIter m₀ S = m₀ * (2 ^ S - 1) := by
  rw [Nat.mul_sub_one, ← ppiSvrgPlusTotalIter_add_init_eq m₀ S, Nat.add_sub_cancel]

/-- For $S \ge 1$, the total iteration count satisfies $T + m_0 = 2 m_S$ where
$m_S = m_0 \cdot 2^{S-1}$ is the final epoch length. -/
theorem ppiSvrgPlusTotalIter_add_init_eq_two_mul_last (m₀ : ℕ) {S : ℕ} (hS : 0 < S) :
    ppiSvrgPlusTotalIter m₀ S + m₀ = 2 * ppiSvrgPlusEpochLen m₀ (S - 1) := by
  rw [ppiSvrgPlusTotalIter_add_init_eq, ppiSvrgPlusEpochLen_def]
  cases S with
  | zero => contradiction
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- The total iteration count is positive whenever $m_0 > 0$ and $S > 0$. -/
theorem ppiSvrgPlusTotalIter_pos {m₀ S : ℕ} (hm₀ : 0 < m₀) (hS : 0 < S) :
    0 < ppiSvrgPlusTotalIter m₀ S := by
  cases S with
  | zero => contradiction
  | succ k =>
    rw [ppiSvrgPlusTotalIter_succ]
    exact Nat.add_pos_right _ (ppiSvrgPlusEpochLen_pos hm₀ k)

/-- Strict upper bound $T < 2 m_S$ (Appendix B Step 5: $T = 2 m_S - m_0 < 2 m_S$). -/
theorem ppiSvrgPlusTotalIter_lt_two_mul_last {m₀ S : ℕ} (hm₀ : 0 < m₀) (hS : 0 < S) :
    ppiSvrgPlusTotalIter m₀ S < 2 * ppiSvrgPlusEpochLen m₀ (S - 1) := by
  have h := ppiSvrgPlusTotalIter_add_init_eq_two_mul_last m₀ hS
  omega

/-- Real-cast ratio bound $\frac{T}{m_S} < 2$ (Appendix B Step 5). -/
theorem ppiSvrgPlusTotalIter_div_last_lt_two {m₀ S : ℕ} (hm₀ : 0 < m₀) (hS : 0 < S) :
    (ppiSvrgPlusTotalIter m₀ S : ℝ) / (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) < 2 := by
  have hlast_pos : (0 : ℝ) < (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) :=
    Nat.cast_pos.2 (ppiSvrgPlusEpochLen_pos hm₀ (S - 1))
  rw [div_lt_iff₀ hlast_pos]
  exact_mod_cast ppiSvrgPlusTotalIter_lt_two_mul_last hm₀ hS

/-- Real-cast inverse bound $\frac{1}{m_S} < \frac{2}{T}$ (Appendix B Step 5). -/
theorem inv_ppiSvrgPlusEpochLen_last_lt_two_div_totalIter {m₀ S : ℕ} (hm₀ : 0 < m₀)
    (hS : 0 < S) :
    ((ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ))⁻¹ < 2 / (ppiSvrgPlusTotalIter m₀ S : ℝ) := by
  have hlast_pos : (0 : ℝ) < (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) :=
    Nat.cast_pos.2 (ppiSvrgPlusEpochLen_pos hm₀ (S - 1))
  have hT_pos : (0 : ℝ) < (ppiSvrgPlusTotalIter m₀ S : ℝ) :=
    Nat.cast_pos.2 (ppiSvrgPlusTotalIter_pos hm₀ hS)
  rw [← one_div, div_lt_div_iff₀ hlast_pos hT_pos, one_mul]
  exact_mod_cast ppiSvrgPlusTotalIter_lt_two_mul_last hm₀ hS

/-- Real-cast ratio identity $\frac{m_1}{m_S} = \frac{1}{2^{S-1}}$ (Appendix B Step 5). -/
theorem ppiSvrgPlusEpochLen_zero_div_last_eq {m₀ : ℕ} (hm₀ : 0 < m₀) (S : ℕ) :
    (ppiSvrgPlusEpochLen m₀ 0 : ℝ) / (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) =
      1 / (2 : ℝ) ^ (S - 1) := by
  have hm₀_ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm₀.ne'
  rw [ppiSvrgPlusEpochLen_zero, ppiSvrgPlusEpochLen_def, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  simpa using mul_div_mul_left (1 : ℝ) ((2 : ℝ) ^ (S - 1)) hm₀_ne

/-- Decay bound $\frac{1}{2^{S-1}} < \frac{2 m_0}{T}$ relating the geometric initial-gap decay to
$O(1/T)$. -/
theorem one_div_two_pow_lt_two_mul_init_div_totalIter {m₀ S : ℕ} (hm₀ : 0 < m₀) (hS : 0 < S) :
    1 / (2 : ℝ) ^ (S - 1) < 2 * (m₀ : ℝ) / (ppiSvrgPlusTotalIter m₀ S : ℝ) := by
  have hinv := inv_ppiSvrgPlusEpochLen_last_lt_two_div_totalIter hm₀ hS
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hmul := mul_lt_mul_of_pos_left hinv hm₀_pos
  have hlhs : (m₀ : ℝ) * ((ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ))⁻¹ = 1 / (2 : ℝ) ^ (S - 1) := by
    rw [← div_eq_mul_inv]
    simpa [ppiSvrgPlusEpochLen_zero] using ppiSvrgPlusEpochLen_zero_div_last_eq hm₀ S
  have hrhs : (m₀ : ℝ) * (2 / (ppiSvrgPlusTotalIter m₀ S : ℝ)) =
      2 * (m₀ : ℝ) / (ppiSvrgPlusTotalIter m₀ S : ℝ) := by ring
  rw [hlhs, hrhs] at hmul
  exact hmul

end EpochDoublingSchedule

/-! ### Algorithm 2 averaged snapshot update and Jensen suboptimality bound -/

section AveragedSnapshot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Averaged snapshot $\tilde\theta_s = \frac{1}{m_s} \sum_{t=0}^{m_s - 1} \theta_t^s$ computed at
Line 12 of Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusSnap (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin m → Fin n) : E :=
  (m : ℝ)⁻¹ • ∑ τ : Fin m, ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)

/-- Defining formula for `ppiSvrgPlusSnap`. -/
theorem ppiSvrgPlusSnap_def (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin m → Fin n) :
    ppiSvrgPlusSnap n m gradEll gradG μSnap η θInit θSnap ω =
      (m : ℝ)⁻¹ • ∑ τ : Fin m,
        ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ) := by rfl

/-- Next-epoch initial iterate $\theta_0^{s+1} = \theta_{m_s}^s$ continuing from the last inner
iterate at Line 13 of Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusNextStart (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin m → Fin n) : E :=
  ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last m)

/-- Defining formula for `ppiSvrgPlusNextStart`. -/
theorem ppiSvrgPlusNextStart_def (n m : ℕ) (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θInit θSnap : E) (ω : Fin m → Fin n) :
    ppiSvrgPlusNextStart n m gradEll gradG μSnap η θInit θSnap ω =
      ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.last m) := by rfl

/-- Pathwise Jensen inequality for the iterate-averaged snapshot $\tilde\theta_s(\omega)$ of
Algorithm 2. -/
theorem empiricalLoss_ppiSvrgPlusSnap_sub_le {n m : ℕ} (hm : 0 < m)
    {ell : Fin n → E → ℝ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θStar θInit θSnap : E) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (ω : Fin m → Fin n) :
    empiricalLoss n ell (ppiSvrgPlusSnap n m gradEll gradG μSnap η θInit θSnap ω) -
        empiricalLoss n ell θStar ≤
      (m : ℝ)⁻¹ * ∑ τ : Fin m,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
          empiricalLoss n ell θStar) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hLconv : ConvexOn ℝ univ (empiricalLoss n ell) := convexOn_empiricalLoss hconv
  have hjensen := hLconv.map_sum_le (t := univ) (w := fun _ : Fin m ↦ (m : ℝ)⁻¹)
    (p := fun τ : Fin m ↦ ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ))
    (fun _ _ ↦ inv_nonneg.2 hm_pos.le) (by simp [hm0]) (fun _ _ ↦ mem_univ _)
  rw [← smul_sum] at hjensen
  simp only [smul_eq_mul] at hjensen
  have hrhs : (∑ τ : Fin m, (m : ℝ)⁻¹ *
      empiricalLoss n ell (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ))) -
      empiricalLoss n ell θStar =
      (m : ℝ)⁻¹ * ∑ τ : Fin m,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
          empiricalLoss n ell θStar) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  rw [ppiSvrgPlusSnap, ← hrhs]
  linarith

/-- Expected suboptimality gap
$\mathbb{E}_\omega[L^n(\tilde\theta_s(\omega)) - L^n(\theta_\star)]$ of the iterate-averaged
snapshot $\tilde\theta_s = \frac{1}{m}\sum_{t=0}^{m-1} \theta_t$ in Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusAvgSnapGap (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
    (empiricalLoss n ell (ppiSvrgPlusSnap n m gradEll gradG μSnap η θInit θSnap ω) -
      empiricalLoss n ell θStar)

/-- Defining formula for `ppiSvrgPlusAvgSnapGap`. -/
theorem ppiSvrgPlusAvgSnapGap_def (n m : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (θStar θInit θSnap : E) :
    ppiSvrgPlusAvgSnapGap n m ell gradEll gradG μSnap η θStar θInit θSnap =
      ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
        (empiricalLoss n ell (ppiSvrgPlusSnap n m gradEll gradG μSnap η θInit θSnap ω) -
          empiricalLoss n ell θStar) := by rfl

/-- Jensen inequality for the expected averaged-snapshot gap (Appendix B Step 4). -/
theorem ppiSvrgPlusAvgSnapGap_le_epochGap {n m : ℕ} (hm : 0 < m)
    {ell : Fin n → E → ℝ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θStar θInit θSnap : E) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i)) :
    ppiSvrgPlusAvgSnapGap n m ell gradEll gradG μSnap η θStar θInit θSnap ≤
      ppiSvrgEpochGap n m ell gradEll gradG μSnap η θStar θInit θSnap := by
  have hsum : ∑ ω : Fin m → Fin n,
      (empiricalLoss n ell (ppiSvrgPlusSnap n m gradEll gradG μSnap η θInit θSnap ω) -
        empiricalLoss n ell θStar) ≤
      ∑ ω : Fin m → Fin n, (m : ℝ)⁻¹ * ∑ τ : Fin m,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
          empiricalLoss n ell θStar) :=
    sum_le_sum fun ω _ ↦
      empiricalLoss_ppiSvrgPlusSnap_sub_le hm gradEll gradG μSnap η θStar θInit θSnap hconv ω
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) m))
  rw [ppiSvrgPlusAvgSnapGap, ppiSvrgEpochGap_def, ppiSvrgEpochSumGap_def]
  calc
    ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n,
        (empiricalLoss n ell (ppiSvrgPlusSnap n m gradEll gradG μSnap η θInit θSnap ω) -
          empiricalLoss n ell θStar)
      ≤ ((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n, (m : ℝ)⁻¹ * ∑ τ : Fin m,
          (empiricalLoss n ell
            (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
            empiricalLoss n ell θStar) := hmul
    _ = (m : ℝ)⁻¹ * (((n : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin n, ∑ τ : Fin m,
          (empiricalLoss n ell
            (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω (Fin.castSucc τ)) -
            empiricalLoss n ell θStar)) := by
        rw [← mul_sum]
        ring

/-- Scaled Jensen inequality for the expected averaged-snapshot gap (Appendix B Step 4). -/
theorem mul_ppiSvrgPlusAvgSnapGap_le_sumGap {n m : ℕ} (hm : 0 < m)
    {ell : Fin n → E → ℝ} (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ)
    (θStar θInit θSnap : E) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i)) :
    (m : ℝ) * ppiSvrgPlusAvgSnapGap n m ell gradEll gradG μSnap η θStar θInit θSnap ≤
      ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hle := mul_le_mul_of_nonneg_left
    (ppiSvrgPlusAvgSnapGap_le_epochGap hm gradEll gradG μSnap η θStar θInit θSnap hconv) hm_pos.le
  rwa [← ppiSvrgEpochSumGap_eq_mul_epochGap hm] at hle

end AveragedSnapshot

/-! ### PPI snapshot bias $\Delta_{\mathrm{PPI}}$, second-moment bounds, and 1-step descent -/

section SingleStepDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- PPI snapshot gradient bias
$\Delta_{\mathrm{PPI}}(\tilde\theta) = \tilde\mu - \nabla \hat{L}_n^g(\tilde\theta)$
from Appendix B Step 1 and Theorem 5.5. -/
def ppiBias (n : ℕ) (gradG : Fin n → E → E) (μSnap θSnap : E) : E :=
  μSnap - empiricalGrad n gradG θSnap

/-- Defining formula for `ppiBias`. -/
theorem ppiBias_def (n : ℕ) (gradG : Fin n → E → E) (μSnap θSnap : E) :
    ppiBias n gradG μSnap θSnap = μSnap - empiricalGrad n gradG θSnap := by rfl

/-- When the snapshot anchor equals the empirical auxiliary gradient on the labeled set,
$\Delta_{\mathrm{PPI}}(\tilde\theta) = 0$. -/
@[simp, grind =]
theorem ppiBias_self (n : ℕ) (gradG : Fin n → E → E) (θSnap : E) :
    ppiBias n gradG (empiricalGrad n gradG θSnap) θSnap = 0 :=
  sub_self _

/-- When $\tilde\mu = \nabla \hat{L}_{N+n}^g(\tilde\theta)$, the PPI bias equals
$\nabla \hat{L}_{N+n}^g(\tilde\theta) - \nabla \hat{L}_n^g(\tilde\theta)$ from Theorem 5.5. -/
theorem ppiBias_ppiSnapGrad_eq (n N : ℕ) (gradGAll : Fin (n + N) → E → E) (θSnap : E) :
    ppiBias n (fun i ↦ gradGAll (Fin.castAdd N i)) (ppiSnapGrad (n + N) gradGAll θSnap) θSnap =
      empiricalGrad (n + N) gradGAll θSnap -
        empiricalGrad n (fun i ↦ gradGAll (Fin.castAdd N i)) θSnap := by
  rw [ppiBias_def, ppiSnapGrad_def]

/-- Expected update direction identity (Appendix B Step 1):
$\mathbb{E}_i[v_t^s(i)] = \nabla \hat{L}_n(\theta_t^s) + \Delta_{\mathrm{PPI}}(\tilde\theta_{s-1})$.
-/
theorem empMean_ppiSvrgDir_eq_add_ppiBias {n : ℕ} (hn : 0 < n)
    (gradEll gradG : Fin n → E → E) (μSnap θ θSnap : E) :
    empMean (ppiSvrgDir n gradEll gradG μSnap θ θSnap) =
      empiricalGrad n gradEll θ + ppiBias n gradG μSnap θSnap := by
  rw [empMean_def, ppiBias_def]
  exact avg_ppiSvrgDir_eq hn gradEll gradG μSnap θ θSnap

/-- Update-direction second-moment bound with arbitrary snapshot anchor `μSnap` (Appendix B
Step 2): at a critical point `θStar` with `empiricalGrad n gradEll θStar = 0`,
$\mathbb{E}_i[\|v_t(i)\|_2^2] \le
2\mathbb{E}_i[\|\nabla \ell_i(\theta) - \nabla \ell_i(\theta_\star)\|_2^2] +
2\mathrm{Var}(\nabla \ell(\theta_\star) - \nabla g(\tilde\theta)) +
2\|\Delta_{\mathrm{PPI}}(\tilde\theta)\|_2^2$. -/
theorem empSecondMoment_ppiSvrgDir_le_with_bias {n : ℕ} (hn : 0 < n)
    (gradEll gradG : Fin n → E → E) {θStar : E}
    (hgrad0 : empiricalGrad n gradEll θStar = 0) (μSnap θ θSnap : E) :
    empSecondMoment (ppiSvrgDir n gradEll gradG μSnap θ θSnap) ≤
      2 * empSecondMoment (fun i ↦ gradEll i θ - gradEll i θStar) +
        2 * empVar (fun i ↦ gradEll i θStar - gradG i θSnap) +
        2 * ‖ppiBias n gradG μSnap θSnap‖ ^ 2 := by
  let U : Fin n → E := fun i ↦ gradEll i θ - gradEll i θStar
  let W : Fin n → E := ppiSvrgDir n gradEll gradG μSnap θStar θSnap
  have hpt : ∀ i : Fin n,
      ‖ppiSvrgDir n gradEll gradG μSnap θ θSnap i‖ ^ 2 ≤ 2 * ‖U i‖ ^ 2 + 2 * ‖W i‖ ^ 2 := by
    intro i
    have hsplit : ppiSvrgDir n gradEll gradG μSnap θ θSnap i = U i + W i := by
      simp only [ppiSvrgDir_def, U, W]
      abel
    rw [hsplit]
    exact norm_add_sq_le_two_mul_norm_sq (U i) (W i)
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ ↦ hpt i)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  have hmeanW : empMean W = ppiBias n gradG μSnap θSnap := by
    change empMean (ppiSvrgDir n gradEll gradG μSnap θStar θSnap) = ppiBias n gradG μSnap θSnap
    rw [empMean_ppiSvrgDir_eq_add_ppiBias hn, hgrad0, zero_add]
  have hmean0 : empMean (fun i ↦ gradEll i θStar - gradG i θSnap) =
      -empiricalGrad n gradG θSnap := by
    rw [empMean_sub, empMean_def, empMean_def, ← empiricalGrad_def, ← empiricalGrad_def, hgrad0,
      zero_sub]
  have hvarW : empVar W = empVar (fun i ↦ gradEll i θStar - gradG i θSnap) := by
    have hptW : ∀ i : Fin n,
        W i - empMean W =
          (gradEll i θStar - gradG i θSnap) -
            empMean (fun j ↦ gradEll j θStar - gradG j θSnap) := by
      intro i
      rw [hmeanW, hmean0, ppiBias_def]
      dsimp [W]
      rw [ppiSvrgDir_def]
      abel
    simp only [empVar_def, hptW]
  have hW : empSecondMoment W =
      empVar (fun i ↦ gradEll i θStar - gradG i θSnap) +
        ‖ppiBias n gradG μSnap θSnap‖ ^ 2 := by
    rw [empSecondMoment_eq_empVar_add_norm_empMean_sq hn W, hvarW, hmeanW]
  have h1 : empSecondMoment (ppiSvrgDir n gradEll gradG μSnap θ θSnap) ≤
      2 * empSecondMoment U + 2 * empSecondMoment W := by
    simp only [empSecondMoment_def, sum_add_distrib, ← mul_sum] at hsum ⊢
    linarith
  linarith

/-- General second-moment bound for the PPI-SVRG++ update direction WITHOUT requiring
$\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$: for any convex $\lambda$-smooth component
losses `ell i` and any auxiliary gradients `gradG i` and anchor `μSnap`,
$\mathbb{E}_i[\|v_t(i)\|_2^2] \le
4\lambda(\hat{L}_n(\theta) - \hat{L}_n(\theta_\star)) +
8\lambda(\hat{L}_n(\tilde\theta) - \hat{L}_n(\theta_\star)) +
4\mathbb{E}_i[\|\nabla \ell_i(\tilde\theta) - \nabla g_i(\tilde\theta)\|_2^2] +
2\|\Delta_{\mathrm{PPI}}(\tilde\theta)\|_2^2$. -/
theorem empSecondMoment_ppiSvrgDir_le_general_with_bias {n : ℕ} (hn : 0 < n) {lam : ℝ}
    {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E} (gradG : Fin n → E → E) {θStar : E}
    (hlam : 0 ≤ lam) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (μSnap θ θSnap : E) :
    empSecondMoment (ppiSvrgDir n gradEll gradG μSnap θ θSnap) ≤
      4 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar) +
        8 * lam * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        4 * empSecondMoment (fun i ↦ gradEll i θSnap - gradG i θSnap) +
        2 * ‖ppiBias n gradG μSnap θSnap‖ ^ 2 := by
  have hgrad0 : empiricalGrad n gradEll θStar = 0 :=
    empiricalGrad_eq_zero_of_isMin (hasLipschitzGrad_empiricalLoss hlam hs) hmin
  have h1 := empSecondMoment_ppiSvrgDir_le_with_bias hn gradEll gradG hgrad0 μSnap θ θSnap
  have h2 := empSecondMoment_grad_sub_le_two_mul_sub hlam hconv hs hmin θ
  have hsplit : (fun i : Fin n ↦ gradEll i θStar - gradG i θSnap) =
      (fun i : Fin n ↦ (gradEll i θStar - gradEll i θSnap) +
        (gradEll i θSnap - gradG i θSnap)) := by
    ext i; abel
  have hvar_split : empVar (fun i ↦ gradEll i θStar - gradG i θSnap) ≤
      2 * empVar (fun i ↦ gradEll i θStar - gradEll i θSnap) +
        2 * empVar (fun i ↦ gradEll i θSnap - gradG i θSnap) := by
    rw [hsplit]
    exact empVar_add_le_two_mul _ _
  have h3 := empVar_grad_sub_le_two_mul_sub hlam hconv hs hmin θSnap
  have h4 := empVar_le_empSecondMoment (fun i ↦ gradEll i θSnap - gradG i θSnap)
  linarith

/-- Sharper second-moment bound for the PPI-SVRG++ update direction when
$\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$:
$\mathbb{E}_i[\|v_t(i)\|_2^2] \le
4\lambda(\hat{L}_n(\theta) - \hat{L}_n(\theta_\star) +
\hat{L}_n(\tilde\theta) - \hat{L}_n(\theta_\star)) +
2\mathrm{Var}(\nabla \ell(\theta_\star) - \nabla g(\theta_\star)) +
2\|\Delta_{\mathrm{PPI}}(\tilde\theta)\|_2^2$. -/
theorem empSecondMoment_ppiSvrgDir_le_four_mul_lam_with_bias {n : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) {lam : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E}
    (π : Fin n → Z) {θStar : E} (hlam : 0 ≤ lam)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i)
    (μSnap θ θSnap : E) :
    empSecondMoment (ppiSvrgDir n gradEll gradG μSnap θ θSnap) ≤
      4 * lam * (empiricalLoss n ell θ - empiricalLoss n ell θStar +
          (empiricalLoss n ell θSnap - empiricalLoss n ell θStar)) +
        2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        2 * ‖ppiBias n gradG μSnap θSnap‖ ^ 2 := by
  have hgrad0 : empiricalGrad n gradEll θStar = 0 :=
    empiricalGrad_eq_zero_of_isMin (hasLipschitzGrad_empiricalLoss hlam hs) hmin
  have h1 := empSecondMoment_ppiSvrgDir_le_with_bias hn gradEll gradG hgrad0 μSnap θ θSnap
  have h2 := empSecondMoment_grad_sub_le_two_mul_sub hlam hconv hs hmin θ
  have h3 : empVar (fun i ↦ gradEll i θStar - gradG i θSnap) =
      empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        empVar (fun i ↦ gradG i θStar - gradG i θSnap) := by
    simpa [← hg] using empVar_sub_add_eq_of_condExpFin π
      (fun i ↦ gradEll i θStar) (fun i ↦ gradEll i θSnap)
  have h4 := empVar_condExpFin_grad_sub_le π hlam hconv hs hmin hg θSnap
  have h5 : 0 ≤ empScalarMean (condVarFin π (fun i ↦ gradEll i θStar - gradEll i θSnap)) :=
    empScalarMean_nonneg (condVarFin_nonneg π _)
  linarith

/-- Exact single inner-step expected squared-distance identity with arbitrary snapshot anchor
`μSnap` (Appendix B Step 3). -/
theorem empScalarMean_norm_ppiSvrgStep_sub_sq_eq_with_bias {n : ℕ} (hn : 0 < n)
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) (θStar θ θSnap : E) :
    empScalarMean (fun i ↦
        ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2) =
      ‖θ - θStar‖ ^ 2 -
        2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ + ppiBias n gradG μSnap θSnap⟫ +
        η ^ 2 * empSecondMoment (ppiSvrgDir n gradEll gradG μSnap θ θSnap) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpt : ∀ i : Fin n,
      ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2 =
        ‖θ - θStar‖ ^ 2 -
          2 * η * ⟪θ - θStar, ppiSvrgDir n gradEll gradG μSnap θ θSnap i⟫ +
          η ^ 2 * ‖ppiSvrgDir n gradEll gradG μSnap θ θSnap i‖ ^ 2 := by
    intro i
    have hrew : ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar =
        (θ - θStar) - η • ppiSvrgDir n gradEll gradG μSnap θ θSnap i := by
      simp only [ppiSvrgStep_def]
      abel
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have havg := empMean_ppiSvrgDir_eq_add_ppiBias hn gradEll gradG μSnap θ θSnap
  simp only [empScalarMean_def, empSecondMoment_def, hpt, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← inner_sum]
  have hinner : (n : ℝ)⁻¹ * (2 * η * ⟪θ - θStar,
      ∑ i : Fin n, ppiSvrgDir n gradEll gradG μSnap θ θSnap i⟫) =
      2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ + ppiBias n gradG μSnap θSnap⟫ := by
    rw [← havg, empMean_def, real_inner_smul_right]
    ring
  calc
    (n : ℝ)⁻¹ * ((n : ℝ) * ‖θ - θStar‖ ^ 2 -
        2 * η * ⟪θ - θStar,
          ∑ x : Fin n, ppiSvrgDir n gradEll gradG μSnap θ θSnap x⟫ +
        η ^ 2 * ∑ x : Fin n,
          ‖ppiSvrgDir n gradEll gradG μSnap θ θSnap x‖ ^ 2)
      = (n : ℝ)⁻¹ * ((n : ℝ) * ‖θ - θStar‖ ^ 2) -
          (n : ℝ)⁻¹ * (2 * η * ⟪θ - θStar,
            ∑ x : Fin n, ppiSvrgDir n gradEll gradG μSnap θ θSnap x⟫) +
          η ^ 2 * ((n : ℝ)⁻¹ * ∑ x : Fin n,
            ‖ppiSvrgDir n gradEll gradG μSnap θ θSnap x‖ ^ 2) := by
        ring
    _ = ‖θ - θStar‖ ^ 2 -
          2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ + ppiBias n gradG μSnap θSnap⟫ +
          η ^ 2 * ((n : ℝ)⁻¹ * ∑ x : Fin n,
            ‖ppiSvrgDir n gradEll gradG μSnap θ θSnap x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul, hinner]

/-- General single-iteration descent inequality WITHOUT requiring
$\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$:
$2\eta(1 - 2\lambda\eta)(\hat{L}_n(\theta) - \hat{L}_n(\theta_\star)) \le
\|\theta - \theta_\star\|_2^2 - \mathbb{E}_i[\|\theta' - \theta_\star\|_2^2] +
8\lambda\eta^2(\hat{L}_n(\tilde\theta) - \hat{L}_n(\theta_\star)) +
4\eta^2 \mathbb{E}_i[\|\nabla \ell_i(\tilde\theta) - \nabla g_i(\tilde\theta)\|_2^2] +
2\eta^2 \|\Delta_{\mathrm{PPI}}(\tilde\theta)\|_2^2 +
2\eta \|\theta - \theta_\star\|_2 \|\Delta_{\mathrm{PPI}}(\tilde\theta)\|_2$. -/
theorem ppiSvrgPlus_one_step_descent_general {n : ℕ} (hn : 0 < n) {lam η : ℝ}
    {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E} (gradG : Fin n → E → E) {θStar : E}
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (μSnap θ θSnap : E) :
    2 * η * (1 - 2 * lam * η) * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      ‖θ - θStar‖ ^ 2 -
        empScalarMean (fun i ↦ ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2) +
        8 * lam * η ^ 2 * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        4 * η ^ 2 * empSecondMoment (fun i ↦ gradEll i θSnap - gradG i θSnap) +
        2 * η ^ 2 * ‖ppiBias n gradG μSnap θSnap‖ ^ 2 +
        2 * η * ‖θ - θStar‖ * ‖ppiBias n gradG μSnap θSnap‖ := by
  rw [empScalarMean_norm_ppiSvrgStep_sub_sq_eq_with_bias hn gradEll gradG μSnap η θStar θ θSnap,
    inner_add_right]
  have hLconv := convexOn_empiricalLoss hconv
  have hLsmooth := hasLipschitzGrad_empiricalLoss hlam hs
  have hsupp := hLconv.add_inner_le_of_hasFDerivAt (hLsmooth.hasFDerivAt θ) θStar
  have hinner : empiricalLoss n ell θ - empiricalLoss n ell θStar ≤
      ⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
    have hrev : ⟪empiricalGrad n gradEll θ, θStar - θ⟫ =
        -⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have hcs : -⟪θ - θStar, ppiBias n gradG μSnap θSnap⟫ ≤
      ‖θ - θStar‖ * ‖ppiBias n gradG μSnap θSnap‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hv := empSecondMoment_ppiSvrgDir_le_general_with_bias hn gradG hlam hconv hs hmin
    μSnap θ θSnap
  have hmul1 : 2 * η * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ⟫ :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  have hmul_cs : 2 * η * (-⟪θ - θStar, ppiBias n gradG μSnap θSnap⟫) ≤
      2 * η * (‖θ - θStar‖ * ‖ppiBias n gradG μSnap θSnap‖) :=
    mul_le_mul_of_nonneg_left hcs (by linarith)
  have hmul2 := mul_le_mul_of_nonneg_left hv (sq_nonneg η)
  linarith

/-- Sharper single-iteration descent inequality (`\label{eq:one_step_descent}`, Appendix B
Step 3) under $\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$ and $\eta \le \frac{1}{4\lambda}$. -/
theorem ppiSvrgPlus_one_step_descent {n : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) {lam η : ℝ} {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E}
    (π : Fin n → Z) {θStar : E} (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hη_le : 4 * lam * η ≤ 1)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i)
    (μSnap θ θSnap : E) :
    η * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      ‖θ - θStar‖ ^ 2 -
        empScalarMean (fun i ↦ ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2) +
        4 * lam * η ^ 2 * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        2 * η ^ 2 * empVar (fun i ↦ gradEll i θStar - gradG i θStar) +
        2 * η ^ 2 * ‖ppiBias n gradG μSnap θSnap‖ ^ 2 +
        2 * η * ‖θ - θStar‖ * ‖ppiBias n gradG μSnap θSnap‖ := by
  rw [empScalarMean_norm_ppiSvrgStep_sub_sq_eq_with_bias hn gradEll gradG μSnap η θStar θ θSnap,
    inner_add_right]
  have hLconv := convexOn_empiricalLoss hconv
  have hLsmooth := hasLipschitzGrad_empiricalLoss hlam hs
  have hsupp := hLconv.add_inner_le_of_hasFDerivAt (hLsmooth.hasFDerivAt θ) θStar
  have hinner : empiricalLoss n ell θ - empiricalLoss n ell θStar ≤
      ⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
    have hrev : ⟪empiricalGrad n gradEll θ, θStar - θ⟫ =
        -⟪θ - θStar, empiricalGrad n gradEll θ⟫ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have hcs : -⟪θ - θStar, ppiBias n gradG μSnap θSnap⟫ ≤
      ‖θ - θStar‖ * ‖ppiBias n gradG μSnap θSnap‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hv := empSecondMoment_ppiSvrgDir_le_four_mul_lam_with_bias hn π hlam hconv hs hmin hg
    μSnap θ θSnap
  have hgap_nonneg : 0 ≤ empiricalLoss n ell θ - empiricalLoss n ell θStar :=
    sub_nonneg.2 (hmin (mem_univ θ))
  have hcoeff : η * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      (2 * η - 4 * lam * η ^ 2) * (empiricalLoss n ell θ - empiricalLoss n ell θStar) := by
    have h1 : η ≤ 2 * η - 4 * lam * η ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hη_le hη
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 hgap_nonneg
  have hmul1 : 2 * η * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
      2 * η * ⟪θ - θStar, empiricalGrad n gradEll θ⟫ :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  have hmul_cs : 2 * η * (-⟪θ - θStar, ppiBias n gradG μSnap θSnap⟫) ≤
      2 * η * (‖θ - θStar‖ * ‖ppiBias n gradG μSnap θSnap‖) :=
    mul_le_mul_of_nonneg_left hcs (by linarith)
  have hmul2 := mul_le_mul_of_nonneg_left hv (sq_nonneg η)
  linarith

end SingleStepDescent

/-! ### General epoch-doubling telescoping (Appendix B Steps 4–5) -/

section EpochDoublingTelescoping

/-- General epoch-doubling telescoping LHS identity for arbitrary step coefficients `a, b : ℝ`:
$\sum_{k=0}^{S-1} (a m_{k+1} e_{k+1} - b m_{k+1} e_k) =
a m_S e_S + \sum_{k=0}^{S-2} (a - 2b) m_{k+1} e_{k+1} - b m_1 e_0$. -/
theorem ppiSvrgPlus_doubling_lhs_eq_general (m₀ : ℕ) (a b : ℝ) (e : ℕ → ℝ) {S : ℕ} (hS : 0 < S) :
    ∑ k ∈ range S,
        (a * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e (k + 1) -
          b * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e k) =
      a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) * e S +
        (∑ k ∈ range (S - 1),
          (a - 2 * b) * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e (k + 1)) -
        b * (ppiSvrgPlusEpochLen m₀ 0 : ℝ) * e 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  induction K with
  | zero =>
    simp only [range_one, sum_singleton]
    ring
  | succ K ih =>
    have ihK := ih (Nat.succ_pos K)
    rw [sum_range_succ, ihK]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    rw [sum_range_succ (fun k ↦ (a - 2 * b) * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e (k + 1)) K,
      cast_ppiSvrgPlusEpochLen_succ m₀ K]
    ring

private lemma sum_range_sub_succ (d : ℕ → ℝ) (S : ℕ) :
    ∑ k ∈ range S, (d k - d (k + 1)) = d 0 - d S := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [sum_range_succ, ih]
    ring

/-- General multi-epoch doubling telescoping bound: if $a > 0$, $2 b \le a$, $d_0 \ge 0$,
$d_S \ge 0$, $c \ge 0$, $e_{k+1} \ge 0$, and for every $k < S$,
$a m_{k+1} e_{k+1} \le d_k - d_{k+1} + b m_{k+1} e_k + m_{k+1} c$,
then
$e_S \le \frac{d_0}{a m_S} + \frac{b}{a \cdot 2^{S-1}} e_0 + \frac{T}{m_S}\frac{c}{a} \le
\frac{2 d_0}{a T} + \frac{b}{a \cdot 2^{S-1}} e_0 + \frac{2 c}{a}$. -/
theorem ppiSvrgPlus_telescoping_bound_general {m₀ S : ℕ} (hm₀ : 0 < m₀) (hS : 0 < S)
    {a b c : ℝ} {e d : ℕ → ℝ} (ha : 0 < a) (hab : 2 * b ≤ a) (hd0 : 0 ≤ d 0) (hc : 0 ≤ c)
    (he_nonneg : ∀ k : ℕ, 0 ≤ e (k + 1)) (hd_nonneg : 0 ≤ d S)
    (hepoch : ∀ k < S,
      a * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e (k + 1) ≤
        d k - d (k + 1) + b * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e k +
          (ppiSvrgPlusEpochLen m₀ k : ℝ) * c) :
    e S ≤ d 0 / (a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) +
        (b / a) / (2 : ℝ) ^ (S - 1) * e 0 +
        (ppiSvrgPlusTotalIter m₀ S : ℝ) / (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) * (c / a) ∧
      e S ≤ 2 * d 0 / (a * (ppiSvrgPlusTotalIter m₀ S : ℝ)) +
        (b / a) / (2 : ℝ) ^ (S - 1) * e 0 +
        2 * (c / a) := by
  have hsum_le : ∑ k ∈ range S,
      (a * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e (k + 1) -
        b * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e k) ≤
      ∑ k ∈ range S, (d k - d (k + 1) + (ppiSvrgPlusEpochLen m₀ k : ℝ) * c) :=
    sum_le_sum fun k hk ↦ by linarith [hepoch k (mem_range.1 hk)]
  have hrhs : ∑ k ∈ range S, (d k - d (k + 1) + (ppiSvrgPlusEpochLen m₀ k : ℝ) * c) =
      d 0 - d S + c * (ppiSvrgPlusTotalIter m₀ S : ℝ) := by
    rw [sum_add_distrib, sum_range_sub_succ d S, ppiSvrgPlusTotalIter_def, Nat.cast_sum, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  have hmid_nonneg : 0 ≤ ∑ k ∈ range (S - 1),
      (a - 2 * b) * (ppiSvrgPlusEpochLen m₀ k : ℝ) * e (k + 1) := by
    refine sum_nonneg fun k _ ↦ ?_
    have h1 : 0 ≤ a - 2 * b := by linarith
    have h2 : (0 : ℝ) ≤ ppiSvrgPlusEpochLen m₀ k := Nat.cast_nonneg _
    have h3 : 0 ≤ e (k + 1) := he_nonneg k
    positivity
  rw [ppiSvrgPlus_doubling_lhs_eq_general m₀ a b e hS, hrhs] at hsum_le
  have hraw : a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) * e S ≤
      d 0 + b * (ppiSvrgPlusEpochLen m₀ 0 : ℝ) * e 0 +
        c * (ppiSvrgPlusTotalIter m₀ S : ℝ) := by linarith
  have hmS_pos : (0 : ℝ) < (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) :=
    Nat.cast_pos.2 (ppiSvrgPlusEpochLen_pos hm₀ (S - 1))
  have hamS_pos : 0 < a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) := mul_pos ha hmS_pos
  have h1 : e S ≤ d 0 / (a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) +
      (b / a) / (2 : ℝ) ^ (S - 1) * e 0 +
      (ppiSvrgPlusTotalIter m₀ S : ℝ) / (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) * (c / a) := by
    have hdiv := (div_le_div_iff_of_pos_right hamS_pos).2 hraw
    rw [mul_div_cancel_left₀ (e S) hamS_pos.ne'] at hdiv
    have hratio := ppiSvrgPlusEpochLen_zero_div_last_eq hm₀ S
    have hrew : (d 0 + b * (ppiSvrgPlusEpochLen m₀ 0 : ℝ) * e 0 +
          c * (ppiSvrgPlusTotalIter m₀ S : ℝ)) /
        (a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) =
        d 0 / (a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) +
          (b / a) * ((ppiSvrgPlusEpochLen m₀ 0 : ℝ) /
            (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) * e 0 +
          (ppiSvrgPlusTotalIter m₀ S : ℝ) / (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) * (c / a) := by
      have ha0 : a ≠ 0 := ha.ne'
      have hmS0 : (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) ≠ 0 := hmS_pos.ne'
      field_simp [ha0, hmS0]
    rw [hrew, hratio, mul_one_div] at hdiv
    exact hdiv
  refine ⟨h1, ?_⟩
  have hinv := (inv_ppiSvrgPlusEpochLen_last_lt_two_div_totalIter hm₀ hS).le
  have hrat := (ppiSvrgPlusTotalIter_div_last_lt_two hm₀ hS).le
  have hterm1 : d 0 / (a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) ≤
      2 * d 0 / (a * (ppiSvrgPlusTotalIter m₀ S : ℝ)) := by
    have hrew1 : d 0 / (a * (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ)) =
        (d 0 / a) * ((ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ))⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv]
    have hrew2 : 2 * d 0 / (a * (ppiSvrgPlusTotalIter m₀ S : ℝ)) =
        (d 0 / a) * (2 / (ppiSvrgPlusTotalIter m₀ S : ℝ)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hinv (div_nonneg hd0 ha.le)
  have hterm3 : (ppiSvrgPlusTotalIter m₀ S : ℝ) / (ppiSvrgPlusEpochLen m₀ (S - 1) : ℝ) * (c / a) ≤
      2 * (c / a) :=
    mul_le_mul_of_nonneg_right hrat (div_nonneg hc ha.le)
  linarith

end EpochDoublingTelescoping

/-! ### Unconstrained Algorithm 2 multi-epoch rollout and unbiased $O(1/T)$ convergence -/

section UnconstrainedRollout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sample history of inner-loop uniform index draws across `s` outer epochs of Algorithm 2
(`PPI-SVRG++`) with initial epoch length `m₀` and labeled sample size `n`. -/
@[expose] def PpiSvrgPlusHist (n m₀ : ℕ) : ℕ → Type
  | 0 => PUnit
  | s + 1 => PpiSvrgPlusHist n m₀ s × (Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n)

/-- `Fintype` instance on `PpiSvrgPlusHist n m₀ s`. -/
instance instFintypePpiSvrgPlusHist (n m₀ : ℕ) : ∀ s : ℕ, Fintype (PpiSvrgPlusHist n m₀ s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | s + 1 =>
    @instFintypeProd (PpiSvrgPlusHist n m₀ s) (Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n)
      (instFintypePpiSvrgPlusHist n m₀ s) inferInstance

/-- `Nonempty` instance on `PpiSvrgPlusHist n m₀ s` whenever `0 < n`. -/
theorem nonempty_ppiSvrgPlusHist {n : ℕ} (hn : 0 < n) (m₀ : ℕ) :
    ∀ s : ℕ, Nonempty (PpiSvrgPlusHist n m₀ s)
  | 0 => ⟨PUnit.unit⟩
  | s + 1 =>
    let ⟨H⟩ := nonempty_ppiSvrgPlusHist hn m₀ s
    ⟨(H, fun _ ↦ ⟨0, hn⟩)⟩

/-- Cardinality of `PpiSvrgPlusHist n m₀ s` is positive whenever `0 < n`. -/
theorem card_ppiSvrgPlusHist_pos {n : ℕ} (hn : 0 < n) (m₀ s : ℕ) :
    0 < Fintype.card (PpiSvrgPlusHist n m₀ s) :=
  @Fintype.card_pos (PpiSvrgPlusHist n m₀ s) _ (nonempty_ppiSvrgPlusHist hn m₀ s)

/-- Uniform expectation over the `s`-epoch sample space `PpiSvrgPlusHist n m₀ s`. -/
def ppiSvrgPlusHistMean (n m₀ s : ℕ) (f : PpiSvrgPlusHist n m₀ s → ℝ) : ℝ :=
  (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ * ∑ H : PpiSvrgPlusHist n m₀ s, f H

/-- Defining formula for `ppiSvrgPlusHistMean`. -/
theorem ppiSvrgPlusHistMean_def (n m₀ s : ℕ) (f : PpiSvrgPlusHist n m₀ s → ℝ) :
    ppiSvrgPlusHistMean n m₀ s f =
      (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ * ∑ H : PpiSvrgPlusHist n m₀ s, f H := by rfl

/-- Product-average factorization over `PpiSvrgPlusHist n m₀ (s + 1)`. -/
theorem ppiSvrgPlusHistMean_succ (n m₀ s : ℕ)
    (f : PpiSvrgPlusHist n m₀ (s + 1) → ℝ) :
    ppiSvrgPlusHistMean n m₀ (s + 1) f =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        ((n : ℝ) ^ ppiSvrgPlusEpochLen m₀ s)⁻¹ *
          ∑ ω : Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n, f (H, ω)) := by
  let g : PpiSvrgPlusHist n m₀ s × (Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n) → ℝ := f
  change (Fintype.card (PpiSvrgPlusHist n m₀ s ×
      (Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n)) : ℝ)⁻¹ *
      ∑ p : PpiSvrgPlusHist n m₀ s × (Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n), g p =
    (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ *
      ∑ H : PpiSvrgPlusHist n m₀ s,
        ((n : ℝ) ^ ppiSvrgPlusEpochLen m₀ s)⁻¹ *
          ∑ ω : Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n, g (H, ω)
  rw [Fintype.card_prod, Fintype.card_pi, prod_const, card_fin, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, mul_inv, Fintype.sum_prod_type, ← mul_sum, ← mul_assoc]

/-- State $(\theta_0^{s+1}(H), \tilde\theta_s(H)) \in E \times E$ of unconstrained Algorithm 2
(`PPI-SVRG++`) after `s` outer epochs on history
`H : PpiSvrgPlusHist n m₀ s`. -/
def ppiSvrgPlusState (n m₀ : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (θ₀ : E) : ∀ s : ℕ, PpiSvrgPlusHist n m₀ s → E × E
  | 0, _ => (θ₀, θ₀)
  | s + 1, (H, ω) =>
    let st := ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H
    let m := ppiSvrgPlusEpochLen m₀ s
    (ppiSvrgPlusNextStart n m gradEll gradG (μSnapFn st.2) η st.1 st.2 ω,
     ppiSvrgPlusSnap n m gradEll gradG (μSnapFn st.2) η st.1 st.2 ω)

/-- At `s = 0`, `ppiSvrgPlusState` is `(θ₀, θ₀)`. -/
@[simp, grind =]
theorem ppiSvrgPlusState_zero (n m₀ : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (θ₀ : E) (H : PpiSvrgPlusHist n m₀ 0) :
    ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ 0 H = (θ₀, θ₀) := by rfl

/-- Step equation for `ppiSvrgPlusState` at `s + 1`. -/
@[simp, grind =]
theorem ppiSvrgPlusState_succ (n m₀ : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (θ₀ : E) (s : ℕ) (H : PpiSvrgPlusHist n m₀ s)
    (ω : Fin (ppiSvrgPlusEpochLen m₀ s) → Fin n) :
    ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ (s + 1) (H, ω) =
      let st := ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H
      let m := ppiSvrgPlusEpochLen m₀ s
      (ppiSvrgPlusNextStart n m gradEll gradG (μSnapFn st.2) η st.1 st.2 ω,
       ppiSvrgPlusSnap n m gradEll gradG (μSnapFn st.2) η st.1 st.2 ω) := by rfl

/-- Expected squared distance $\mathbb{E}[\|\theta_0^{s+1} - \theta_\star\|_2^2]$ at the boundary
of epoch `s` in unconstrained Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusExpDistSq (n m₀ : ℕ) (gradEll gradG : Fin n → E → E) (μSnapFn : E → E)
    (η : ℝ) (θStar θ₀ : E) (s : ℕ) : ℝ :=
  ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
    ‖(ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1 - θStar‖ ^ 2)

/-- Expected snapshot suboptimality gap $\mathbb{E}[\hat{L}_n(\tilde\theta_s) -
\hat{L}_n(\theta_\star)]$ after `s` outer epochs of unconstrained Algorithm 2 (`PPI-SVRG++`). -/
def ppiSvrgPlusExpGap (n m₀ : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) (s : ℕ) : ℝ :=
  ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
    empiricalLoss n ell (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2 -
      empiricalLoss n ell θStar)

/-- Defining formula for `ppiSvrgPlusExpGap`. -/
theorem ppiSvrgPlusExpGap_def (n m₀ : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) (s : ℕ) :
    ppiSvrgPlusExpGap n m₀ ell gradEll gradG μSnapFn η θStar θ₀ s =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        empiricalLoss n ell (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2 -
          empiricalLoss n ell θStar) := by rfl

/-- At `s = 0`, `ppiSvrgPlusExpDistSq` equals `‖θ₀ - θStar‖ ^ 2`. -/
@[simp, grind =]
theorem ppiSvrgPlusExpDistSq_zero (n m₀ : ℕ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) :
    ppiSvrgPlusExpDistSq n m₀ gradEll gradG μSnapFn η θStar θ₀ 0 = ‖θ₀ - θStar‖ ^ 2 := by
  change (Fintype.card PUnit : ℝ)⁻¹ * ∑ _ : PUnit, ‖θ₀ - θStar‖ ^ 2 = ‖θ₀ - θStar‖ ^ 2
  simp

/-- At `s = 0`, `ppiSvrgPlusExpGap` equals `empiricalLoss n ell θ₀ - empiricalLoss n ell θStar`. -/
@[simp, grind =]
theorem ppiSvrgPlusExpGap_zero (n m₀ : ℕ) (ell : Fin n → E → ℝ)
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) :
    ppiSvrgPlusExpGap n m₀ ell gradEll gradG μSnapFn η θStar θ₀ 0 =
      empiricalLoss n ell θ₀ - empiricalLoss n ell θStar := by
  change (Fintype.card PUnit : ℝ)⁻¹ *
      ∑ _ : PUnit, (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) =
    empiricalLoss n ell θ₀ - empiricalLoss n ell θStar
  simp

/-- `ppiSvrgPlusExpDistSq` is always nonnegative. -/
theorem ppiSvrgPlusExpDistSq_nonneg (n m₀ : ℕ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) (s : ℕ) :
    0 ≤ ppiSvrgPlusExpDistSq n m₀ gradEll gradG μSnapFn η θStar θ₀ s := by
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (PpiSvrgPlusHist n m₀ s))))
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `θStar` is a global minimizer of `empiricalLoss n ell`, `ppiSvrgPlusExpGap` is
nonnegative at every epoch `s`. -/
theorem ppiSvrgPlusExpGap_nonneg (n m₀ : ℕ) {ell : Fin n → E → ℝ}
    (gradEll gradG : Fin n → E → E) (μSnapFn : E → E) (η : ℝ) {θStar : E} (θ₀ : E)
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (s : ℕ) :
    0 ≤ ppiSvrgPlusExpGap n m₀ ell gradEll gradG μSnapFn η θStar θ₀ s := by
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (PpiSvrgPlusHist n m₀ s))))
    (sum_nonneg fun _ _ ↦ sub_nonneg.2 (hmin (mem_univ _)))

private lemma ppiSvrgPlus_one_epoch_descent_aux {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {a b c η : ℝ} {ell : Fin n → E → ℝ} (gradEll gradG : Fin n → E → E)
    (μSnap : E) (θStar θInit θSnap : E) (ha : 0 ≤ a)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hstep : ∀ θ : E,
      a * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
        ‖θ - θStar‖ ^ 2 -
          empScalarMean (fun i ↦ ‖ppiSvrgStep n gradEll gradG μSnap η θ θSnap i - θStar‖ ^ 2) +
          b * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) + c) :
    a * (m : ℝ) * ppiSvrgPlusAvgSnapGap n m ell gradEll gradG μSnap η θStar θInit θSnap ≤
      ‖θInit - θStar‖ ^ 2 -
        ppiSvrgEpochTermDistSq n m gradEll gradG μSnap η θStar θInit θSnap +
        b * (m : ℝ) * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) +
        (m : ℝ) * c := by
  have htel := ppiSvrgEpochTermDistSq_add_mul_sumGap_le hn m ell gradEll gradG μSnap η a
    (b * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) + c)
    θStar θInit θSnap (fun θ ↦ by linarith [hstep θ])
  have hjensen := mul_ppiSvrgPlusAvgSnapGap_le_sumGap hm gradEll gradG μSnap η θStar θInit θSnap
    hconv
  have hmul := mul_le_mul_of_nonneg_left hjensen ha
  linarith

private lemma ppiSvrgPlusExpGap_succ_le_aux {n m₀ : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀)
    {a b c η : ℝ} {ell : Fin n → E → ℝ} (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (θStar θ₀ : E) (ha : 0 ≤ a)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hstep : ∀ θ θSnap : E,
      a * (empiricalLoss n ell θ - empiricalLoss n ell θStar) ≤
        ‖θ - θStar‖ ^ 2 -
          empScalarMean (fun i ↦
            ‖ppiSvrgStep n gradEll gradG (μSnapFn θSnap) η θ θSnap i - θStar‖ ^ 2) +
          b * (empiricalLoss n ell θSnap - empiricalLoss n ell θStar) + c)
    (s : ℕ) :
    a * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
        ppiSvrgPlusExpGap n m₀ ell gradEll gradG μSnapFn η θStar θ₀ (s + 1) ≤
      ppiSvrgPlusExpDistSq n m₀ gradEll gradG μSnapFn η θStar θ₀ s -
        ppiSvrgPlusExpDistSq n m₀ gradEll gradG μSnapFn η θStar θ₀ (s + 1) +
        b * (ppiSvrgPlusEpochLen m₀ s : ℝ) *
          ppiSvrgPlusExpGap n m₀ ell gradEll gradG μSnapFn η θStar θ₀ s +
        (ppiSvrgPlusEpochLen m₀ s : ℝ) * c := by
  let m := ppiSvrgPlusEpochLen m₀ s
  have hm : 0 < m := ppiSvrgPlusEpochLen_pos hm₀ s
  have hcard_pos : (0 : ℝ) < Fintype.card (PpiSvrgPlusHist n m₀ s) :=
    Nat.cast_pos.2 (card_ppiSvrgPlusHist_pos hn m₀ s)
  have hgap_succ : ppiSvrgPlusExpGap n m₀ ell gradEll gradG μSnapFn η θStar θ₀ (s + 1) =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        ppiSvrgPlusAvgSnapGap n m ell gradEll gradG
          (μSnapFn (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) η θStar
          (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1
          (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) := by
    rw [ppiSvrgPlusExpGap_def, ppiSvrgPlusHistMean_succ]
    rfl
  have hdist_succ : ppiSvrgPlusExpDistSq n m₀ gradEll gradG μSnapFn η θStar θ₀ (s + 1) =
      ppiSvrgPlusHistMean n m₀ s (fun H : PpiSvrgPlusHist n m₀ s ↦
        ppiSvrgEpochTermDistSq n m gradEll gradG
          (μSnapFn (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) η θStar
          (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1
          (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) := by
    rw [ppiSvrgPlusExpDistSq, ppiSvrgPlusHistMean_succ]
    simp only [ppiSvrgPlusState_succ, ppiSvrgPlusNextStart_def, ppiSvrgEpochTermDistSq_def, m]
  have hpt : ∀ H : PpiSvrgPlusHist n m₀ s,
      a * (m : ℝ) * ppiSvrgPlusAvgSnapGap n m ell gradEll gradG
          (μSnapFn (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) η θStar
          (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1
          (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2 ≤
        ‖(ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1 - θStar‖ ^ 2 -
          ppiSvrgEpochTermDistSq n m gradEll gradG
            (μSnapFn (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) η θStar
            (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1
            (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2 +
          b * (m : ℝ) *
            (empiricalLoss n ell (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2 -
              empiricalLoss n ell θStar) +
          (m : ℝ) * c := fun H ↦
    ppiSvrgPlus_one_epoch_descent_aux hn hm gradEll gradG
      (μSnapFn (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2) θStar
      (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).1
      (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2 ha hconv
      (fun θ ↦ hstep θ (ppiSvrgPlusState n m₀ gradEll gradG μSnapFn η θ₀ s H).2)
  have hsum := sum_le_sum fun H (_ : H ∈ (univ : Finset (PpiSvrgPlusHist n m₀ s))) ↦ hpt H
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)
  rw [hgap_succ, hdist_succ, ppiSvrgPlusExpDistSq, ppiSvrgPlusExpGap]
  simp only [ppiSvrgPlusHistMean, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at hmul ⊢
  have hconst : (Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ)⁻¹ *
      ((Fintype.card (PpiSvrgPlusHist n m₀ s) : ℝ) * ((m : ℝ) * c)) = (m : ℝ) * c := by
    rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  linarith

/-- Unconstrained Theorem 5.5 for Algorithm 2 (`PPI-SVRG++`) with unbiased snapshot anchor
$\tilde\mu_{s-1} = \nabla \hat{L}_n^g(\tilde\theta_{s-1})$ ($\epsilon_{\mathrm{bias}} = 0$) and
arbitrary auxiliary gradients `gradG` (without requiring $\nabla g = \mathbb{E}[\nabla \ell \mid
X, F]$): for $0 < \eta \le \frac{1}{10\lambda}$ and
$\sup_\theta \mathbb{E}_i[\|\nabla \ell_i(\theta) - \nabla g_i(\theta)\|_2^2] \le
\sigma_{\mathrm{PPI}}^2$,
$\mathbb{E}[\hat{L}_n(\tilde\theta_S) - \hat{L}_n(\theta_\star)] \le
\frac{2\|\theta_0 - \theta_\star\|_2^2}{\eta T} +
\frac{8\lambda\eta}{2^{S-1}}(\hat{L}_n(\theta_0) - \hat{L}_n(\theta_\star)) +
8\eta \sigma_{\mathrm{PPI}}^2$. -/
theorem ppiSvrgPlus_convergence_unbiased_general {n m₀ S : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀)
    (hS : 0 < S) {lam η σSq : ℝ} {ell : Fin n → E → ℝ} {gradEll : Fin n → E → E}
    (gradG : Fin n → E → E) {θStar : E} (θ₀ : E) (hlam : 0 ≤ lam) (hη : 0 < η)
    (hη_le : 10 * lam * η ≤ 1) (hσ_nonneg : 0 ≤ σSq)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hσ : ∀ θ : E, empSecondMoment (fun i ↦ gradEll i θ - gradG i θ) ≤ σSq) :
    ppiSvrgPlusExpGap n m₀ ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀ S ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) +
        8 * lam * η / (2 : ℝ) ^ (S - 1) * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) +
        8 * η * σSq := by
  have ha_ge : η ≤ 2 * η * (1 - 2 * lam * η) := by nlinarith
  have ha_pos : 0 < 2 * η * (1 - 2 * lam * η) := lt_of_lt_of_le hη ha_ge
  have hab : 2 * (8 * lam * η ^ 2) ≤ 2 * η * (1 - 2 * lam * η) := by nlinarith
  have hc_nonneg : 0 ≤ 4 * η ^ 2 * σSq := by positivity
  have htel := (ppiSvrgPlus_telescoping_bound_general hm₀ hS ha_pos hab
    (e := ppiSvrgPlusExpGap n m₀ ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀)
    (d := ppiSvrgPlusExpDistSq n m₀ gradEll gradG (empiricalGrad n gradG) η θStar θ₀)
    (by simp) hc_nonneg
    (fun k ↦ ppiSvrgPlusExpGap_nonneg n m₀ gradEll gradG (empiricalGrad n gradG) η θ₀ hmin (k + 1))
    (ppiSvrgPlusExpDistSq_nonneg n m₀ gradEll gradG (empiricalGrad n gradG) η θStar θ₀ S)
    (fun k _ ↦ ppiSvrgPlusExpGap_succ_le_aux hn hm₀ gradEll gradG (empiricalGrad n gradG)
      θStar θ₀ ha_pos.le hconv (fun θ θSnap ↦ by
        have h1 := ppiSvrgPlus_one_step_descent_general hn gradG hlam hη.le hconv hs hmin
          (empiricalGrad n gradG θSnap) θ θSnap
        rw [ppiBias_self, norm_zero] at h1
        have h2 := mul_le_mul_of_nonneg_left (hσ θSnap) (by positivity : 0 ≤ 4 * η ^ 2)
        linarith) k)).2
  simp only [ppiSvrgPlusExpDistSq_zero, ppiSvrgPlusExpGap_zero] at htel
  have hT_pos : (0 : ℝ) < (ppiSvrgPlusTotalIter m₀ S : ℝ) :=
    Nat.cast_pos.2 (ppiSvrgPlusTotalIter_pos hm₀ hS)
  have hterm1 : 2 * ‖θ₀ - θStar‖ ^ 2 / (2 * η * (1 - 2 * lam * η) *
        (ppiSvrgPlusTotalIter m₀ S : ℝ)) ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hη hT_pos)
      (mul_le_mul_of_nonneg_right ha_ge hT_pos.le)
  have hdiv_le : 8 * lam * η ^ 2 / (2 * η * (1 - 2 * lam * η)) ≤ 8 * lam * η := by
    rw [div_le_iff₀ ha_pos]
    have hmul := mul_le_mul_of_nonneg_left ha_ge (by positivity : 0 ≤ 8 * lam * η)
    linarith
  have hterm2 : (8 * lam * η ^ 2 / (2 * η * (1 - 2 * lam * η))) / (2 : ℝ) ^ (S - 1) *
        (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) ≤
      8 * lam * η / (2 : ℝ) ^ (S - 1) * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) := by
    have hgap0 : 0 ≤ empiricalLoss n ell θ₀ - empiricalLoss n ell θStar :=
      sub_nonneg.2 (hmin (mem_univ θ₀))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hdiv_le (by positivity)) hgap0
  have hterm3 : 2 * (4 * η ^ 2 * σSq / (2 * η * (1 - 2 * lam * η))) ≤ 8 * η * σSq := by
    have hq : 4 * η ^ 2 * σSq / (2 * η * (1 - 2 * lam * η)) ≤ 4 * η * σSq := by
      rw [div_le_iff₀ ha_pos]
      have hmul := mul_le_mul_of_nonneg_left ha_ge (by positivity : 0 ≤ 4 * η * σSq)
      linarith
    linarith
  linarith

/-- Sharper unconstrained Theorem 5.5 for Algorithm 2 (`PPI-SVRG++`) with unbiased snapshot anchor
$\tilde\mu_{s-1} = \nabla \hat{L}_n^g(\tilde\theta_{s-1})$ ($\epsilon_{\mathrm{bias}} = 0$) and
$\nabla g = \mathbb{E}[\nabla \ell \mid X, F]$: for $0 < \eta \le \frac{1}{8\lambda}$,
$\mathbb{E}[\hat{L}_n(\tilde\theta_S) - \hat{L}_n(\theta_\star)] \le
\frac{2\|\theta_0 - \theta_\star\|_2^2}{\eta T} +
\frac{4\lambda\eta}{2^{S-1}}(\hat{L}_n(\theta_0) - \hat{L}_n(\theta_\star)) +
4\eta \mathbb{E}[\mathrm{Var}(\nabla \ell_{\theta_\star} \mid X, F)]$. -/
theorem ppiSvrgPlus_convergence_unbiased {n m₀ S : ℕ} {Z : Type*} [DecidableEq Z]
    (hn : 0 < n) (hm₀ : 0 < m₀) (hS : 0 < S) {lam η : ℝ}
    {ell : Fin n → E → ℝ} {gradEll gradG : Fin n → E → E} (π : Fin n → Z)
    {θStar : E} (θ₀ : E) (hlam : 0 ≤ lam) (hη : 0 < η) (hη_le : 8 * lam * η ≤ 1)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ell i))
    (hs : ∀ i : Fin n, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i))
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar)
    (hg : ∀ θ i, gradG i θ = condExpFin π (fun j ↦ gradEll j θ) i) :
    ppiSvrgPlusExpGap n m₀ ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀ S ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ)) +
        4 * lam * η / (2 : ℝ) ^ (S - 1) * (empiricalLoss n ell θ₀ - empiricalLoss n ell θStar) +
        4 * η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
  have h4 : 4 * lam * η ≤ 1 := by
    have hlamη : 0 ≤ lam * η := mul_nonneg hlam hη.le
    linarith
  have hvar_eq : empVar (fun i ↦ gradEll i θStar - gradG i θStar) =
      empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
    simpa [← hg θStar] using
      empVar_sub_condExpFin_eq_empScalarMean_condVarFin π (fun i ↦ gradEll i θStar)
  have hc_nonneg : 0 ≤ 2 * η ^ 2 * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
    rw [← hvar_eq]
    exact mul_nonneg (by positivity) (empVar_nonneg _)
  have hab : 2 * (4 * lam * η ^ 2) ≤ η := by nlinarith
  have htel := (ppiSvrgPlus_telescoping_bound_general hm₀ hS hη hab
    (e := ppiSvrgPlusExpGap n m₀ ell gradEll gradG (empiricalGrad n gradG) η θStar θ₀)
    (d := ppiSvrgPlusExpDistSq n m₀ gradEll gradG (empiricalGrad n gradG) η θStar θ₀)
    (by simp) hc_nonneg
    (fun k ↦ ppiSvrgPlusExpGap_nonneg n m₀ gradEll gradG (empiricalGrad n gradG) η θ₀ hmin (k + 1))
    (ppiSvrgPlusExpDistSq_nonneg n m₀ gradEll gradG (empiricalGrad n gradG) η θStar θ₀ S)
    (fun k _ ↦ ppiSvrgPlusExpGap_succ_le_aux hn hm₀ gradEll gradG (empiricalGrad n gradG)
      θStar θ₀ hη.le hconv (fun θ θSnap ↦ by
        have h1 := ppiSvrgPlus_one_step_descent hn π hlam hη.le h4 hconv hs hmin hg
          (empiricalGrad n gradG θSnap) θ θSnap
        rw [ppiBias_self, norm_zero, hvar_eq] at h1
        linarith) k)).2
  simp only [ppiSvrgPlusExpDistSq_zero, ppiSvrgPlusExpGap_zero] at htel
  have hη0 : η ≠ 0 := hη.ne'
  have hmid : 4 * lam * η ^ 2 / η = 4 * lam * η := by field_simp [hη0]
  have htail : 2 * (2 * η ^ 2 * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) / η) =
      4 * η * empScalarMean (condVarFin π (fun i ↦ gradEll i θStar)) := by
    field_simp [hη0]
    ring
  rw [hmid, htail] at htel
  exact htel

/-- Non-vacuity witness for unconstrained unbiased Theorem 5.5
(`ppiSvrgPlus_convergence_unbiased`) on a concrete 2-sample smooth convex quadratic problem on
`ℝ` with epoch doubling $m_0 = 2$ and $\eta = \frac{1}{10}$. -/
theorem exists_ppiSvrgPlus_generalConvex_witness :
    ∃ (ell : Fin 2 → ℝ → ℝ) (gradEll : Fin 2 → ℝ → ℝ) (θStar : ℝ),
      (∀ i : Fin 2, ConvexOn ℝ univ (ell i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ell i) (gradEll i)) ∧
      IsMinOn (empiricalLoss 2 ell) univ θStar ∧
      gradEll 0 θStar ≠ gradEll 1 θStar ∧
      (∀ (θ₀ : ℝ) (S : ℕ), 0 < S →
        ppiSvrgPlusExpGap 2 2 ell gradEll gradEll (empiricalGrad 2 gradEll) (1 / 10 : ℝ)
            θStar θ₀ S ≤
          2 * ‖θ₀ - θStar‖ ^ 2 / ((1 / 10 : ℝ) * (ppiSvrgPlusTotalIter 2 S : ℝ)) +
            4 * (1 : ℝ) * (1 / 10 : ℝ) / (2 : ℝ) ^ (S - 1) *
              (empiricalLoss 2 ell θ₀ - empiricalLoss 2 ell θStar)) := by
  let y : Fin 2 → ℝ := ![1, -1]
  let ell' : Fin 2 → ℝ → ℝ := fun i θ ↦ (1 / 2 : ℝ) * (θ - y i) ^ 2
  let gradEll' : Fin 2 → ℝ → ℝ := fun i θ ↦ θ - y i
  have hconv' : ∀ i : Fin 2, ConvexOn ℝ univ (ell' i) := fun i ↦ by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    simp only [ell', smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hnonneg : 0 ≤ a * (1 - a) * (x - z) ^ 2 := by positivity
    linarith
  have hs' : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ell' i) (gradEll' i) := fun i ↦ by
    refine ⟨zero_le_one, fun θ ↦ ?_, fun x z ↦ ?_⟩
    · have hd1 : HasFDerivAt (fun t : ℝ ↦ t - y i) (ContinuousLinearMap.id ℝ ℝ) θ :=
        (hasFDerivAt_id θ).sub_const (y i)
      have hd2 := (hd1.fun_mul hd1).const_mul (1 / 2 : ℝ)
      have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y i) * (t - y i))) = ell' i := by
        ext t; dsimp [ell']; ring
      have hlin : (1 / 2 : ℝ) • ((θ - y i) • ContinuousLinearMap.id ℝ ℝ +
          (θ - y i) • ContinuousLinearMap.id ℝ ℝ) = innerSL ℝ (gradEll' i θ) := by
        ext; simp [gradEll', innerSL_apply_apply]; ring
      rw [hfun, hlin] at hd2
      exact hd2
    · simp only [gradEll', sub_sub_sub_cancel_right, one_mul, le_refl]
  have hmin' : IsMinOn (empiricalLoss 2 ell') univ (0 : ℝ) := fun θ _ ↦ by
    change empiricalLoss 2 ell' 0 ≤ empiricalLoss 2 ell' θ
    have hEq : ∀ t : ℝ, empiricalLoss 2 ell' t = (1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) := fun t ↦ by
      simp only [empiricalLoss_def, ell', Fin.sum_univ_two, y, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hEq 0, hEq θ]
    nlinarith [sq_nonneg θ]
  refine ⟨ell', gradEll', 0, hconv', hs', hmin', by norm_num [gradEll', y], fun θ₀ S hS ↦ ?_⟩
  have hg : ∀ θ (i : Fin 2), gradEll' i θ = condExpFin id (fun j ↦ gradEll' j θ) i := fun θ i ↦
    (condExpFin_eq_self_of_const_on_fibers id (fun j ↦ gradEll' j θ)
      (fun _ _ h ↦ congrArg (fun j ↦ gradEll' j θ) h) i).symm
  have hvar0 : empScalarMean (condVarFin id (fun i ↦ gradEll' i 0)) = 0 :=
    empScalarMean_condVarFin_eq_zero_of_const_on_fibers id (fun i ↦ gradEll' i 0)
      (fun _ _ h ↦ congrArg (fun j ↦ gradEll' j 0) h)
  have hbound := ppiSvrgPlus_convergence_unbiased (n := 2) (m₀ := 2) (S := S)
    (lam := 1) (η := 1 / 10) (by decide) (by decide) hS id θ₀
    (by norm_num) (by norm_num) (by norm_num) hconv' hs' hmin' hg
  rw [hvar0, mul_zero, add_zero] at hbound
  exact hbound

end UnconstrainedRollout

end Papers.arxiv_2601_21470
