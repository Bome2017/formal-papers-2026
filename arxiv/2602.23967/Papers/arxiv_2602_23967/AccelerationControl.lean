module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongpei Li, Yicheng Huang, Huikang Liu,
   Dongdong Ge, Yinyu Ye, "PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP",
   arXiv:2602.23967, https://arxiv.org/abs/2602.23967v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23967.PDHGScheme

/-!
# Reflected Halpern Acceleration, PID Step-Size Control, and Adaptive Inner Tolerance

Reflected Halpern acceleration with Lieder's $O(1/(k+1))$ fixed-point residual rate in the
Chambolle–Pock metric, primal–dual step-size reparameterization with PID weight control, and
monotonic adaptive inner stopping tolerances from Section 3 of Hongpei Li, Yicheng Huang,
Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced Version of PDHCG for Large-Scale
Convex QP* (`arXiv:2602.23967v1`).

## Main declarations

- `Papers.arxiv_2602_23967.pdhcgHalpernUpdate`, `Papers.arxiv_2602_23967.pdhcgHalpernSeq`,
  `Papers.arxiv_2602_23967.pdhcgHalpern_weights_sum`,
  `Papers.arxiv_2602_23967.pdhcgHalpernSeq_eq_of_isFixedPt`,
  `Papers.arxiv_2602_23967.pdhcgHalpernSeq_zero_eq_halpernIter`,
  `Papers.arxiv_2602_23967.not_tendsto_pdhcgHalpernSeq_zero_one_one`,
  `Papers.arxiv_2602_23967.reflectedHalpernSeq`,
  `Papers.arxiv_2602_23967.metricNorm_sub_pdhcgHalpernSeq_zero_pdhgStep_le`,
  `Papers.arxiv_2602_23967.metricNorm_sub_reflectedHalpernIter_pdhgStep_le`.
- `Papers.arxiv_2602_23967.pdhgPrimalStepsize`,
  `Papers.arxiv_2602_23967.pdhgDualStepsize`,
  `Papers.arxiv_2602_23967.pdhgPrimalStepsize_mul_pdhgDualStepsize`,
  `Papers.arxiv_2602_23967.pdhgDualStepsize_div_pdhgPrimalStepsize`,
  `Papers.arxiv_2602_23967.pdhgStepsize_default_mul_norm_sq_lt_one`,
  `Papers.arxiv_2602_23967.pdhgStepsize_default_mul_norm_sq_le_one`,
  `Papers.arxiv_2602_23967.isPositive_chambollePockCLM_default`,
  `Papers.arxiv_2602_23967.primalDualImbalance`,
  `Papers.arxiv_2602_23967.primalDualImbalance_eq_log_add_sub`,
  `Papers.arxiv_2602_23967.primalDualImbalance_eq_zero_iff`,
  `Papers.arxiv_2602_23967.pidControlSignal`, `Papers.arxiv_2602_23967.pidWeightNext`,
  `Papers.arxiv_2602_23967.pidWeightSeq`, `Papers.arxiv_2602_23967.pidWeightNext_pos`,
  `Papers.arxiv_2602_23967.log_pidWeightNext`, `Papers.arxiv_2602_23967.log_pidWeightSeq_succ`.
- `Papers.arxiv_2602_23967.adaptiveInnerTolStep`,
  `Papers.arxiv_2602_23967.adaptiveInnerTolSeq`,
  `Papers.arxiv_2602_23967.adaptiveInnerTolStep_le_prev`,
  `Papers.arxiv_2602_23967.adaptiveInnerTolSeq_antitone`,
  `Papers.arxiv_2602_23967.epsMin_le_adaptiveInnerTolSeq`,
  `Papers.arxiv_2602_23967.exists_fin2_pdhg_diagonal_witness`.

## Source correspondence

Anchored to `text/enhance.tex` (`arXiv:2602.23967v1`, Section 3):

- Section 3.1 Reflected Halpern Scheme, Eq. (6) (lines 5–25): `pdhcgHalpernUpdate`,
  `pdhcgHalpernSeq`, `pdhcgHalpern_weights_sum`, `pdhcgHalpernSeq_eq_of_isFixedPt`,
  `pdhcgHalpernSeq_zero_eq_halpernIter`, `not_tendsto_pdhcgHalpernSeq_zero_one_one`,
  `reflectedHalpernSeq`, `metricNorm_sub_pdhcgHalpernSeq_zero_pdhgStep_le`,
  `metricNorm_sub_reflectedHalpernIter_pdhgStep_le`.
- Section 3.2 Adaptive Primal–Dual Weight, Eqs. (7)–(9) (lines 27–48):
  `pdhgPrimalStepsize`, `pdhgDualStepsize`, `pdhgPrimalStepsize_mul_pdhgDualStepsize`,
  `pdhgDualStepsize_div_pdhgPrimalStepsize`, `pdhgStepsize_default_mul_norm_sq_lt_one`,
  `pdhgStepsize_default_mul_norm_sq_le_one`, `isPositive_chambollePockCLM_default`,
  `primalDualImbalance`, `primalDualImbalance_eq_log_add_sub`, `primalDualImbalance_eq_zero_iff`,
  `pidControlSignal`, `pidWeightNext`, `pidWeightSeq`, `pidWeightNext_pos`, `log_pidWeightNext`,
  `log_pidWeightSeq_succ`.
- Section 3.3 Adaptive Stopping Criterion for Primal Subproblems, Eq. (10) (lines 50–60):
  `adaptiveInnerTolStep`, `adaptiveInnerTolSeq`, `adaptiveInnerTolStep_le_prev`,
  `adaptiveInnerTolSeq_antitone`, `epsMin_le_adaptiveInnerTolSeq`,
  `adaptiveInnerTolStep_eq_epsMin_of_le`, `exists_fin2_pdhg_diagonal_witness`.

## Formalization Notes

- In `text/enhance.tex:10-21` (Section 3.1, Eq. (6)), the displayed update formula reads
  $z^{k+1} = (1+\theta)(\frac{k+1}{k+2}\,\mathrm{PDHG}(z^k) + \frac{1}{k+2} z^0) - \theta z^{k-1}$.
  While `pdhcgHalpernSeq` transcribes this literal display, for $\theta \ne 0$ the $-\theta z^{k-1}$
  term prevents convergence in general (proved in `not_tendsto_pdhcgHalpernSeq_zero_one_one` for
  $T \equiv 0$, $\theta = 1$, $z_0 = 1$, where $|z^{2m}| \ge 1/3$ for all $m$). Accordingly,
  Lieder's $O(1/(k+1))$ fixed-point residual rate is proved for `pdhcgHalpernSeq` at $\theta = 0$
  (`metricNorm_sub_pdhcgHalpernSeq_zero_pdhgStep_le`) and for the standard convergent reflected
  Halpern scheme `reflectedHalpernSeq` / `MonotoneOperator.reflectedHalpernIter` placing the
  reflection inside the $\frac{k+1}{k+2}$ weight
  (`metricNorm_sub_reflectedHalpernIter_pdhgStep_le`).
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_23967

private lemma posSemidef_diagonal_acc {n : Type*} [DecidableEq n] {q : n → ℝ} (hq : ∀ j, 0 ≤ q j) :
    (Matrix.diagonal q).PosSemidef :=
  ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose], fun x ↦ by
    simp only [Finsupp.sum, diagonal_apply, star_trivial]; refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ (h hi).elim)]
    simp only [↓reduceIte]; nlinarith [hq i, sq_nonneg (x i)]⟩

/-! ### 1. Reflected Halpern Scheme and Lieder's $O(1/(k+1))$ Rate -/

section ReflectedHalpern
section HalpernVectorSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Reflected Halpern update step `(1 + θ) • (((k + 1) / (k + 2)) • T zk + (1 / (k + 2)) • z₀) -
θ • zkPrev`. -/
noncomputable def pdhcgHalpernUpdate (T : E → E) (θ : ℝ) (z₀ : E) (k : ℕ) (zk zkPrev : E) : E :=
  (1 + θ) • (((k + 1 : ℝ) / (k + 2 : ℝ)) • T zk + (1 / (k + 2 : ℝ)) • z₀) - θ • zkPrev
theorem pdhcgHalpernUpdate_def (T : E → E) (θ : ℝ) (z₀ : E) (k : ℕ) : pdhcgHalpernUpdate T θ z₀ k =
    fun zk zkPrev ↦ (1 + θ) • (((k + 1 : ℝ) / (k + 2 : ℝ)) • T zk + (1 / (k + 2 : ℝ)) • z₀) -
      θ • zkPrev := by rfl
@[simp, grind =] theorem pdhcgHalpernUpdate_apply (T : E → E) (θ : ℝ) (z₀ : E) (k : ℕ)
    (zk zkPrev : E) : pdhcgHalpernUpdate T θ z₀ k zk zkPrev =
      (1 + θ) • (((k + 1 : ℝ) / (k + 2 : ℝ)) • T zk + (1 / (k + 2 : ℝ)) • z₀) - θ • zkPrev := by rfl
/-- Iterated reflected Halpern sequence anchored at `z₀` with reflection parameter `θ`. -/
noncomputable def pdhcgHalpernSeq (T : E → E) (θ : ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | 1 => (1 + θ) • ((1 / 2 : ℝ) • T z₀ + (1 / 2 : ℝ) • z₀) - θ • z₀
  | k + 2 =>
    pdhcgHalpernUpdate T θ z₀ (k + 1) (pdhcgHalpernSeq T θ z₀ (k + 1)) (pdhcgHalpernSeq T θ z₀ k)
theorem pdhcgHalpernSeq_def (T : E → E) (θ : ℝ) (z₀ : E) : ∀ k : ℕ, pdhcgHalpernSeq T θ z₀ k =
    match k with
    | 0 => z₀
    | 1 => (1 + θ) • ((1 / 2 : ℝ) • T z₀ + (1 / 2 : ℝ) • z₀) - θ • z₀
    | m + 2 => pdhcgHalpernUpdate T θ z₀ (m + 1) (pdhcgHalpernSeq T θ z₀ (m + 1))
        (pdhcgHalpernSeq T θ z₀ m)
  | 0 => by rfl | 1 => by rfl | _ + 2 => by rfl
@[simp, grind =] theorem pdhcgHalpernSeq_zero (T : E → E) (θ : ℝ) (z₀ : E) :
    pdhcgHalpernSeq T θ z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem pdhcgHalpernSeq_one (T : E → E) (θ : ℝ) (z₀ : E) :
    pdhcgHalpernSeq T θ z₀ 1 = (1 + θ) • ((1 / 2 : ℝ) • T z₀ + (1 / 2 : ℝ) • z₀) - θ • z₀ := by rfl
@[simp, grind =] theorem pdhcgHalpernSeq_add_two (T : E → E) (θ : ℝ) (z₀ : E) (k : ℕ) :
    pdhcgHalpernSeq T θ z₀ (k + 2) = pdhcgHalpernUpdate T θ z₀ (k + 1)
      (pdhcgHalpernSeq T θ z₀ (k + 1)) (pdhcgHalpernSeq T θ z₀ k) := by rfl
/-- Initial step `k = 1` of `pdhcgHalpernSeq` equals `pdhcgHalpernUpdate` at `k = 0`, `z^{-1}=z₀`.
-/
theorem pdhcgHalpernSeq_one_eq_update (T : E → E) (θ : ℝ) (z₀ : E) :
    pdhcgHalpernSeq T θ z₀ 1 = pdhcgHalpernUpdate T θ z₀ 0 z₀ z₀ := by
  rw [pdhcgHalpernSeq_one, pdhcgHalpernUpdate_apply]; norm_num
/-- Affine-combination weight sum identity for `pdhcgHalpernUpdate`. -/
theorem pdhcgHalpern_weights_sum (θ : ℝ) (k : ℕ) :
    (1 + θ) * ((k + 1 : ℝ) / (k + 2 : ℝ)) + (1 + θ) * (1 / (k + 2 : ℝ)) - θ = 1 := by
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hk2]; ring
/-- Fixed-point preservation of a single `pdhcgHalpernUpdate` step at a fixed point `z₀` of `T`. -/
theorem pdhcgHalpernUpdate_eq_of_isFixedPt {T : E → E} {z₀ : E} (h : Function.IsFixedPt T z₀)
    (θ : ℝ) (k : ℕ) : pdhcgHalpernUpdate T θ z₀ k z₀ z₀ = z₀ := by
  rw [pdhcgHalpernUpdate_apply, h.eq, smul_add, smul_smul, smul_smul, ← add_smul, ← sub_smul,
    pdhcgHalpern_weights_sum, one_smul]
/-- Stationarity of `pdhcgHalpernSeq T θ z₀` for all `θ` and `k` when `z₀` is a fixed point of `T`.
-/
theorem pdhcgHalpernSeq_eq_of_isFixedPt {T : E → E} {z₀ : E} (h : Function.IsFixedPt T z₀)
    (θ : ℝ) (k : ℕ) : pdhcgHalpernSeq T θ z₀ k = z₀ := by
  suffices ∀ n : ℕ, pdhcgHalpernSeq T θ z₀ n = z₀ ∧ pdhcgHalpernSeq T θ z₀ (n + 1) = z₀ from
    (this k).1
  intro n; induction n with
  | zero => exact ⟨rfl, by rw [pdhcgHalpernSeq_one_eq_update]; exact
      pdhcgHalpernUpdate_eq_of_isFixedPt h θ 0⟩
  | succ n ih => exact ⟨ih.2, by rw [pdhcgHalpernSeq_add_two, ih.1, ih.2]; exact
      pdhcgHalpernUpdate_eq_of_isFixedPt h θ (n + 1)⟩
/-- Specialization at `θ = 0`: `pdhcgHalpernSeq T 0 z₀` equals `MonotoneOperator.halpernIter`. -/
theorem pdhcgHalpernSeq_zero_eq_halpernIter (T : E → E) (z₀ : E) :
    pdhcgHalpernSeq T 0 z₀ = MonotoneOperator.halpernIter T z₀ := by
  funext k
  suffices ∀ n : ℕ, pdhcgHalpernSeq T 0 z₀ n = MonotoneOperator.halpernIter T z₀ n ∧
      pdhcgHalpernSeq T 0 z₀ (n + 1) = MonotoneOperator.halpernIter T z₀ (n + 1) from (this k).1
  intro n; induction n with
  | zero => refine ⟨rfl, by rw [pdhcgHalpernSeq_one, MonotoneOperator.halpernIter_succ,
      MonotoneOperator.halpernIter_zero]; norm_num⟩
  | succ n ih => refine ⟨ih.2, by rw [pdhcgHalpernSeq_add_two, pdhcgHalpernUpdate_apply, ih.2,
      MonotoneOperator.halpernIter_succ]; simp⟩

/-- Standard $\theta$-reflected Halpern sequence placing the reflection inside the `(k+1)/(k+2)`
weight: `z^{k+1} = ((k+1)/(k+2)) • ((1 + θ) • T z^k - θ • z^k) + (1/(k+2)) • z₀`. -/
noncomputable def reflectedHalpernSeq (T : E → E) (θ : ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
    ((k + 1 : ℝ) / (k + 2 : ℝ)) •
        ((1 + θ) • T (reflectedHalpernSeq T θ z₀ k) - θ • reflectedHalpernSeq T θ z₀ k) +
      (1 / (k + 2 : ℝ)) • z₀
theorem reflectedHalpernSeq_def (T : E → E) (θ : ℝ) (z₀ : E) :
    ∀ k : ℕ, reflectedHalpernSeq T θ z₀ k =
      match k with
      | 0 => z₀
      | m + 1 =>
        ((m + 1 : ℝ) / (m + 2 : ℝ)) •
            ((1 + θ) • T (reflectedHalpernSeq T θ z₀ m) - θ • reflectedHalpernSeq T θ z₀ m) +
          (1 / (m + 2 : ℝ)) • z₀
  | 0 => by rfl | _ + 1 => by rfl
@[simp, grind =] theorem reflectedHalpernSeq_zero (T : E → E) (θ : ℝ) (z₀ : E) :
    reflectedHalpernSeq T θ z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem reflectedHalpernSeq_succ (T : E → E) (θ : ℝ) (z₀ : E) (k : ℕ) :
    reflectedHalpernSeq T θ z₀ (k + 1) =
      ((k + 1 : ℝ) / (k + 2 : ℝ)) •
          ((1 + θ) • T (reflectedHalpernSeq T θ z₀ k) - θ • reflectedHalpernSeq T θ z₀ k) +
        (1 / (k + 2 : ℝ)) • z₀ := by rfl
/-- Specialization of `reflectedHalpernSeq` at `θ = 0` to `MonotoneOperator.halpernIter`. -/
theorem reflectedHalpernSeq_zero_eq_halpernIter (T : E → E) (z₀ : E) :
    reflectedHalpernSeq T 0 z₀ = MonotoneOperator.halpernIter T z₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [reflectedHalpernSeq_succ, MonotoneOperator.halpernIter_succ, ih]; simp
/-- Specialization of `reflectedHalpernSeq` at `θ = 1` to
`MonotoneOperator.reflectedHalpernIter`. -/
theorem reflectedHalpernSeq_one_eq_reflectedHalpernIter (T : E → E) (z₀ : E) :
    reflectedHalpernSeq T 1 z₀ = MonotoneOperator.reflectedHalpernIter T z₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [reflectedHalpernSeq_succ, MonotoneOperator.reflectedHalpernIter_succ, ih]
    norm_num [one_add_one_eq_two]

end HalpernVectorSpace

section HalpernCounterexample

private lemma pdhcgHalpernSeq_zero_one_one_add_two (k : ℕ) :
    pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (k + 2) =
      2 / (k + 3 : ℝ) - pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 k := by
  rw [pdhcgHalpernSeq_add_two, pdhcgHalpernUpdate_apply]
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
  have hcast : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
  rw [hcast]; ring

private lemma pdhcgHalpernSeq_zero_one_one_two :
    pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 2 = -1 / 3 := by
  change pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (0 + 2) = -1 / 3
  rw [pdhcgHalpernSeq_zero_one_one_add_two 0, pdhcgHalpernSeq_zero]; norm_num

private lemma pdhcgHalpernSeq_zero_one_one_four :
    pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 4 = 11 / 15 := by
  change pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 + 2) = 11 / 15
  rw [pdhcgHalpernSeq_zero_one_one_add_two 2, pdhcgHalpernSeq_zero_one_one_two]; norm_num

private lemma pdhcgHalpernSeq_zero_one_one_alt_bounds :
    ∀ j : ℕ,
      (1 / 3 : ℝ) ≤ (-1 : ℝ) ^ (2 * j + 1) *
          pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * j + 1)) ∧
        (-1 : ℝ) ^ (2 * j + 1) *
            pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * j + 1)) ≤
          (-1 : ℝ) ^ (2 * j + 2) *
            pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * j + 2)) := by
  have hstep (m : ℕ) :
      (-1 : ℝ) ^ (m + 1) * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (m + 1)) =
        (-1 : ℝ) ^ m * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * m) +
          (-1 : ℝ) ^ (m + 1) * (2 / (2 * (m : ℝ) + 3)) := by
    change (-1 : ℝ) ^ (m + 1) * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * m + 2) = _
    rw [pdhcgHalpernSeq_zero_one_one_add_two (2 * m)]
    have hcast : ((2 * m : ℕ) : ℝ) + 3 = 2 * (m : ℝ) + 3 := by push_cast; ring
    rw [hcast, pow_succ]; ring
  intro j; induction j with
  | zero =>
    change (1 / 3 : ℝ) ≤ (-1 : ℝ) ^ 1 * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 2 ∧
      (-1 : ℝ) ^ 1 * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 2 ≤
        (-1 : ℝ) ^ 2 * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 4
    rw [pdhcgHalpernSeq_zero_one_one_two, pdhcgHalpernSeq_zero_one_one_four]; norm_num
  | succ j ih =>
    have hpow_even (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpow_odd (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have hback : pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * j + 2)) =
        (-1 : ℝ) ^ (2 * j + 1) * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * j + 1)) +
          2 / (2 * ((2 * j + 1 : ℕ) : ℝ) + 3) := by
      have hs := hstep (2 * j + 1)
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) from by ring, hpow_even] at hs
      rw [show 2 * (j + 1) = 2 * j + 2 from by ring] at hs
      linarith
    have h1 : (-1 : ℝ) ^ (2 * (j + 1) + 1) *
          pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * (j + 1) + 1)) =
        pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * j + 2)) -
          2 / (2 * ((2 * j + 2 : ℕ) : ℝ) + 3) := by
      have hs := hstep (2 * j + 2)
      rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 from by ring, hpow_odd,
        show 2 * j + 2 = 2 * (j + 1) from by ring, hpow_even] at hs
      rw [hpow_odd]
      rw [show 2 * (j + 1) = 2 * j + 2 from by ring,
        show 2 * j + 2 + 1 = 2 * (j + 1) + 1 from by ring] at hs
      linarith
    have h2 : (-1 : ℝ) ^ (2 * (j + 1) + 2) *
          pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * (j + 1) + 2)) =
        (-1 : ℝ) ^ (2 * (j + 1) + 1) *
            pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * (j + 1) + 1)) +
          2 / (2 * ((2 * (j + 1) + 1 : ℕ) : ℝ) + 3) := by
      have hs := hstep (2 * j + 3)
      rw [show 2 * j + 3 + 1 = 2 * (j + 2) from by ring, hpow_even,
        show 2 * (j + 2) = 2 * (j + 1) + 2 from by ring,
        show 2 * j + 3 = 2 * (j + 1) + 1 from by ring] at hs
      rw [show 2 * (j + 1) + 2 = 2 * (j + 2) from by ring, hpow_even,
        show 2 * (j + 2) = 2 * (j + 1) + 2 from by ring]
      linarith
    have hinc1 : (2 : ℝ) / (2 * ((2 * j + 2 : ℕ) : ℝ) + 3) ≤
        2 / (2 * ((2 * j + 1 : ℕ) : ℝ) + 3) := by
      gcongr; linarith
    have h3 : (1 / 3 : ℝ) ≤
        (-1 : ℝ) ^ (2 * (j + 1) + 1) *
          pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * (2 * (j + 1) + 1)) := by
      rw [h1, hback]; linarith [ih.1, hinc1]
    refine ⟨h3, ?_⟩
    rw [h2]
    have hpos : (0 : ℝ) ≤ 2 / (2 * ((2 * (j + 1) + 1 : ℕ) : ℝ) + 3) := by positivity
    linarith

/-- Non-convergence counterexample to the literal Eq. (6) display (`text/enhance.tex:10-21`):
for the zero operator `T := fun _ : ℝ ↦ 0` (which is firmly nonexpansive with unique fixed point
`0`), reflection parameter `θ = 1`, and `z₀ = 1`, every even iterate `2 * m` stays bounded away
from `0` (`1 / 3 ≤ |z (2 * m)|`), so `pdhcgHalpernSeq` fails to converge to `0` and violates
Lieder's `O(1/(k+1))` rate at `k = 4`. -/
theorem not_tendsto_pdhcgHalpernSeq_zero_one_one :
    let T : ℝ → ℝ := fun _ ↦ 0
    MonotoneOperator.IsMetricFirmlyNonexpansive (ContinuousLinearMap.id ℝ ℝ) T ∧
      Function.IsFixedPt T 0 ∧
      (∀ m : ℕ, (1 / 3 : ℝ) ≤ |pdhcgHalpernSeq T 1 1 (2 * m)|) ∧
      ¬ Tendsto (pdhcgHalpernSeq T 1 1) atTop (𝓝 0) ∧
      2 * ‖(1 : ℝ) - 0‖ / (4 + 1 : ℝ) <
        ‖pdhcgHalpernSeq T 1 1 4 - T (pdhcgHalpernSeq T 1 1 4)‖ := by
  dsimp only
  have hFirm :
      MonotoneOperator.IsMetricFirmlyNonexpansive (ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ ↦ (0 : ℝ)) := by
    rw [MonotoneOperator.isMetricFirmlyNonexpansive_iff]; intro x y; simp
  have hFix : Function.IsFixedPt (fun _ : ℝ ↦ (0 : ℝ)) 0 := rfl
  have heven : ∀ m : ℕ, (1 / 3 : ℝ) ≤ |pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * m)| := by
    intro m
    have hsg : ∀ k : ℕ,
        (-1 : ℝ) ^ k * pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * k) ≤
          |pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * k)| := fun k ↦ by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr; rw [← two_mul, pow_mul]; norm_num; exact le_abs_self _
      · subst hr; rw [pow_add, pow_mul]; norm_num; exact neg_le_abs _
    refine le_trans ?_ (hsg m)
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · cases r with
      | zero => subst hr; norm_num
      | succ j =>
        have hlt := pdhcgHalpernSeq_zero_one_one_alt_bounds j
        rw [show m = 2 * j + 2 from by omega]
        exact le_trans hlt.1 hlt.2
    · subst hr
      exact (pdhcgHalpernSeq_zero_one_one_alt_bounds r).1
  have hnt : ¬ Tendsto (pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1) atTop (𝓝 0) := by
    intro ht
    have ht_even : Tendsto (fun m ↦ |pdhcgHalpernSeq (fun _ : ℝ ↦ 0) 1 1 (2 * m)|)
        atTop (𝓝 |(0 : ℝ)|) :=
      (continuous_abs.tendsto 0).comp
        (ht.comp (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m zero_lt_two) tendsto_id))
    rw [abs_zero] at ht_even
    have hlim := ge_of_tendsto ht_even (Eventually.of_forall heven)
    norm_num at hlim
  refine ⟨hFirm, hFix, heven, hnt, ?_⟩
  rw [pdhcgHalpernSeq_zero_one_one_four]; norm_num

end HalpernCounterexample

section HalpernPDHGRate
variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Lieder's $O(1/(k+1))$ fixed-point residual rate** for unreflected Halpern PDHG
(`pdhcgHalpernSeq ... 0`) in the Chambolle–Pock seminorm whenever a saddle point `(xStar, yStar)`
exists and `τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1`. -/
theorem metricNorm_sub_pdhcgHalpernSeq_zero_pdhgStep_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {lc uc : m → EReal}
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hStep : τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1)
    (hVar : BoxProjection.IsExtendedBox lv uv) (hCon : BoxProjection.IsExtendedBox lc uc)
    {xStar : EuclideanSpace ℝ n} {yStar : EuclideanSpace ℝ m}
    (hSP : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar) (z₀ : PDHGSpace n m) (k : ℕ) :
    let P := chambollePockCLM A τ σ; let T := pdhgStep Q c A lv uv lc uc τ σ
    MonotoneOperator.metricNorm P (pdhcgHalpernSeq T 0 z₀ k - T (pdhcgHalpernSeq T 0 z₀ k)) ≤
      2 * MonotoneOperator.metricNorm P (z₀ - WithLp.toLp 2 (xStar, yStar)) / (k + 1 : ℝ) := by
  dsimp only; have hPos := isPositive_chambollePockCLM A hτ hσ hStep
  have hFirm := isMetricFirmlyNonexpansive_pdhgStep hQ c A hτ hσ hStep hVar hCon
  have hzStar : WithLp.toLp 2 (xStar, yStar) ∈
      Function.fixedPoints (pdhgStep Q c A lv uv lc uc τ σ) :=
    (isFixedPt_pdhgStep_iff_isQPSaddlePoint hQ c A hτ hσ hVar hCon _).mpr hSP
  rw [pdhcgHalpernSeq_zero_eq_halpernIter]
  exact MonotoneOperator.metricNorm_sub_halpernIter_le hPos (hFirm.isMetricNonexpansive hPos)
    hzStar z₀ k
/-- **Lieder's $O(1/(k+1))$ fixed-point residual rate** for reflected Halpern PDHG
(`MonotoneOperator.reflectedHalpernIter (pdhgStep ...)`) in the Chambolle–Pock seminorm whenever a
saddle point `(xStar, yStar)` exists and `τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1`. -/
theorem metricNorm_sub_reflectedHalpernIter_pdhgStep_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ n) (A : Matrix m n ℝ) {lv uv : n → EReal} {lc uc : m → EReal}
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hStep : τ * σ * ‖eucMulVecCLM A‖ ^ 2 ≤ 1)
    (hVar : BoxProjection.IsExtendedBox lv uv) (hCon : BoxProjection.IsExtendedBox lc uc)
    {xStar : EuclideanSpace ℝ n} {yStar : EuclideanSpace ℝ m}
    (hSP : IsQPSaddlePoint Q c A lv uv lc uc xStar yStar) (z₀ : PDHGSpace n m) (k : ℕ) :
    let P := chambollePockCLM A τ σ; let T := pdhgStep Q c A lv uv lc uc τ σ
    MonotoneOperator.metricNorm P (MonotoneOperator.reflectedHalpernIter T z₀ k -
      T (MonotoneOperator.reflectedHalpernIter T z₀ k)) ≤
        MonotoneOperator.metricNorm P (z₀ - WithLp.toLp 2 (xStar, yStar)) / (k + 1 : ℝ) := by
  dsimp only; have hPos := isPositive_chambollePockCLM A hτ hσ hStep
  have hFirm := isMetricFirmlyNonexpansive_pdhgStep hQ c A hτ hσ hStep hVar hCon
  have hzStar : WithLp.toLp 2 (xStar, yStar) ∈
      Function.fixedPoints (pdhgStep Q c A lv uv lc uc τ σ) :=
    (isFixedPt_pdhgStep_iff_isQPSaddlePoint hQ c A hτ hσ hVar hCon _).mpr hSP
  exact MonotoneOperator.metricNorm_sub_reflectedHalpernIter_le hPos hFirm hzStar z₀ k

end HalpernPDHGRate
end ReflectedHalpern

/-! ### 2. Adaptive Primal–Dual Weight and PID Controller -/

section AdaptiveWeight

/-- Primal step size `τ = η / ω` from global step scale `η` and primal–dual weight `ω`. -/
noncomputable def pdhgPrimalStepsize (η ω : ℝ) : ℝ := η / ω
theorem pdhgPrimalStepsize_def (η ω : ℝ) : pdhgPrimalStepsize η ω = η / ω := by rfl
/-- Dual step size `σ = η * ω` from global step scale `η` and primal–dual weight `ω`. -/
noncomputable def pdhgDualStepsize (η ω : ℝ) : ℝ := η * ω
theorem pdhgDualStepsize_def (η ω : ℝ) : pdhgDualStepsize η ω = η * ω := by rfl
/-- Strict positivity of `pdhgPrimalStepsize η ω` for `0 < η` and `0 < ω`. -/
theorem pdhgPrimalStepsize_pos {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) : 0 < pdhgPrimalStepsize η ω :=
  div_pos hη hω
/-- Strict positivity of `pdhgDualStepsize η ω` for `0 < η` and `0 < ω`. -/
theorem pdhgDualStepsize_pos {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) : 0 < pdhgDualStepsize η ω :=
  mul_pos hη hω
/-- Weight-invariance of the step-size product: `τ * σ = η ^ 2` whenever `ω ≠ 0`. -/
theorem pdhgPrimalStepsize_mul_pdhgDualStepsize (η : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    pdhgPrimalStepsize η ω * pdhgDualStepsize η ω = η ^ 2 := by
  rw [pdhgPrimalStepsize_def, pdhgDualStepsize_def]; field_simp [hω]
/-- Step-size ratio identity: `σ / τ = ω ^ 2` whenever `η ≠ 0` and `ω ≠ 0`. -/
theorem pdhgDualStepsize_div_pdhgPrimalStepsize {η ω : ℝ} (hη : η ≠ 0) (hω : ω ≠ 0) :
    pdhgDualStepsize η ω / pdhgPrimalStepsize η ω = ω ^ 2 := by
  rw [pdhgPrimalStepsize_def, pdhgDualStepsize_def]; field_simp [hη, hω]
/-- Strict Chambolle–Pock step-size stability `τ * σ * ‖A‖ ^ 2 < 1` for the default global step
scale `η = 0.998 / ‖eucMulVecCLM A‖` whenever `‖eucMulVecCLM A‖ ≠ 0` and `ω ≠ 0`. -/
theorem pdhgStepsize_default_mul_norm_sq_lt_one {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ‖eucMulVecCLM A‖ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    pdhgPrimalStepsize (0.998 / ‖eucMulVecCLM A‖) ω *
      pdhgDualStepsize (0.998 / ‖eucMulVecCLM A‖) ω * ‖eucMulVecCLM A‖ ^ 2 < 1 := by
  rw [pdhgPrimalStepsize_mul_pdhgDualStepsize _ hω, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
  norm_num
/-- Non-strict Chambolle–Pock step-size stability `τ * σ * ‖A‖ ^ 2 ≤ 1` for
`η = 0.998 / ‖eucMulVecCLM A‖` whenever `‖eucMulVecCLM A‖ ≠ 0` and `ω ≠ 0`. -/
theorem pdhgStepsize_default_mul_norm_sq_le_one {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ‖eucMulVecCLM A‖ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    pdhgPrimalStepsize (0.998 / ‖eucMulVecCLM A‖) ω *
      pdhgDualStepsize (0.998 / ‖eucMulVecCLM A‖) ω * ‖eucMulVecCLM A‖ ^ 2 ≤ 1 :=
  (pdhgStepsize_default_mul_norm_sq_lt_one hA hω).le
/-- Positive semidefiniteness of `chambollePockCLM` for `η = 0.998 / ‖eucMulVecCLM A‖` and any
`0 < ω` when `‖eucMulVecCLM A‖ ≠ 0`. -/
theorem isPositive_chambollePockCLM_default {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ‖eucMulVecCLM A‖ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    (chambollePockCLM A (pdhgPrimalStepsize (0.998 / ‖eucMulVecCLM A‖) ω)
      (pdhgDualStepsize (0.998 / ‖eucMulVecCLM A‖) ω)).IsPositive := by
  have hη : 0 < 0.998 / ‖eucMulVecCLM A‖ :=
    div_pos (by norm_num) (lt_of_le_of_ne (norm_nonneg _) hA.symm)
  exact isPositive_chambollePockCLM A (pdhgPrimalStepsize_pos hη hω) (pdhgDualStepsize_pos hη hω)
    (pdhgStepsize_default_mul_norm_sq_le_one hA hω.ne')

/-- Logarithmic primal–dual movement imbalance measure `e_n` over a restarted round. -/
noncomputable def primalDualImbalance {n m : Type*} [Fintype n] [Fintype m] (ω : ℝ)
    (xEnd xStart : EuclideanSpace ℝ n) (yEnd yStart : EuclideanSpace ℝ m) : ℝ :=
  Real.log ((Real.sqrt ω * ‖xEnd - xStart‖) / ((1 / Real.sqrt ω) * ‖yEnd - yStart‖))
theorem primalDualImbalance_def {n m : Type*} [Fintype n] [Fintype m] (ω : ℝ)
    (xEnd xStart : EuclideanSpace ℝ n) (yEnd yStart : EuclideanSpace ℝ m) :
    primalDualImbalance ω xEnd xStart yEnd yStart =
      Real.log ((Real.sqrt ω * ‖xEnd - xStart‖) / ((1 / Real.sqrt ω) * ‖yEnd - yStart‖)) := by rfl
private lemma primalDualImbalance_ratio_eq {n m : Type*} [Fintype n] [Fintype m] {ω : ℝ}
    (hω : 0 < ω) (xEnd xStart : EuclideanSpace ℝ n) (yEnd yStart : EuclideanSpace ℝ m) :
    (Real.sqrt ω * ‖xEnd - xStart‖) / ((1 / Real.sqrt ω) * ‖yEnd - yStart‖) =
      (ω * ‖xEnd - xStart‖) / ‖yEnd - yStart‖ := by
  have hsw : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  calc (Real.sqrt ω * ‖xEnd - xStart‖) / ((1 / Real.sqrt ω) * ‖yEnd - yStart‖)
      = (Real.sqrt ω * Real.sqrt ω * ‖xEnd - xStart‖) / ‖yEnd - yStart‖ := by field_simp [hsw]
    _ = (ω * ‖xEnd - xStart‖) / ‖yEnd - yStart‖ := by rw [Real.mul_self_sqrt hω.le]
/-- Logarithmic expansion `e_n = log ω + log ‖xEnd - xStart‖ - log ‖yEnd - yStart‖` for `0 < ω`
and nonzero primal and dual round displacements. -/
theorem primalDualImbalance_eq_log_add_sub {n m : Type*} [Fintype n] [Fintype m] {ω : ℝ}
    (hω : 0 < ω) {xEnd xStart : EuclideanSpace ℝ n} (hx : xEnd ≠ xStart)
    {yEnd yStart : EuclideanSpace ℝ m} (hy : yEnd ≠ yStart) :
    primalDualImbalance ω xEnd xStart yEnd yStart =
      Real.log ω + Real.log ‖xEnd - xStart‖ - Real.log ‖yEnd - yStart‖ := by
  have hdx : 0 < ‖xEnd - xStart‖ := norm_sub_pos_iff.mpr hx
  have hdy : 0 < ‖yEnd - yStart‖ := norm_sub_pos_iff.mpr hy
  rw [primalDualImbalance_def, primalDualImbalance_ratio_eq hω,
    Real.log_div (mul_pos hω hdx).ne' hdy.ne', Real.log_mul hω.ne' hdx.ne']
/-- Exact primal–dual balance characterization: `primalDualImbalance = 0` iff
`ω = ‖yEnd - yStart‖ / ‖xEnd - xStart‖`. -/
theorem primalDualImbalance_eq_zero_iff {n m : Type*} [Fintype n] [Fintype m] {ω : ℝ}
    (hω : 0 < ω) {xEnd xStart : EuclideanSpace ℝ n} (hx : xEnd ≠ xStart)
    {yEnd yStart : EuclideanSpace ℝ m} (hy : yEnd ≠ yStart) :
    primalDualImbalance ω xEnd xStart yEnd yStart = 0 ↔
      ω = ‖yEnd - yStart‖ / ‖xEnd - xStart‖ := by
  have hdx : 0 < ‖xEnd - xStart‖ := norm_sub_pos_iff.mpr hx
  have hdy : 0 < ‖yEnd - yStart‖ := norm_sub_pos_iff.mpr hy
  set q := (ω * ‖xEnd - xStart‖) / ‖yEnd - yStart‖
  have hq_pos : 0 < q := div_pos (mul_pos hω hdx) hdy
  rw [primalDualImbalance_def, primalDualImbalance_ratio_eq hω, Real.log_eq_zero]
  change (q = 0 ∨ q = 1 ∨ q = -1) ↔ ω = ‖yEnd - yStart‖ / ‖xEnd - xStart‖
  have hq_one : (q = 0 ∨ q = 1 ∨ q = -1) ↔ q = 1 :=
    ⟨fun h ↦ h.elim (fun h0 ↦ (hq_pos.ne' h0).elim)
      (fun h1 ↦ h1.elim id fun hm1 ↦ (by linarith : False).elim), fun h1 ↦ Or.inr (Or.inl h1)⟩
  rw [hq_one]; dsimp only [q]; rw [div_eq_one_iff_eq hdy.ne', eq_div_iff hdx.ne']

/-- PID control signal `K_P * e n + K_I * (∑ i ∈ Icc 1 n, e i) + K_D * (e n - e (n - 1))`. -/
def pidControlSignal (kp ki kd : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  kp * e n + ki * (∑ i ∈ Finset.Icc 1 n, e i) + kd * (e n - e (n - 1))
theorem pidControlSignal_def (kp ki kd : ℝ) (e : ℕ → ℝ) (n : ℕ) : pidControlSignal kp ki kd e n =
    kp * e n + ki * (∑ i ∈ Finset.Icc 1 n, e i) + kd * (e n - e (n - 1)) := by rfl
/-- Multiplicative PID weight update `ω_{n+1} = ω_n * exp(-pidControlSignal kp ki kd e n)`. -/
noncomputable def pidWeightNext (kp ki kd : ℝ) (e : ℕ → ℝ) (n : ℕ) (ωn : ℝ) : ℝ :=
  ωn * Real.exp (-pidControlSignal kp ki kd e n)
theorem pidWeightNext_def (kp ki kd : ℝ) (e : ℕ → ℝ) (n : ℕ) (ωn : ℝ) :
    pidWeightNext kp ki kd e n ωn = ωn * Real.exp (-pidControlSignal kp ki kd e n) := by rfl
/-- Iterated primal–dual weight sequence driven by the PID controller. -/
noncomputable def pidWeightSeq (kp ki kd : ℝ) (e : ℕ → ℝ) (ω₀ : ℝ) : ℕ → ℝ
  | 0 => ω₀ | n + 1 => pidWeightNext kp ki kd e n (pidWeightSeq kp ki kd e ω₀ n)
theorem pidWeightSeq_def (kp ki kd : ℝ) (e : ℕ → ℝ) (ω₀ : ℝ) :
    ∀ n : ℕ, pidWeightSeq kp ki kd e ω₀ n =
      match n with | 0 => ω₀ | m + 1 => pidWeightNext kp ki kd e m (pidWeightSeq kp ki kd e ω₀ m)
  | 0 => by rfl | _ + 1 => by rfl
@[simp, grind =] theorem pidWeightSeq_zero (kp ki kd : ℝ) (e : ℕ → ℝ) (ω₀ : ℝ) :
    pidWeightSeq kp ki kd e ω₀ 0 = ω₀ := by rfl
@[simp, grind =] theorem pidWeightSeq_succ (kp ki kd : ℝ) (e : ℕ → ℝ) (ω₀ : ℝ) (n : ℕ) :
    pidWeightSeq kp ki kd e ω₀ (n + 1) =
      pidWeightNext kp ki kd e n (pidWeightSeq kp ki kd e ω₀ n) := by rfl
/-- Strict positivity preservation of `pidWeightNext`. -/
theorem pidWeightNext_pos (kp ki kd : ℝ) (e : ℕ → ℝ) (n : ℕ) {ωn : ℝ} (hω : 0 < ωn) :
    0 < pidWeightNext kp ki kd e n ωn := mul_pos hω (Real.exp_pos _)
/-- Exact logarithmic PID recurrence `log ω_{n+1} = log ω_n - [K_P e_n + K_I ∑_{i=1}^n e_i +
K_D (e_n - e_{n-1})]` for `0 < ω_n`. -/
theorem log_pidWeightNext (kp ki kd : ℝ) (e : ℕ → ℝ) (n : ℕ) {ωn : ℝ} (hω : 0 < ωn) :
    Real.log (pidWeightNext kp ki kd e n ωn) =
      Real.log ωn - (kp * e n + ki * (∑ i ∈ Finset.Icc 1 n, e i) + kd * (e n - e (n - 1))) := by
  rw [pidWeightNext_def, Real.log_mul hω.ne' (Real.exp_pos _).ne', Real.log_exp,
    pidControlSignal_def]; ring
/-- Strict positivity of every iterate of `pidWeightSeq` when `0 < ω₀`. -/
theorem pidWeightSeq_pos (kp ki kd : ℝ) (e : ℕ → ℝ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (n : ℕ) :
    0 < pidWeightSeq kp ki kd e ω₀ n := by
  induction n with | zero => exact hω₀ | succ n ih => exact pidWeightNext_pos kp ki kd e n ih
/-- Logarithmic recurrence along the full iterated `pidWeightSeq` trajectory for `0 < ω₀`. -/
theorem log_pidWeightSeq_succ (kp ki kd : ℝ) (e : ℕ → ℝ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (n : ℕ) :
    Real.log (pidWeightSeq kp ki kd e ω₀ (n + 1)) = Real.log (pidWeightSeq kp ki kd e ω₀ n) -
      (kp * e n + ki * (∑ i ∈ Finset.Icc 1 n, e i) + kd * (e n - e (n - 1))) :=
  log_pidWeightNext kp ki kd e n (pidWeightSeq_pos kp ki kd e hω₀ n)

end AdaptiveWeight

/-! ### 3. Adaptive Stopping Criterion for Primal Subproblems -/

section AdaptiveInnerTolerance
variable {n : Type*} [Fintype n]

/-- Adaptive inner subproblem tolerance `min epsPrev (max (γ * (ω * ‖xk - xkPrev‖ / τ)) epsMin)`. -/
noncomputable def adaptiveInnerTolStep (γ ω τ epsMin epsPrev : ℝ)
    (xk xkPrev : EuclideanSpace ℝ n) : ℝ :=
  min epsPrev (max (γ * (ω * ‖xk - xkPrev‖ / τ)) epsMin)
theorem adaptiveInnerTolStep_def (γ ω τ epsMin epsPrev : ℝ) (xk xkPrev : EuclideanSpace ℝ n) :
    adaptiveInnerTolStep γ ω τ epsMin epsPrev xk xkPrev =
      min epsPrev (max (γ * (ω * ‖xk - xkPrev‖ / τ)) epsMin) := by rfl
/-- Iterated adaptive inner tolerance sequence `ε_k` tracking an outer primal trajectory `xSeq`. -/
noncomputable def adaptiveInnerTolSeq (γ ω τ epsMin eps0 : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ n) : ℕ → ℝ
  | 0 => eps0
  | k + 1 => adaptiveInnerTolStep γ ω τ epsMin (adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq k)
      (xSeq (k + 1)) (xSeq k)
theorem adaptiveInnerTolSeq_def (γ ω τ epsMin eps0 : ℝ) (xSeq : ℕ → EuclideanSpace ℝ n) :
    ∀ k : ℕ, adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq k =
      match k with
      | 0 => eps0
      | m + 1 => adaptiveInnerTolStep γ ω τ epsMin (adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq m)
          (xSeq (m + 1)) (xSeq m)
  | 0 => by rfl | _ + 1 => by rfl
@[simp, grind =] theorem adaptiveInnerTolSeq_zero (γ ω τ epsMin eps0 : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ n) : adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq 0 = eps0 := by rfl
@[simp, grind =] theorem adaptiveInnerTolSeq_succ (γ ω τ epsMin eps0 : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ n) (k : ℕ) : adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq (k + 1) =
      adaptiveInnerTolStep γ ω τ epsMin (adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq k)
        (xSeq (k + 1)) (xSeq k) := by rfl
/-- Non-relaxation of a single `adaptiveInnerTolStep`: tolerance never exceeds `epsPrev`. -/
theorem adaptiveInnerTolStep_le_prev (γ ω τ epsMin epsPrev : ℝ) (xk xkPrev : EuclideanSpace ℝ n) :
    adaptiveInnerTolStep γ ω τ epsMin epsPrev xk xkPrev ≤ epsPrev := min_le_left _ _
/-- Floor preservation of `adaptiveInnerTolStep` when `epsMin ≤ epsPrev`. -/
theorem epsMin_le_adaptiveInnerTolStep (γ ω τ : ℝ) {epsMin epsPrev : ℝ} (h : epsMin ≤ epsPrev)
    (xk xkPrev : EuclideanSpace ℝ n) :
    epsMin ≤ adaptiveInnerTolStep γ ω τ epsMin epsPrev xk xkPrev := le_min h (le_max_right _ _)
/-- Monotonic non-relaxation (`Antitone`) of `adaptiveInnerTolSeq`. -/
theorem adaptiveInnerTolSeq_antitone (γ ω τ epsMin eps0 : ℝ) (xSeq : ℕ → EuclideanSpace ℝ n) :
    Antitone (adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq) :=
  antitone_nat_of_succ_le fun k ↦ adaptiveInnerTolStep_le_prev γ ω τ epsMin
    (adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq k) (xSeq (k + 1)) (xSeq k)
/-- Two-sided sandwich `epsMin ≤ ε_k ≤ eps0` along `adaptiveInnerTolSeq` whenever `epsMin ≤ eps0`.
-/
theorem epsMin_le_adaptiveInnerTolSeq (γ ω τ : ℝ) {epsMin eps0 : ℝ} (h : epsMin ≤ eps0)
    (xSeq : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    epsMin ≤ adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq k ∧
      adaptiveInnerTolSeq γ ω τ epsMin eps0 xSeq k ≤ eps0 := by
  refine ⟨?_, by simpa using adaptiveInnerTolSeq_antitone γ ω τ epsMin eps0 xSeq (Nat.zero_le k)⟩
  induction k with
  | zero => exact h
  | succ _ ih => exact epsMin_le_adaptiveInnerTolStep γ ω τ ih _ _
/-- Exact floor attainment when scaled primal movement drops below `epsMin ≤ epsPrev`. -/
theorem adaptiveInnerTolStep_eq_epsMin_of_le {γ ω τ epsMin epsPrev : ℝ}
    {xk xkPrev : EuclideanSpace ℝ n} (hFloor : epsMin ≤ epsPrev)
    (hMove : γ * (ω * ‖xk - xkPrev‖ / τ) ≤ epsMin) :
    adaptiveInnerTolStep γ ω τ epsMin epsPrev xk xkPrev = epsMin := by
  rw [adaptiveInnerTolStep_def, max_eq_right hMove, min_eq_right hFloor]

end AdaptiveInnerTolerance

/-! ### 4. Concrete `Fin 2` Diagonal-Hessian PDHG Witness -/

section WitnessFin2

private def fin2PDHGDiag : Fin 2 → ℝ := ![2, 1]
private def fin2PDHGA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]

private lemma norm_eucMulVecCLM_fin2PDHGA_sq_le : ‖eucMulVecCLM fin2PDHGA‖ ^ 2 ≤ 3 := by
  have hle : ‖eucMulVecCLM fin2PDHGA‖ ≤ Real.sqrt 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 3) fun x ↦ by
      have hsq : ‖eucMulVecCLM fin2PDHGA x‖ ^ 2 ≤ (Real.sqrt 3 * ‖x‖) ^ 2 := by
        rw [eucMulVecCLM_apply, EuclideanSpace.real_norm_sq_eq, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_two, eucMulVec_apply, mulVec, dotProduct, fin2PDHGA, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (x 0 - x 1)]
      nlinarith [norm_nonneg (eucMulVecCLM fin2PDHGA x),
        mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt (by norm_num))

/-- Non-degenerate `Fin 2` QP witness with nonzero diagonal Hessian `Matrix.diagonal ![2, 1]`,
coupled constraint matrix `A = [[1, 1], [0, 1]]`, strict mixed finite/ray bounds, saddle-point
PDHG fixed-point and reflected Halpern stationarity, closed-form diagonal step evaluation with
active lower-bound clipping, Chambolle–Pock positivity and metric firm nonexpansiveness, and
monotonic adaptive inner tolerance bounds. -/
theorem exists_fin2_pdhg_diagonal_witness :
    ∃ (q : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2))
      (lv uv lc uc : Fin 2 → EReal) (xStar yStar : EuclideanSpace ℝ (Fin 2)),
      let Q := Matrix.diagonal q
      let zStar : PDHGSpace (Fin 2) (Fin 2) := WithLp.toLp 2 (xStar, yStar)
      (∀ j, 0 ≤ q j) ∧ Q ≠ 0 ∧ A ≠ 0 ∧
        BoxProjection.IsStrictExtendedBox lv uv ∧ BoxProjection.IsStrictExtendedBox lc uc ∧
        xStar ≠ 0 ∧ yStar ≠ 0 ∧ IsQPSaddlePoint Q c A lv uv lc uc xStar yStar ∧
        Function.IsFixedPt (pdhgStep Q c A lv uv lc uc (1 / 2) (1 / 2)) zStar ∧
        (∀ θ k, pdhcgHalpernSeq (pdhgStep Q c A lv uv lc uc (1 / 2) (1 / 2)) θ zStar k = zStar) ∧
        pdhgPrimalStep Q c A lv uv (1 / 2) !₂[-2, 1] 0 = !₂[0, 2 / 3] ∧
        (chambollePockCLM A (1 / 2) (1 / 2)).IsPositive ∧
        MonotoneOperator.IsMetricFirmlyNonexpansive (chambollePockCLM A (1 / 2) (1 / 2))
          (pdhgStep Q c A lv uv lc uc (1 / 2) (1 / 2)) ∧
        (∀ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
          Antitone (adaptiveInnerTolSeq (5e-4) 1 (1 / 2) (1e-9) (1e-2) xSeq) ∧
            ∀ k, (1e-9 : ℝ) ≤ adaptiveInnerTolSeq (5e-4) 1 (1 / 2) (1e-9) (1e-2) xSeq k ∧
              adaptiveInnerTolSeq (5e-4) 1 (1 / 2) (1e-9) (1e-2) xSeq k ≤ 1e-2) := by
  let lv : Fin 2 → EReal := ![(0 : EReal), (0 : EReal)]; let uv : Fin 2 → EReal := ![(2 : EReal), ⊤]
  let lc : Fin 2 → EReal := ![(2 : EReal), (-1 : EReal)]
  let uc : Fin 2 → EReal := ![⊤, (2 : EReal)]; let c : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  refine ⟨fin2PDHGDiag, fin2PDHGA, c, lv, uv, lc, uc, xStar, yStar, ?_⟩; dsimp only
  set Q := Matrix.diagonal fin2PDHGDiag
  set zStar : PDHGSpace (Fin 2) (Fin 2) := WithLp.toLp 2 (xStar, yStar)
  have hq : ∀ j, 0 ≤ fin2PDHGDiag j := fun j ↦ by fin_cases j <;> norm_num [fin2PDHGDiag]
  have hQ : Q.PosSemidef := posSemidef_diagonal_acc hq
  have hStrictVar : BoxProjection.IsStrictExtendedBox lv uv := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · change ((0 : ℝ) : EReal) < ((2 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num
    · exact EReal.coe_lt_top 0
  have hStrictCon : BoxProjection.IsStrictExtendedBox lc uc := by
    rw [BoxProjection.isStrictExtendedBox_iff]; intro i; fin_cases i
    · exact EReal.coe_lt_top 2
    · change ((-1 : ℝ) : EReal) < ((2 : ℝ) : EReal); rw [EReal.coe_lt_coe_iff]; norm_num
  have hPri : IsTwoSidedQPFeasible fin2PDHGA lv uv lc uc xStar := by
    rw [isTwoSidedQPFeasible_iff, BoxProjection.mem_extendedBox_iff,
      BoxProjection.mem_extendedBox_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> rw [BoxProjection.mem_extendedScalarInterval_iff]
      · change ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ∧ ((1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
      · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num : (0 : ℝ) ≤ 1), le_top⟩
    · fin_cases i <;> rw [BoxProjection.mem_extendedScalarInterval_iff, eucMulVec_apply]
      · simp only [Fin.sum_univ_two, mulVec, dotProduct, fin2PDHGA, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, xStar, lc, uc]
        exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), le_top⟩
      · simp only [Fin.sum_univ_two, mulVec, dotProduct, fin2PDHGA, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, xStar]
        change ((-1 : ℝ) : EReal) ≤ ((0 * 1 + 1 * 1 : ℝ) : EReal) ∧
          ((0 * 1 + 1 * 1 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
  have hDual : IsWolfeDualFeasible Q c fin2PDHGA lv uv lc uc xStar yStar 0 := by
    rw [isWolfeDualFeasible_iff, mem_dualBoundCone_iff, mem_reducedCostCone_iff]
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · ext j; fin_cases j <;>
        (simp only [PiLp.zero_apply, qpReducedCost_apply, Fin.sum_univ_two, mulVec, dotProduct, Q,
          diagonal_apply, fin2PDHGDiag, fin2PDHGA, of_apply, transpose_apply, c, xStar, yStar,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.isValue,
          Fin.mk_one, one_ne_zero, zero_ne_one]; norm_num)
    · fin_cases i
      · change (-1 : ℝ) ∈ scalarDualBoundCone ((2 : ℝ) : EReal) ⊤
        rw [scalarDualBoundCone_coe_top]; exact mem_Iic.mpr (by norm_num)
      · change (0 : ℝ) ∈ scalarDualBoundCone ((-1 : ℝ) : EReal) ((2 : ℝ) : EReal)
        rw [scalarDualBoundCone_coe_coe]; exact mem_univ 0
    · fin_cases j <;> simp [lv, uv]
  have hGapEq : twoSidedQPObj Q c xStar = wolfeDualObj Q lv uv lc uc xStar yStar 0 := by
    rw [twoSidedQPObj_def, wolfeDualObj_def, neg_zero, boxPenalty_zero, boxPenalty_def]
    dsimp only [Q, lc, uc]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      eucMulVec_apply, mulVec_diagonal, fin2PDHGDiag, c, xStar, yStar,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : ((2 : EReal)).toReal = 2 := EReal.toReal_coe 2
    have hm1 : ((-1 : EReal)).toReal = -1 := EReal.toReal_coe (-1); rw [h2, hm1]; norm_num
  have hSP : IsQPSaddlePoint Q c fin2PDHGA lv uv lc uc xStar yStar :=
    isQPSaddlePoint_of_wolfeDualObj_eq hQ c fin2PDHGA hStrictVar.isExtendedBox
      hStrictCon.isExtendedBox hPri hDual hGapEq
  have hStepBound : (1 / 2 : ℝ) * (1 / 2) * ‖eucMulVecCLM fin2PDHGA‖ ^ 2 ≤ 1 := by
    linarith [norm_eucMulVecCLM_fin2PDHGA_sq_le]
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hFix : Function.IsFixedPt (pdhgStep Q c fin2PDHGA lv uv lc uc (1 / 2) (1 / 2)) zStar :=
    (isFixedPt_pdhgStep_iff_isQPSaddlePoint hQ c fin2PDHGA hHalf hHalf
      hStrictVar.isExtendedBox hStrictCon.isExtendedBox zStar).mpr hSP
  have hDiagEval : pdhgPrimalStep Q c fin2PDHGA lv uv (1 / 2) !₂[-2, 1] 0 = !₂[0, 2 / 3] := by
    rw [pdhgPrimalStep_diagonal hq c fin2PDHGA hHalf hStrictVar.isExtendedBox]; ext j; fin_cases j
    · simp only [BoxProjection.extendedEuclideanBoxProj_apply, eucMulVec_zero, PiLp.zero_apply,
        add_zero, lv, uv, c, fin2PDHGDiag]
      change BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ((2 : ℝ) : EReal)
        ((-2 - 1 / 2 * -1) / (1 + 1 / 2 * 2)) = 0
      rw [BoxProjection.extendedScalarBoxProj_coe_coe]; norm_num
    · simp only [BoxProjection.extendedEuclideanBoxProj_apply, eucMulVec_zero, PiLp.zero_apply,
        add_zero, lv, uv, c, fin2PDHGDiag]
      change BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ⊤
        ((1 - 1 / 2 * 0) / (1 + 1 / 2 * 1)) = 2 / 3
      rw [BoxProjection.extendedScalarBoxProj_coe_top]; norm_num
  refine ⟨hq, ?_, ?_, hStrictVar, hStrictCon, ?_, ?_, hSP, hFix,
    fun θ k ↦ pdhcgHalpernSeq_eq_of_isFixedPt hFix θ k, hDiagEval,
    isPositive_chambollePockCLM fin2PDHGA hHalf hHalf hStepBound,
    isMetricFirmlyNonexpansive_pdhgStep hQ c fin2PDHGA hHalf hHalf hStepBound
      hStrictVar.isExtendedBox hStrictCon.isExtendedBox,
    fun xSeq ↦ ⟨adaptiveInnerTolSeq_antitone _ _ _ _ _ xSeq,
      epsMin_le_adaptiveInnerTolSeq _ _ _ (by norm_num) xSeq⟩⟩
  · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [Q, fin2PDHGDiag] at h00
  · intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [fin2PDHGA] at h00
  · intro h0; have h00 : xStar 0 = 0 := by rw [h0]; rfl
    norm_num [xStar] at h00
  · intro h0; have h00 : yStar 0 = 0 := by rw [h0]; rfl
    norm_num [yStar] at h00

end WitnessFin2

end Papers.arxiv_2602_23967
