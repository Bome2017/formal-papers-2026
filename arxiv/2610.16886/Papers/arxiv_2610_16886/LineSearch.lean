module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_16886.Defs
import Mathlib.Data.Nat.Find

/-!
# Adaptive Line-Search Extragradient and Past Extragradient Methods

Stateful alternating backtracking line-search variants (`EG-LS` and `PEG-LS`) for constrained
variational inequalities with unknown $(L_0, L_1)$-Lipschitz constants, finite cumulative
while-loop and operator-evaluation bounds, uniform stepsize lower bounds, $\mathcal{O}(K^{-1})$
restricted-gap convergence for monotone operators, linear convergence for $\mu$-strongly monotone
operators, and $\alpha \in (0, 1]$ extensions under standard Lean axioms.

## Main declarations

- **Alternating backtracking updates & iterates**: `egLsTrialGamma`, `pegLsTrialGamma`,
  `lsParamStep`, `lsParamStep_bounds`, `lsParamIter`, `egLsInnerSteps`, `pegLsInnerSteps`,
  `egLsState`, `egLsSeq`, `egLsLam0`, `egLsLam1`, `egLsToggle`, `egLsTotalLoops`, `egLsGamma`,
  `egLsExtrap`, `pegLsState`, `pegLsSeq`, `pegLsPrevExtrap`, `pegLsLam0`, `pegLsLam1`,
  `pegLsToggle`, `pegLsTotalLoops`, `pegLsGamma`, `pegLsExtrap`, `pegLsLyapunov`.
- **Finite while-loop & operator-evaluation bounds**: `lsMaxLoops`, `lsMaxLoops_coe_int`,
  `lsLamMax0`, `lsLamMax1`, `lsLamMax0_eq_ceil`, `lsLamMax1_eq_ceil`, `egLs_finite_while_loops`,
  `egLsTotalLoops_le`, `egLs_operator_evals_le`, `pegLs_finite_while_loops`, `pegLsTotalLoops_le`,
  `pegLs_operator_evals_le`.
- **Convergence & $\alpha \in (0, 1]$ extensions**: `egLsLowerGamma`, `egLs_gamma_lower_bound`,
  `egLs_monotone_convergence`, `egLs_stronglyMonotone_convergence`, `pegLsCapM`,
  `pegLsLowerGamma`, `pegLs_norm_sub_prevExtrap_le`, `pegLs_gamma_lower_bound`,
  `pegLs_monotone_convergence`, `pegLs_stronglyMonotone_convergence`,
  `egLs_pegLs_convergence_summary`, `egLs_monotone_of_alpha`, `egLs_stronglyMonotone_of_alpha`,
  `pegLs_monotone_of_alpha`, `pegLs_stronglyMonotone_of_alpha`.

## Source correspondence

Formalizes Section 3.3 and Appendix E.3 of `arXiv:2610.16886v1`
(`main.tex`):
- `\label{alg:AdaptiveAlgo}` (`main.tex:611-636, 1640-1669`): `egLsTrialGamma`,
  `egLsTrialGamma_eq_egStepsize`, `pegLsTrialGamma`, `pegLsTrialGamma_eq_pegStepsize`,
  `lsParamStep`, `lsParamIter`, `egLsInnerSteps`, `pegLsInnerSteps`, `egLsState`, `egLsSeq`,
  `egLsLam0`, `egLsLam1`, `egLsToggle`, `egLsTotalLoops`, `egLsTotalLoops_eq_sum`, `egLsGamma`,
  `egLsExtrap`, `egLsSeq_mem`, `egLsExtrap_mem`, `pegLsState`, `pegLsSeq`, `pegLsPrevExtrap`,
  `pegLsLam0`, `pegLsLam1`, `pegLsToggle`, `pegLsTotalLoops`, `pegLsTotalLoops_eq_sum`,
  `pegLsGamma`, `pegLsExtrap`, `pegLsSeq_mem`, `pegLsExtrap_mem`, `pegLsPrevExtrap_mem`,
  `pegLsLyapunov`.
- `\label{lem: finite while loops}` (`\eqref{eqn:linesearch-finite-operator-call-bound}`,
  `\eqref{eqn: lam max app}`, `main.tex:1676-1722`): `lsMaxLoops`, `lsMaxLoops_coe_int`,
  `lsLamMax0`, `lsLamMax1`, `lsLamMax0_eq_ceil`, `lsLamMax1_eq_ceil`, `lsParamStep_bounds`,
  `egLs_finite_while_loops`, `egLsTotalLoops_le`, `egLs_operator_evals_le`,
  `pegLs_finite_while_loops`, `pegLsTotalLoops_le`, `pegLs_operator_evals_le`.
- `\label{lem: adaeg step lower bound}`,
  `\eqref{eg descent gamma k2}` (`main.tex:1727-1785`): `egLsLowerGamma`,
  `egLsLowerGamma_eq_egM1`, `egLs_gamma_lower_bound`, `egLs_monotone_convergence`,
  `egLs_stronglyMonotone_convergence`.
- `\label{lem: adapeg step lower app}`,
  `\eqref{popov descent gamma k2}` (`main.tex:1789-1884`): `pegLsCapM`, `pegLsLowerGamma`,
  `pegLsLowerGamma_eq_pegM1`, `pegLs_norm_sub_prevExtrap_le`, `pegLs_gamma_lower_bound`,
  `pegLs_monotone_convergence`, `pegLs_stronglyMonotone_convergence`.
- Section 3.3 summary corollary and $\alpha \in (0, 1]$ reduction (`main.tex:637-659`):
  `egLs_pegLs_convergence_summary`, `egLs_monotone_of_alpha`, `egLs_stronglyMonotone_of_alpha`,
  `pegLs_monotone_of_alpha`, `pegLs_stronglyMonotone_of_alpha`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open GameTheory MonotoneOperator Finset Set
open scoped RealInnerProductSpace Topology

/-! ### Trial Stepsizes, Parameter Updates, and Lower-Bound Constants -/

section ScalarParamsAndCaps

/-- Single alternating parameter update on `(lam0, lam1, toggle)` with factor $\rho$ and norm
`fTildeNorm`: updates `lam0` when `toggle = false` and `lam1` when `toggle = true`, then flips
`toggle`. -/
noncomputable def lsParamStep (ρ fTildeNorm : ℝ) (p : ℝ × ℝ × Bool) : ℝ × ℝ × Bool :=
  if p.2.2 then (p.1, p.2.1 * (ρ - p.2.1 * fTildeNorm / (p.1 + p.2.1 * fTildeNorm)), false)
  else (p.1 * (ρ - p.1 / (p.1 + p.2.1 * fTildeNorm)), p.2.1, true)

theorem lsParamStep_def (ρ fTildeNorm : ℝ) (p : ℝ × ℝ × Bool) :
    lsParamStep ρ fTildeNorm p =
      if p.2.2 then (p.1, p.2.1 * (ρ - p.2.1 * fTildeNorm / (p.1 + p.2.1 * fTildeNorm)), false)
      else (p.1 * (ρ - p.1 / (p.1 + p.2.1 * fTildeNorm)), p.2.1, true) := by rfl

@[simp] theorem lsParamStep_false (ρ fTildeNorm lam0 lam1 : ℝ) :
    lsParamStep ρ fTildeNorm (lam0, lam1, false) =
      (lam0 * (ρ - lam0 / (lam0 + lam1 * fTildeNorm)), lam1, true) := by rfl

@[simp] theorem lsParamStep_true (ρ fTildeNorm lam0 lam1 : ℝ) :
    lsParamStep ρ fTildeNorm (lam0, lam1, true) =
      (lam0, lam1 * (ρ - lam1 * fTildeNorm / (lam0 + lam1 * fTildeNorm)), false) := by rfl

/-- Each alternating parameter update scales the active coordinate by a factor in
$[\rho - 1, \rho]$, leaves the inactive coordinate unchanged, and negates `toggle`. -/
theorem lsParamStep_bounds {ρ fTildeNorm lam0 lam1 : ℝ} (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (hs : 0 ≤ fTildeNorm) (toggle : Bool) :
    let q := lsParamStep ρ fTildeNorm (lam0, lam1, toggle)
    q.2.2 = !toggle ∧
      (if toggle then q.1 = lam0 ∧ (ρ - 1) * lam1 ≤ q.2.1 ∧ q.2.1 ≤ ρ * lam1
       else (ρ - 1) * lam0 ≤ q.1 ∧ q.1 ≤ ρ * lam0 ∧ q.2.1 = lam1) := by
  intro q
  have hden : 0 < lam0 + lam1 * fTildeNorm := by positivity
  cases toggle
  · simp only [q, lsParamStep_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hnn : 0 ≤ lam0 / (lam0 + lam1 * fTildeNorm) := div_nonneg hlam0.le hden.le
    have hle : lam0 / (lam0 + lam1 * fTildeNorm) ≤ 1 := div_le_one_of_le₀ (by nlinarith) hden.le
    exact ⟨trivial, by nlinarith, by nlinarith, trivial⟩
  · simp only [q, lsParamStep_true, ↓reduceIte, Bool.not_true]
    have hnn : 0 ≤ lam1 * fTildeNorm / (lam0 + lam1 * fTildeNorm) :=
      div_nonneg (by positivity) hden.le
    have hle : lam1 * fTildeNorm / (lam0 + lam1 * fTildeNorm) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hden.le
    exact ⟨trivial, trivial, by nlinarith, by nlinarith⟩

/-- Iterated execution of `m` inner while-loop parameter updates with fixed `fTildeNorm`. -/
noncomputable def lsParamIter (ρ fTildeNorm : ℝ) (p : ℝ × ℝ × Bool) : ℕ → ℝ × ℝ × Bool
  | 0 => p
  | m + 1 => lsParamStep ρ fTildeNorm (lsParamIter ρ fTildeNorm p m)

@[simp] theorem lsParamIter_zero (ρ fTildeNorm : ℝ) (p : ℝ × ℝ × Bool) :
    lsParamIter ρ fTildeNorm p 0 = p := by rfl

@[simp] theorem lsParamIter_succ (ρ fTildeNorm : ℝ) (p : ℝ × ℝ × Bool) (m : ℕ) :
    lsParamIter ρ fTildeNorm p (m + 1) =
      lsParamStep ρ fTildeNorm (lsParamIter ρ fTildeNorm p m) := by rfl

/-- Maximum cumulative number of while-loop updates
$N = 2 \max\{0, \lceil \log(L_0 / \lambda_{-1}^0) / \log(\rho - 1) \rceil,
\lceil \log(L_1 / \lambda_{-1}^1) / \log(\rho - 1) \rceil\}$. -/
noncomputable def lsMaxLoops (ρ L₀ L₁ lam0Init lam1Init : ℝ) : ℕ :=
  2 * max ⌈Real.log (L₀ / lam0Init) / Real.log (ρ - 1)⌉₊
    ⌈Real.log (L₁ / lam1Init) / Real.log (ρ - 1)⌉₊

theorem lsMaxLoops_def (ρ L₀ L₁ lam0Init lam1Init : ℝ) :
    lsMaxLoops ρ L₀ L₁ lam0Init lam1Init =
      2 * max ⌈Real.log (L₀ / lam0Init) / Real.log (ρ - 1)⌉₊
        ⌈Real.log (L₁ / lam1Init) / Real.log (ρ - 1)⌉₊ := by rfl

private lemma natCast_ceil_eq_max_zero (a : ℝ) : (⌈a⌉₊ : ℤ) = max 0 ⌈a⌉ := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Nat.eq_zero_of_le_zero (Nat.ceil_le.mpr (by simpa using ha)),
      max_eq_left (Int.ceil_le.mpr (by simpa using ha))]; rfl
  · rw [Int.natCast_ceil_eq_ceil ha.le, max_eq_right (Int.ceil_nonneg ha.le)]

/-- Integer-ceiling representation $(N : \mathbb{Z}) = 2 \max\{0,
\lceil \log(L_0 / \lambda_{-1}^0) / \log(\rho - 1) \rceil,
\lceil \log(L_1 / \lambda_{-1}^1) / \log(\rho - 1) \rceil\}$ of `lsMaxLoops`. -/
theorem lsMaxLoops_coe_int (ρ L₀ L₁ lam0Init lam1Init : ℝ) :
    (lsMaxLoops ρ L₀ L₁ lam0Init lam1Init : ℤ) =
      2 * max 0 (max ⌈Real.log (L₀ / lam0Init) / Real.log (ρ - 1)⌉
        ⌈Real.log (L₁ / lam1Init) / Real.log (ρ - 1)⌉) := by
  rw [lsMaxLoops_def]; push_cast
  rw [natCast_ceil_eq_max_zero, natCast_ceil_eq_max_zero, max_max_max_comm, max_self]

/-- Accepted-parameter cap $\bar{\lambda}_N^0 = \rho^{\lceil N / 2 \rceil}\lambda_{-1}^0$. -/
noncomputable def lsLamMax0 (ρ L₀ L₁ lam0Init lam1Init : ℝ) : ℝ :=
  ρ ^ ((lsMaxLoops ρ L₀ L₁ lam0Init lam1Init + 1) / 2) * lam0Init

theorem lsLamMax0_def (ρ L₀ L₁ lam0Init lam1Init : ℝ) :
    lsLamMax0 ρ L₀ L₁ lam0Init lam1Init =
      ρ ^ ((lsMaxLoops ρ L₀ L₁ lam0Init lam1Init + 1) / 2) * lam0Init := by rfl

/-- Accepted-parameter cap $\bar{\lambda}_N^1 = \rho^{\lceil N / 2 \rceil}\lambda_{-1}^1$. -/
noncomputable def lsLamMax1 (ρ L₀ L₁ lam0Init lam1Init : ℝ) : ℝ :=
  ρ ^ ((lsMaxLoops ρ L₀ L₁ lam0Init lam1Init + 1) / 2) * lam1Init

theorem lsLamMax1_def (ρ L₀ L₁ lam0Init lam1Init : ℝ) :
    lsLamMax1 ρ L₀ L₁ lam0Init lam1Init =
      ρ ^ ((lsMaxLoops ρ L₀ L₁ lam0Init lam1Init + 1) / 2) * lam1Init := by rfl

private lemma nat_ceil_div_two (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h1 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * ((n + 1) / 2) by omega)
    linarith
  · have h2 : (n : ℝ) / 2 ≤ (⌈(n : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : n ≤ 2 * ⌈(n : ℝ) / 2⌉₊ := by
      exact_mod_cast (show (n : ℝ) ≤ (2 * ⌈(n : ℝ) / 2⌉₊ : ℕ) by push_cast; linarith)
    omega

/-- Ceiling-exponent formula $\bar{\lambda}_N^0 = \rho^{\lceil N / 2 \rceil}\lambda_{-1}^0$. -/
theorem lsLamMax0_eq_ceil (ρ L₀ L₁ lam0Init lam1Init : ℝ) :
    lsLamMax0 ρ L₀ L₁ lam0Init lam1Init =
      ρ ^ ⌈(lsMaxLoops ρ L₀ L₁ lam0Init lam1Init : ℝ) / 2⌉₊ * lam0Init := by
  rw [lsLamMax0_def, nat_ceil_div_two]

/-- Ceiling-exponent formula $\bar{\lambda}_N^1 = \rho^{\lceil N / 2 \rceil}\lambda_{-1}^1$. -/
theorem lsLamMax1_eq_ceil (ρ L₀ L₁ lam0Init lam1Init : ℝ) :
    lsLamMax1 ρ L₀ L₁ lam0Init lam1Init =
      ρ ^ ⌈(lsMaxLoops ρ L₀ L₁ lam0Init lam1Init : ℝ) / 2⌉₊ * lam1Init := by
  rw [lsLamMax1_def, nat_ceil_div_two]

private def lsParamInv (ρ lam0Init lam1Init : ℝ) (t : ℕ) (p : ℝ × ℝ × Bool) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2 = decide (t % 2 = 1) ∧
    (ρ - 1) ^ ((t + 1) / 2) * lam0Init ≤ p.1 ∧ p.1 ≤ ρ ^ ((t + 1) / 2) * lam0Init ∧
    (ρ - 1) ^ (t / 2) * lam1Init ≤ p.2.1 ∧ p.2.1 ≤ ρ ^ (t / 2) * lam1Init

private lemma lsParamInv_zero {ρ lam0Init lam1Init : ℝ} (h0 : 0 < lam0Init) (h1 : 0 < lam1Init) :
    lsParamInv ρ lam0Init lam1Init 0 (lam0Init, lam1Init, false) := by
  refine ⟨h0, h1, rfl, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma lsParamInv_step {ρ s lam0Init lam1Init : ℝ} {t : ℕ} {p : ℝ × ℝ × Bool}
    (hρ : 2 < ρ) (hs : 0 ≤ s) (hinv : lsParamInv ρ lam0Init lam1Init t p) :
    lsParamInv ρ lam0Init lam1Init (t + 1) (lsParamStep ρ s p) := by
  rcases p with ⟨l0, l1, tog⟩
  rcases hinv with ⟨hl0, hl1, htog, hl0_lo, hl0_hi, hl1_lo, hl1_hi⟩
  dsimp only at hl0 hl1 htog hl0_lo hl0_hi hl1_lo hl1_hi; subst htog
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hb := lsParamStep_bounds (ρ := ρ) hl0 hl1 hs (decide (t % 2 = 1))
  rcases Nat.mod_two_eq_zero_or_one t with heven | hodd
  · rw [show decide (t % 2 = 1) = false by simp [heven]] at hb ⊢
    dsimp only [lsParamStep, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hb
    rcases hb with ⟨-, hq1_lo, hq1_hi, -⟩
    have hmod1 : (t + 1) % 2 = 1 := by omega
    have hdiv0 : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
    have hdiv1 : (t + 1) / 2 = t / 2 := by omega
    refine ⟨lt_of_lt_of_le (mul_pos hρ1 hl0) hq1_lo, hl1, by simp [hmod1], ?_, ?_,
      hdiv1 ▸ hl1_lo, hdiv1 ▸ hl1_hi⟩
    · rw [hdiv0, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hl0_lo hρ1.le).trans hq1_lo
    · rw [hdiv0, pow_succ', mul_assoc]
      exact hq1_hi.trans (mul_le_mul_of_nonneg_left hl0_hi hρ0.le)
  · rw [show decide (t % 2 = 1) = true by simp [hodd]] at hb ⊢
    dsimp only [lsParamStep, ↓reduceIte, Bool.not_true] at hb
    rcases hb with ⟨-, -, hq2_lo, hq2_hi⟩
    have hmod0 : (t + 1) % 2 = 0 := by omega
    have hdiv0 : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
    have hdiv1 : (t + 1) / 2 = t / 2 + 1 := by omega
    refine ⟨hl0, lt_of_lt_of_le (mul_pos hρ1 hl1) hq2_lo, by simp [hmod0],
      hdiv0 ▸ hl0_lo, hdiv0 ▸ hl0_hi, ?_, ?_⟩
    · rw [hdiv1, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hl1_lo hρ1.le).trans hq2_lo
    · rw [hdiv1, pow_succ', mul_assoc]
      exact hq2_hi.trans (mul_le_mul_of_nonneg_left hl1_hi hρ0.le)

private lemma lsParamInv_iter {ρ s lam0Init lam1Init : ℝ} {t : ℕ} {p : ℝ × ℝ × Bool}
    (hρ : 2 < ρ) (hs : 0 ≤ s) (hinv : lsParamInv ρ lam0Init lam1Init t p) (m : ℕ) :
    lsParamInv ρ lam0Init lam1Init (t + m) (lsParamIter ρ s p m) := by
  induction m with
  | zero => simpa using hinv
  | succ m ih => rw [lsParamIter_succ, ← Nat.add_assoc]; exact lsParamInv_step hρ hs ih

private lemma exp_nat_mul_eq_pow (x : ℝ) (n : ℕ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [add_mul, one_mul, Real.exp_add, pow_succ, ih]

private lemma le_pow_mul_of_ceil_le {ρ L lam : ℝ} {M : ℕ} (hρ : 2 < ρ) (hL : 0 ≤ L)
    (hlam : 0 < lam) (hM : ⌈Real.log (L / lam) / Real.log (ρ - 1)⌉₊ ≤ M) :
    L ≤ (ρ - 1) ^ M * lam := by
  have hρ1 : 1 < ρ - 1 := by linarith
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have : 0 < ρ - 1 := by linarith
    positivity
  · have hlog_le : Real.log (L / lam) ≤ (M : ℝ) * Real.log (ρ - 1) :=
      (div_le_iff₀ (Real.log_pos hρ1)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM))
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hL_pos hlam), exp_nat_mul_eq_pow,
      Real.exp_log (by linarith)] at hexp
    exact (div_le_iff₀ hlam).mp hexp

private lemma lsParamInv_bounds_of_le_maxLoops {ρ L₀ L₁ lam0Init lam1Init : ℝ} {t : ℕ}
    {p : ℝ × ℝ × Bool} (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hinv : lsParamInv ρ lam0Init lam1Init t p)
    (ht : t ≤ lsMaxLoops ρ L₀ L₁ lam0Init lam1Init) :
    (lam0Init ≤ p.1 ∧ p.1 ≤ lsLamMax0 ρ L₀ L₁ lam0Init lam1Init) ∧
      (lam1Init ≤ p.2.1 ∧ p.2.1 ≤ lsLamMax1 ρ L₀ L₁ lam0Init lam1Init) := by
  rcases hinv with ⟨-, -, -, hl0_lo, hl0_hi, hl1_lo, hl1_hi⟩
  have hρ1 : 1 ≤ ρ - 1 := by linarith
  have hρ_ge1 : 1 ≤ ρ := by linarith
  let N := lsMaxLoops ρ L₀ L₁ lam0Init lam1Init
  have hexp0 : (t + 1) / 2 ≤ (N + 1) / 2 := Nat.div_le_div_right (Nat.add_le_add_right ht 1)
  have hexp1 : t / 2 ≤ (N + 1) / 2 := Nat.div_le_div_right (ht.trans (Nat.le_succ N))
  refine ⟨⟨(le_mul_of_one_le_left hlam0.le (one_le_pow₀ hρ1)).trans hl0_lo, ?_⟩,
    ⟨(le_mul_of_one_le_left hlam1.le (one_le_pow₀ hρ1)).trans hl1_lo, ?_⟩⟩
  · rw [lsLamMax0_def]
    exact hl0_hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_ge1 hexp0) hlam0.le)
  · rw [lsLamMax1_def]
    exact hl1_hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_ge1 hexp1) hlam1.le)

private lemma ls_strong_bounded_of_step {V γ : ℕ → ℝ} {μ D : ℝ}
    (hV_nn : ∀ k, 0 ≤ V k) (hγ_nn : ∀ k, 0 ≤ γ k) (hμ : 0 < μ) (hD0 : 0 < D)
    (hstep : ∀ k, V (k + 1) ≤ (1 - 2 * γ k * μ * D / (2 * γ k * μ + D)) * V k) :
    ∀ k, V k ≤ V 0 := by
  intro k; induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hγk := hγ_nn k
    have hden : 0 < 2 * γ k * μ + D := by positivity
    have hdiv_nn : 0 ≤ 2 * γ k * μ * D / (2 * γ k * μ + D) := div_nonneg (by positivity) hden.le
    exact (hstep k).trans ((mul_le_of_le_one_left (hV_nn k) (by linarith)).trans ih)

private lemma ls_strong_linear_of_step {V γ : ℕ → ℝ} {ugamma μ D : ℝ}
    (hV_nn : ∀ k, 0 ≤ V k) (hug : 0 < ugamma) (hγ : ∀ k, ugamma ≤ γ k)
    (hμ : 0 < μ) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hstep : ∀ k, V (k + 1) ≤ (1 - 2 * γ k * μ * D / (2 * γ k * μ + D)) * V k) :
    ∀ k, V k ≤ (1 - 2 * ugamma * μ * D / (2 * ugamma * μ + D)) ^ k * V 0 := by
  let rate := 1 - 2 * ugamma * μ * D / (2 * ugamma * μ + D)
  have hden_u : 0 < 2 * ugamma * μ + D := by positivity
  have hrate_nn : 0 ≤ rate := by dsimp only [rate]; rw [sub_nonneg, div_le_one hden_u]; nlinarith
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hγk_pos : 0 < γ k := hug.trans_le (hγ k)
    have hden_k : 0 < 2 * γ k * μ + D := by positivity
    have hmono_frac : 2 * ugamma * μ * D / (2 * ugamma * μ + D) ≤
        2 * γ k * μ * D / (2 * γ k * μ + D) := by
      rw [div_le_div_iff₀ hden_u hden_k]
      have hprod : 0 ≤ 2 * μ * D ^ 2 * (γ k - ugamma) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (hγ k))
      linarith
    have hcoef_le : 1 - 2 * γ k * μ * D / (2 * γ k * μ + D) ≤ rate := by
      dsimp only [rate]; linarith
    calc
      V (k + 1) ≤ (1 - 2 * γ k * μ * D / (2 * γ k * μ + D)) * V k := hstep k
      _ ≤ rate * V k := mul_le_mul_of_nonneg_right hcoef_le (hV_nn k)
      _ ≤ rate * (rate ^ k * V 0) := mul_le_mul_of_nonneg_left ih hrate_nn
      _ = rate ^ (k + 1) * V 0 := by rw [pow_succ', mul_assoc]

end ScalarParamsAndCaps

section NormedConstants

variable {E : Type*} [NormedAddCommGroup E]

/-- Trial stepsize $\gamma(\lambda^0, \lambda^1) = \nu / (\lambda^0 + \lambda^1 \|F(x)\|)$ for
adaptive line-search Extragradient. -/
noncomputable def egLsTrialGamma (ν lam0 lam1 : ℝ) (F : E → E) (x : E) : ℝ :=
  ν / (lam0 + lam1 * ‖F x‖)

theorem egLsTrialGamma_def (ν lam0 lam1 : ℝ) (F : E → E) (x : E) :
    egLsTrialGamma ν lam0 lam1 F x = ν / (lam0 + lam1 * ‖F x‖) := by rfl

/-- `egLsTrialGamma` coincides with `egStepsize` at $\alpha = 1$. -/
theorem egLsTrialGamma_eq_egStepsize (ν lam0 lam1 : ℝ) (F : E → E) (x : E) :
    egLsTrialGamma ν lam0 lam1 F x = egStepsize 1 lam0 lam1 ν F x := by
  rw [egLsTrialGamma_def, egStepsize_of_eq_one rfl]

/-- Trial stepsize $\gamma(\lambda^0, \lambda^1) = \nu / ((\lambda^0 + \lambda^1
\|F(\hat{x}_{\mathrm{prev}})\|)\exp(\lambda^1 \|x - \hat{x}_{\mathrm{prev}}\|))$ for adaptive
line-search Past Extragradient. -/
noncomputable def pegLsTrialGamma (ν lam0 lam1 : ℝ) (F : E → E) (x xHatPrev : E) : ℝ :=
  ν / ((lam0 + lam1 * ‖F xHatPrev‖) * Real.exp (lam1 * ‖x - xHatPrev‖))

theorem pegLsTrialGamma_def (ν lam0 lam1 : ℝ) (F : E → E) (x xHatPrev : E) :
    pegLsTrialGamma ν lam0 lam1 F x xHatPrev =
      ν / ((lam0 + lam1 * ‖F xHatPrev‖) * Real.exp (lam1 * ‖x - xHatPrev‖)) := by rfl

/-- `pegLsTrialGamma` coincides with `pegStepsize` at $\alpha = 1$. -/
theorem pegLsTrialGamma_eq_pegStepsize (ν lam0 lam1 : ℝ) (F : E → E) (x xHatPrev : E) :
    pegLsTrialGamma ν lam0 lam1 F x xHatPrev = pegStepsize 1 lam0 lam1 ν F x xHatPrev := by
  rw [pegLsTrialGamma_def, pegStepsize_of_eq_one rfl]

/-- Uniform `EG-LS` stepsize lower bound
$\underline{\gamma} = \nu / (\bar{\lambda}_N^0 + \bar{\lambda}_N^1 (\|x_0 - x^*\|
(L_0 + L_1 \|F(x^*)\|) \exp(L_1 \|x_0 - x^*\|) + \|F(x^*)\|))$. -/
noncomputable def egLsLowerGamma (ρ L₀ L₁ ν lam0Init lam1Init : ℝ) (F : E → E)
    (x0 xStar : E) : ℝ :=
  ν / (lsLamMax0 ρ L₀ L₁ lam0Init lam1Init + lsLamMax1 ρ L₀ L₁ lam0Init lam1Init *
    (‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x0 - xStar‖) + ‖F xStar‖))

theorem egLsLowerGamma_def (ρ L₀ L₁ ν lam0Init lam1Init : ℝ) (F : E → E) (x0 xStar : E) :
    egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar =
      ν / (lsLamMax0 ρ L₀ L₁ lam0Init lam1Init + lsLamMax1 ρ L₀ L₁ lam0Init lam1Init *
        (‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x0 - xStar‖) + ‖F xStar‖)) := by
  rfl

/-- Expression of `egLsLowerGamma` in terms of `egM1`. -/
theorem egLsLowerGamma_eq_egM1 (ρ L₀ L₁ ν lam0Init lam1Init : ℝ) (F : E → E) (x0 xStar : E) :
    egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar =
      ν / (lsLamMax0 ρ L₀ L₁ lam0Init lam1Init +
        lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * egM1 L₀ L₁ F x0 xStar) := by
  rw [egLsLowerGamma_def, egM1_def, add_comm ‖F xStar‖]

/-- Capped step-difference constant $M = \min\{\|x_0 - x^*\|,
\nu^2 e^\nu / (\lambda_{-1}^1 (1 - \nu e^\nu))\}$ for `PEG-LS`. -/
noncomputable def pegLsCapM (ν lam1Init : ℝ) (x0 xStar : E) : ℝ :=
  min ‖x0 - xStar‖ (ν ^ 2 * Real.exp ν / (lam1Init * (1 - ν * Real.exp ν)))

theorem pegLsCapM_def (ν lam1Init : ℝ) (x0 xStar : E) :
    pegLsCapM ν lam1Init x0 xStar =
      min ‖x0 - xStar‖ (ν ^ 2 * Real.exp ν / (lam1Init * (1 - ν * Real.exp ν))) := by rfl

/-- Uniform `PEG-LS` stepsize lower bound
$\underline{\gamma} = \nu / ((\bar{\lambda}_N^0 + \bar{\lambda}_N^1 (\sqrt{2}\|x_0 - x^*\|
(L_0 + L_1 \|F(x^*)\|) \exp(\sqrt{2} L_1 \|x_0 - x^*\|) + \|F(x^*)\|))
\exp(\bar{\lambda}_N^1 M))$. -/
noncomputable def pegLsLowerGamma (ρ L₀ L₁ ν lam0Init lam1Init : ℝ) (F : E → E)
    (x0 xStar : E) : ℝ :=
  ν / ((lsLamMax0 ρ L₀ L₁ lam0Init lam1Init + lsLamMax1 ρ L₀ L₁ lam0Init lam1Init *
      (Real.sqrt 2 * ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) *
        Real.exp (Real.sqrt 2 * L₁ * ‖x0 - xStar‖) + ‖F xStar‖)) *
    Real.exp (lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * pegLsCapM ν lam1Init x0 xStar))

theorem pegLsLowerGamma_def (ρ L₀ L₁ ν lam0Init lam1Init : ℝ) (F : E → E) (x0 xStar : E) :
    pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar =
      ν / ((lsLamMax0 ρ L₀ L₁ lam0Init lam1Init + lsLamMax1 ρ L₀ L₁ lam0Init lam1Init *
          (Real.sqrt 2 * ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) *
            Real.exp (Real.sqrt 2 * L₁ * ‖x0 - xStar‖) + ‖F xStar‖)) *
        Real.exp (lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * pegLsCapM ν lam1Init x0 xStar)) := by rfl

/-- Expression of `pegLsLowerGamma` in terms of `pegM1` and `pegLsCapM`. -/
theorem pegLsLowerGamma_eq_pegM1 (ρ L₀ L₁ ν lam0Init lam1Init : ℝ) (F : E → E) (x0 xStar : E) :
    pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar =
      ν / ((lsLamMax0 ρ L₀ L₁ lam0Init lam1Init +
        lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * pegM1 L₀ L₁ F x0 xStar) *
        Real.exp (lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * pegLsCapM ν lam1Init x0 xStar)) := by
  rw [pegLsLowerGamma_def, pegM1_def]

end NormedConstants

/-! ### Adaptive Line-Search Extragradient (`EG-LS`) and Past Extragradient (`PEG-LS`) -/

section AdaptiveSequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def lsInnerStepsGen (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (ρ ν : ℝ) (F : E → E) (x xTilde : E) (γFn : ℝ → ℝ → ℝ)
    (p : ℝ × ℝ × Bool) : ℕ := by
  classical
  exact if h : ∃ m : ℕ,
      let q := lsParamIter ρ ‖F xTilde‖ p m
      let γ := γFn q.1 q.2.1
      let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xTilde)
      γ * ‖F xHat - F xTilde‖ ≤ ν * Real.exp ν * ‖xHat - xTilde‖
    then Nat.find h else 0

/-- Number of inner while-loop updates performed at an `EG-LS` outer iteration starting from
point `x` and parameter state `p`. -/
noncomputable def egLsInnerSteps (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (ρ ν : ℝ) (F : E → E) (x : E) (p : ℝ × ℝ × Bool) : ℕ :=
  lsInnerStepsGen U hne hcomp hconv ρ ν F x x (fun l0 l1 ↦ egLsTrialGamma ν l0 l1 F x) p

/-- Number of inner while-loop updates performed at a `PEG-LS` outer iteration starting from
points `(x, xHatPrev)` and parameter state `p`. -/
noncomputable def pegLsInnerSteps (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (ρ ν : ℝ) (F : E → E) (x xHatPrev : E) (p : ℝ × ℝ × Bool) : ℕ :=
  lsInnerStepsGen U hne hcomp hconv ρ ν F x xHatPrev
    (fun l0 l1 ↦ pegLsTrialGamma ν l0 l1 F x xHatPrev) p

section StateProjections

variable (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
  (ρ ν lam0Init lam1Init : ℝ) (F : E → E) (x0 : E)

/-- Pre-iteration state `(x_k, (lam0_{k-1}, lam1_{k-1}, toggle_{k-1}), totalLoops_k)` of
adaptive line-search Extragradient (`EG-LS`), initialized at
`(x0, (lam0Init, lam1Init, false), 0)`. -/
noncomputable def egLsState : ℕ → E × (ℝ × ℝ × Bool) × ℕ
  | 0 => (x0, (lam0Init, lam1Init, false), 0)
  | k + 1 =>
    let st := egLsState k
    let mk := egLsInnerSteps U hne hcomp hconv ρ ν F st.1 st.2.1
    let accP := lsParamIter ρ ‖F st.1‖ st.2.1 mk
    let γk := egLsTrialGamma ν accP.1 accP.2.1 F st.1
    let xHat := hilbertProjection U hne hcomp hconv (st.1 - γk • F st.1)
    (hilbertProjection U hne hcomp hconv (st.1 - γk • F xHat), accP, st.2.2 + mk)

/-- Primary iterate $x_k$ of adaptive line-search Extragradient (`EG-LS`). -/
noncomputable def egLsSeq (k : ℕ) : E :=
  (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k).1

@[simp] theorem egLsSeq_zero :
    egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 0 = x0 := by rfl

/-- Cumulative number of inner while-loop executions of `EG-LS` across iterations
$0, \dots, K - 1$. -/
noncomputable def egLsTotalLoops (K : ℕ) : ℕ :=
  (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K).2.2

@[simp] theorem egLsTotalLoops_zero :
    egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 0 = 0 := by rfl

theorem egLsTotalLoops_succ (k : ℕ) :
    egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) =
      egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k +
        egLsInnerSteps U hne hcomp hconv ρ ν F
          (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
          (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k).2.1 := by rfl

/-- `egLsTotalLoops` equals the sum of inner loop counts over $0, \dots, K - 1$. -/
theorem egLsTotalLoops_eq_sum (K : ℕ) :
    egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K =
      ∑ j ∈ Finset.range K, egLsInnerSteps U hne hcomp hconv ρ ν F
        (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 j)
        (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 j).2.1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [egLsTotalLoops_succ, Finset.sum_range_succ, ih]

/-- Accepted first Lipschitz estimate $\lambda_k^0$ at iteration $k$ of `EG-LS`. -/
noncomputable def egLsLam0 (k : ℕ) : ℝ :=
  (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1)).2.1.1

/-- Accepted second Lipschitz estimate $\lambda_k^1$ at iteration $k$ of `EG-LS`. -/
noncomputable def egLsLam1 (k : ℕ) : ℝ :=
  (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1)).2.1.2.1

/-- Alternation flag `toggle` after acceptance at iteration $k$ of `EG-LS`. -/
noncomputable def egLsToggle (k : ℕ) : Bool :=
  (egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1)).2.1.2.2

/-- Accepted stepsize $\gamma_k = \nu / (\lambda_k^0 + \lambda_k^1 \|F(x_k)\|)$ of `EG-LS`. -/
noncomputable def egLsGamma (k : ℕ) : ℝ :=
  egLsTrialGamma ν (egLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    (egLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    F (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)

theorem egLsGamma_def (k : ℕ) :
    egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k =
      egLsTrialGamma ν (egLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
        (egLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
        F (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k) := by rfl

/-- Accepted extrapolated half-step $\hat{x}_k = P_U(x_k - \gamma_k F(x_k))$ of `EG-LS`. -/
noncomputable def egLsExtrap (k : ℕ) : E :=
  hilbertProjection U hne hcomp hconv
    (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
      egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k •
        F (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k))

theorem egLsExtrap_def (k : ℕ) :
    egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k =
      hilbertProjection U hne hcomp hconv
        (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
          egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k •
            F (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)) := by rfl

theorem egLsSeq_succ (k : ℕ) :
    egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) =
      hilbertProjection U hne hcomp hconv
        (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
          egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k •
            F (egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)) := by rfl

/-- Every extrapolated `EG-LS` half-step $\hat{x}_k$ belongs to $U$. -/
theorem egLsExtrap_mem (k : ℕ) :
    egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k ∈ U := by
  rw [egLsExtrap_def]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Pre-iteration state `(x_k, xHatPrev_k, (lam0_{k-1}, lam1_{k-1}, toggle_{k-1}), totalLoops_k)`
of adaptive line-search Past Extragradient (`PEG-LS`), initialized at
`(x0, x0, (lam0Init, lam1Init, false), 0)`. -/
noncomputable def pegLsState : ℕ → E × E × (ℝ × ℝ × Bool) × ℕ
  | 0 => (x0, x0, (lam0Init, lam1Init, false), 0)
  | k + 1 =>
    let st := pegLsState k
    let mk := pegLsInnerSteps U hne hcomp hconv ρ ν F st.1 st.2.1 st.2.2.1
    let accP := lsParamIter ρ ‖F st.2.1‖ st.2.2.1 mk
    let γk := pegLsTrialGamma ν accP.1 accP.2.1 F st.1 st.2.1
    let xHat := hilbertProjection U hne hcomp hconv (st.1 - γk • F st.2.1)
    (hilbertProjection U hne hcomp hconv (st.1 - γk • F xHat), xHat, accP, st.2.2.2 + mk)

/-- Primary iterate $x_k$ of adaptive line-search Past Extragradient (`PEG-LS`). -/
noncomputable def pegLsSeq (k : ℕ) : E :=
  (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k).1

@[simp] theorem pegLsSeq_zero :
    pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 0 = x0 := by rfl

/-- Stored previous extrapolate $\hat{x}_{k-1}$ at step $k$ of `PEG-LS` ($\hat{x}_{-1} = x_0$). -/
noncomputable def pegLsPrevExtrap (k : ℕ) : E :=
  (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k).2.1

@[simp] theorem pegLsPrevExtrap_zero :
    pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 0 = x0 := by rfl

/-- Cumulative number of inner while-loop executions of `PEG-LS` across iterations
$0, \dots, K - 1$. -/
noncomputable def pegLsTotalLoops (K : ℕ) : ℕ :=
  (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K).2.2.2

@[simp] theorem pegLsTotalLoops_zero :
    pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 0 = 0 := by rfl

theorem pegLsTotalLoops_succ (k : ℕ) :
    pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) =
      pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k +
        pegLsInnerSteps U hne hcomp hconv ρ ν F
          (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
          (pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
          (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k).2.2.1 := by rfl

/-- `pegLsTotalLoops` equals the sum of inner loop counts over $0, \dots, K - 1$. -/
theorem pegLsTotalLoops_eq_sum (K : ℕ) :
    pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K =
      ∑ j ∈ Finset.range K, pegLsInnerSteps U hne hcomp hconv ρ ν F
        (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 j)
        (pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 j)
        (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 j).2.2.1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [pegLsTotalLoops_succ, Finset.sum_range_succ, ih]

/-- Accepted first Lipschitz estimate $\lambda_k^0$ at iteration $k$ of `PEG-LS`. -/
noncomputable def pegLsLam0 (k : ℕ) : ℝ :=
  (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1)).2.2.1.1

/-- Accepted second Lipschitz estimate $\lambda_k^1$ at iteration $k$ of `PEG-LS`. -/
noncomputable def pegLsLam1 (k : ℕ) : ℝ :=
  (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1)).2.2.1.2.1

/-- Alternation flag `toggle` after acceptance at iteration $k$ of `PEG-LS`. -/
noncomputable def pegLsToggle (k : ℕ) : Bool :=
  (pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1)).2.2.1.2.2

/-- Accepted stepsize $\gamma_k = \nu / ((\lambda_k^0 + \lambda_k^1 \|F(\hat{x}_{k-1})\|)
\exp(\lambda_k^1 \|x_k - \hat{x}_{k-1}\|))$ of `PEG-LS`. -/
noncomputable def pegLsGamma (k : ℕ) : ℝ :=
  pegLsTrialGamma ν (pegLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    (pegLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    F (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
      (pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)

theorem pegLsGamma_def (k : ℕ) :
    pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k =
      pegLsTrialGamma ν (pegLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
        (pegLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
        F (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
          (pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k) := by rfl

/-- Accepted extrapolate $\hat{x}_k = P_U(x_k - \gamma_k F(\hat{x}_{k-1}))$ of `PEG-LS`. -/
noncomputable def pegLsExtrap (k : ℕ) : E :=
  hilbertProjection U hne hcomp hconv
    (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
      pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k •
        F (pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k))

theorem pegLsExtrap_def (k : ℕ) :
    pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k =
      hilbertProjection U hne hcomp hconv
        (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
          pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k •
            F (pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)) := by rfl

@[simp] theorem pegLsPrevExtrap_succ (k : ℕ) :
    pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) =
      pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k := by rfl

theorem pegLsSeq_succ (k : ℕ) :
    pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) =
      hilbertProjection U hne hcomp hconv
        (pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
          pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k •
            F (pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)) := by rfl

/-- Every extrapolated `PEG-LS` iterate $\hat{x}_k$ belongs to $U$. -/
theorem pegLsExtrap_mem (k : ℕ) :
    pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k ∈ U := by
  rw [pegLsExtrap_def]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Lyapunov potential $R_k(y) = \|x_k - y\|^2 + \|x_k - \hat{x}_{k-1}\|^2$ for `PEG-LS`. -/
noncomputable def pegLsLyapunov (y : E) (k : ℕ) : ℝ :=
  ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k - y‖ ^ 2 +
    ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
      pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k‖ ^ 2

theorem pegLsLyapunov_def (y : E) (k : ℕ) :
    pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 y k =
      ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k - y‖ ^ 2 +
        ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
          pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k‖ ^ 2 := by rfl

@[simp] theorem pegLsLyapunov_zero (y : E) :
    pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 y 0 = ‖x0 - y‖ ^ 2 := by
  simp [pegLsLyapunov_def]

theorem pegLsLyapunov_succ (y : E) (k : ℕ) :
    pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 y (k + 1) =
      ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) - y‖ ^ 2 +
        ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 (k + 1) -
          pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k‖ ^ 2 := by
  simp [pegLsLyapunov_def]

end StateProjections

/-- Every primary `EG-LS` iterate belongs to $U$ whenever $x_0 \in U$. -/
theorem egLsSeq_mem {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    (ρ ν lam0Init lam1Init : ℝ) (F : E → E) {x0 : E} (hx0 : x0 ∈ U) (k : ℕ) :
    egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k ∈ U := by
  cases k with
  | zero => exact hx0
  | succ m => rw [egLsSeq_succ]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Every primary `PEG-LS` iterate belongs to $U$ whenever $x_0 \in U$. -/
theorem pegLsSeq_mem {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    (ρ ν lam0Init lam1Init : ℝ) (F : E → E) {x0 : E} (hx0 : x0 ∈ U) (k : ℕ) :
    pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k ∈ U := by
  cases k with
  | zero => exact hx0
  | succ m => rw [pegLsSeq_succ]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Every stored previous extrapolate $\hat{x}_{k-1}$ of `PEG-LS` belongs to $U$ whenever
$x_0 \in U$. -/
theorem pegLsPrevExtrap_mem {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (ρ ν lam0Init lam1Init : ℝ) (F : E → E) {x0 : E} (hx0 : x0 ∈ U) (k : ℕ) :
    pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k ∈ U := by
  cases k with
  | zero => exact hx0
  | succ m =>
    rw [pegLsPrevExtrap_succ]
    exact pegLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 m

/-! ### Finite Cumulative While-Loop Calls and Accepted Estimate Bounds -/

private lemma lsInnerStepsGen_spec_and_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E} {x xTilde : E}
    {γFn : ℝ → ℝ → ℝ} {t : ℕ} {p : ℝ × ℝ × Bool}
    (hρ : 2 < ρ) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hinv : lsParamInv ρ lam0Init lam1Init t p)
    (ht : t ≤ lsMaxLoops ρ L₀ L₁ lam0Init lam1Init)
    (hSuff : ∀ l0 l1 : ℝ, L₀ ≤ l0 → L₁ ≤ l1 →
      let γ := γFn l0 l1
      let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xTilde)
      γ * ‖F xHat - F xTilde‖ ≤ ν * Real.exp ν * ‖xHat - xTilde‖) :
    let m := lsInnerStepsGen U hne hcomp hconv ρ ν F x xTilde γFn p
    let q := lsParamIter ρ ‖F xTilde‖ p m
    let γ := γFn q.1 q.2.1
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xTilde)
    t + m ≤ lsMaxLoops ρ L₀ L₁ lam0Init lam1Init ∧
      lsParamInv ρ lam0Init lam1Init (t + m) q ∧
      γ * ‖F xHat - F xTilde‖ ≤ ν * Real.exp ν * ‖xHat - xTilde‖ := by
  classical
  let M := max ⌈Real.log (L₀ / lam0Init) / Real.log (ρ - 1)⌉₊
    ⌈Real.log (L₁ / lam1Init) / Real.log (ρ - 1)⌉₊
  have hN_eq : lsMaxLoops ρ L₀ L₁ lam0Init lam1Init = 2 * M := rfl
  let m' : ℕ := 2 * M - t
  have htm' : t + m' = 2 * M := Nat.add_sub_of_le (hN_eq ▸ ht)
  let q' := lsParamIter ρ ‖F xTilde‖ p m'
  have hinv' : lsParamInv ρ lam0Init lam1Init (2 * M) q' :=
    htm' ▸ lsParamInv_iter hρ (norm_nonneg _) hinv m'
  have hM0 : ⌈Real.log (L₀ / lam0Init) / Real.log (ρ - 1)⌉₊ ≤ M := le_max_left _ _
  have hM1 : ⌈Real.log (L₁ / lam1Init) / Real.log (ρ - 1)⌉₊ ≤ M := le_max_right _ _
  have hq'0 : L₀ ≤ q'.1 := by
    have hdiv : (2 * M + 1) / 2 = M := by omega
    exact (le_pow_mul_of_ceil_le hρ hL₀ hlam0 hM0).trans (hdiv ▸ hinv'.2.2.2.1)
  have hq'1 : L₁ ≤ q'.2.1 := by
    have hdiv : (2 * M) / 2 = M := by omega
    exact (le_pow_mul_of_ceil_le hρ hL₁ hlam1 hM1).trans (hdiv ▸ hinv'.2.2.2.2.2.1)
  let P : ℕ → Prop := fun m ↦
    let q := lsParamIter ρ ‖F xTilde‖ p m
    let γ := γFn q.1 q.2.1
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xTilde)
    γ * ‖F xHat - F xTilde‖ ≤ ν * Real.exp ν * ‖xHat - xTilde‖
  have hm'P : P m' := hSuff q'.1 q'.2.1 hq'0 hq'1
  have hex : ∃ m : ℕ, P m := ⟨m', hm'P⟩
  have hm_eq : lsInnerStepsGen U hne hcomp hconv ρ ν F x xTilde γFn p = Nat.find hex := by
    dsimp only [lsInnerStepsGen, P]; split_ifs with h
    · rfl
    · exact (h hex).elim
  have hm_le : Nat.find hex ≤ m' := Nat.find_min' hex hm'P
  refine ⟨by rw [hm_eq, hN_eq]; omega,
    hm_eq ▸ lsParamInv_iter hρ (norm_nonneg _) hinv (Nat.find hex),
    by simpa [P, hm_eq] using Nat.find_spec hex⟩

private lemma egLsState_inv {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U) (hρ : 2 < ρ) (hν : 0 ≤ ν)
    (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (k : ℕ) :
    let st := egLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    st.2.2 ≤ lsMaxLoops ρ L₀ L₁ lam0Init lam1Init ∧
      lsParamInv ρ lam0Init lam1Init st.2.2 st.2.1 := by
  induction k with
  | zero => exact ⟨Nat.zero_le _, lsParamInv_zero hlam0 hlam1⟩
  | succ k ih =>
    let xk := egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    have hs := lsInnerStepsGen_spec_and_le hne hcomp hconv hρ hF.L0_nonneg hF.L1_nonneg
      hlam0 hlam1 ih.2 ih.1 (x := xk) (xTilde := xk)
      (γFn := fun l0 l1 ↦ egLsTrialGamma ν l0 l1 F xk)
      fun l0 l1 hl0 hl1 ↦ eg_one_step_lip_bound hne hcomp hconv hF
        (egLsSeq_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k) hl0 hl1 hν
    exact ⟨hs.1, hs.2.1⟩

/-- Finite cumulative while-loop calls, accepted parameter bounds, and step-acceptance guarantee
for `EG-LS` on $1$-symmetric $(L_0, L_1)$-Lipschitz operators. -/
theorem egLs_finite_while_loops {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hν : 0 ≤ ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) :
    let l0 := egLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let l1 := egLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let γSeq := egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xHatSeq := egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xSeq := egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    (∀ K : ℕ, egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K ≤
        lsMaxLoops ρ L₀ L₁ lam0Init lam1Init) ∧
      (∀ k : ℕ, (lam0Init ≤ l0 k ∧ l0 k ≤ lsLamMax0 ρ L₀ L₁ lam0Init lam1Init) ∧
        (lam1Init ≤ l1 k ∧ l1 k ≤ lsLamMax1 ρ L₀ L₁ lam0Init lam1Init) ∧
        γSeq k * ‖F (xHatSeq k) - F (xSeq k)‖ ≤ ν * Real.exp ν * ‖xHatSeq k - xSeq k‖) := by
  refine ⟨fun K ↦ (egLsState_inv hne hcomp hconv hF hx0 hρ hν hlam0 hlam1 K).1, fun k ↦ ?_⟩
  rcases egLsState_inv hne hcomp hconv hF hx0 hρ hν hlam0 hlam1 k with ⟨ht_le, hinv⟩
  let xk := egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  have hs := lsInnerStepsGen_spec_and_le hne hcomp hconv hρ hF.L0_nonneg hF.L1_nonneg
    hlam0 hlam1 hinv ht_le (x := xk) (xTilde := xk)
    (γFn := fun l0 l1 ↦ egLsTrialGamma ν l0 l1 F xk)
    fun l0 l1 hl0 hl1 ↦ eg_one_step_lip_bound hne hcomp hconv hF
      (egLsSeq_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k) hl0 hl1 hν
  have hbds := lsParamInv_bounds_of_le_maxLoops hρ hlam0 hlam1 hs.2.1 hs.1
  exact ⟨hbds.1, hbds.2, hs.2.2⟩

/-- Cumulative while-loop calls of `EG-LS` over $K$ outer iterations are at most `lsMaxLoops`. -/
theorem egLsTotalLoops_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hν : 0 ≤ ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (K : ℕ) :
    egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K ≤
      lsMaxLoops ρ L₀ L₁ lam0Init lam1Init :=
  (egLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν hlam0 hlam1).1 K

/-- Over $K$ outer iterations of `EG-LS`, total operator evaluations $2 K + \mathrm{totalLoops}_K$
are at most $2 K + N$. -/
theorem egLs_operator_evals_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hν : 0 ≤ ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (K : ℕ) :
    2 * K + egLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K ≤
      2 * K + lsMaxLoops ρ L₀ L₁ lam0Init lam1Init :=
  Nat.add_le_add_left (egLsTotalLoops_le hne hcomp hconv hF hx0 hρ hν hlam0 hlam1 K) (2 * K)

private lemma pegLsState_inv {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U) (hρ : 2 < ρ) (hν : 0 ≤ ν)
    (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (k : ℕ) :
    let st := pegLsState U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    st.2.2.2 ≤ lsMaxLoops ρ L₀ L₁ lam0Init lam1Init ∧
      lsParamInv ρ lam0Init lam1Init st.2.2.2 st.2.2.1 := by
  induction k with
  | zero => exact ⟨Nat.zero_le _, lsParamInv_zero hlam0 hlam1⟩
  | succ k ih =>
    let xk := pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    let xPrev := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    have hs := lsInnerStepsGen_spec_and_le hne hcomp hconv hρ hF.L0_nonneg hF.L1_nonneg
      hlam0 hlam1 ih.2 ih.1 (x := xk) (xTilde := xPrev)
      (γFn := fun l0 l1 ↦ pegLsTrialGamma ν l0 l1 F xk xPrev)
      fun l0 l1 hl0 hl1 ↦ peg_one_step_lip_bound hne hcomp hconv hF
        (pegLsPrevExtrap_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k) xk hl0 hl1 hν
    exact ⟨hs.1, hs.2.1⟩

/-- Finite cumulative while-loop calls, accepted parameter bounds, and step-acceptance guarantee
for `PEG-LS` on $1$-symmetric $(L_0, L_1)$-Lipschitz operators. -/
theorem pegLs_finite_while_loops {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hν : 0 ≤ ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) :
    let l0 := pegLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let l1 := pegLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let γSeq := pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xHatSeq := pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xPrevSeq := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    (∀ K : ℕ, pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K ≤
        lsMaxLoops ρ L₀ L₁ lam0Init lam1Init) ∧
      (∀ k : ℕ, (lam0Init ≤ l0 k ∧ l0 k ≤ lsLamMax0 ρ L₀ L₁ lam0Init lam1Init) ∧
        (lam1Init ≤ l1 k ∧ l1 k ≤ lsLamMax1 ρ L₀ L₁ lam0Init lam1Init) ∧
        γSeq k * ‖F (xHatSeq k) - F (xPrevSeq k)‖ ≤
          ν * Real.exp ν * ‖xHatSeq k - xPrevSeq k‖) := by
  refine ⟨fun K ↦ (pegLsState_inv hne hcomp hconv hF hx0 hρ hν hlam0 hlam1 K).1, fun k ↦ ?_⟩
  rcases pegLsState_inv hne hcomp hconv hF hx0 hρ hν hlam0 hlam1 k with ⟨ht_le, hinv⟩
  let xk := pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  let xPrev := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  have hs := lsInnerStepsGen_spec_and_le hne hcomp hconv hρ hF.L0_nonneg hF.L1_nonneg
    hlam0 hlam1 hinv ht_le (x := xk) (xTilde := xPrev)
    (γFn := fun l0 l1 ↦ pegLsTrialGamma ν l0 l1 F xk xPrev)
    fun l0 l1 hl0 hl1 ↦ peg_one_step_lip_bound hne hcomp hconv hF
      (pegLsPrevExtrap_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k) xk hl0 hl1 hν
  have hbds := lsParamInv_bounds_of_le_maxLoops hρ hlam0 hlam1 hs.2.1 hs.1
  exact ⟨hbds.1, hbds.2, hs.2.2⟩

/-- Cumulative while-loop calls of `PEG-LS` over $K$ outer iterations are at most `lsMaxLoops`. -/
theorem pegLsTotalLoops_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hν : 0 ≤ ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (K : ℕ) :
    pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K ≤
      lsMaxLoops ρ L₀ L₁ lam0Init lam1Init :=
  (pegLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν hlam0 hlam1).1 K

/-- Over $K$ outer iterations of `PEG-LS`, total operator evaluations
$K + \mathrm{totalLoops}_K + 1$ are at most $K + N + 1$. -/
theorem pegLs_operator_evals_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hν : 0 ≤ ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (K : ℕ) :
    K + pegLsTotalLoops U hne hcomp hconv ρ ν lam0Init lam1Init F x0 K + 1 ≤
      K + lsMaxLoops ρ L₀ L₁ lam0Init lam1Init + 1 := by
  have h := pegLsTotalLoops_le hne hcomp hconv hF hx0 hρ hν hlam0 hlam1 K; omega

/-! ### Stepsize Lower Bounds and Convergence of `EG-LS` and `PEG-LS` -/

private lemma norm_F_le_of_dist_le {U : Set E} (hconv : Convex ℝ U) {L₀ L₁ R : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {u xStar : E} (hu : u ∈ U) (hxStar : xStar ∈ U)
    (hdist : ‖u - xStar‖ ≤ R) :
    ‖F u‖ ≤ R * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) + ‖F xStar‖ := by
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
  have hexp : Real.exp (L₁ * ‖u - xStar‖) ≤ Real.exp (L₁ * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hL₁)
  have hmul : (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖u - xStar‖) * ‖u - xStar‖ ≤
      (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) * R :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hdist (norm_nonneg _)
      (by positivity)
  exact (hF.norm_le_exp hconv hu hxStar).trans (by linarith)

/-- Uniform positivity and stepsize lower bound $\gamma_k \ge \underline{\gamma} > 0$ for `EG-LS`
whenever $\|x_k - x^*\| \le \|x_0 - x^*\|$ for all $k$. -/
theorem egLs_gamma_lower_bound {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 xStar : E} (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hρ : 2 < ρ) (hν : 0 < ν) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hbdd : ∀ k : ℕ,
      ‖egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k - xStar‖ ≤ ‖x0 - xStar‖) :
    0 < egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar ∧
      ∀ k : ℕ, egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar ≤
        egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k := by
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg; have hρ_pos : 0 < ρ := by linarith
  have hmax0_pos : 0 < lsLamMax0 ρ L₀ L₁ lam0Init lam1Init := by rw [lsLamMax0_def]; positivity
  have hmax1_nn : 0 ≤ lsLamMax1 ρ L₀ L₁ lam0Init lam1Init := by rw [lsLamMax1_def]; positivity
  let MF := ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x0 - xStar‖) + ‖F xStar‖
  have hMF_nn : 0 ≤ MF := by dsimp only [MF]; positivity
  refine ⟨by rw [egLsLowerGamma_def]; exact div_pos hν (by positivity), fun k ↦ ?_⟩
  rcases (egLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν.le hlam0 hlam1).2 k with
    ⟨⟨hl0_lo, hl0_hi⟩, ⟨hl1_lo, hl1_hi⟩, -⟩
  have hxk := egLsSeq_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k
  have hFxk : ‖F (egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)‖ ≤ MF :=
    norm_F_le_of_dist_le hconv hF hxk hxStar (hbdd k)
  have hl0_pos := hlam0.trans_le hl0_lo; have hl1_nn := hlam1.le.trans hl1_lo
  rw [egLsLowerGamma_def, egLsGamma_def, egLsTrialGamma_def]
  exact div_le_div_of_nonneg_left hν.le (by positivity)
    (add_le_add hl0_hi (mul_le_mul hl1_hi hFxk (norm_nonneg _) hmax1_nn))

/-- Ergodic $\mathcal{O}(K^{-1})$ restricted-gap convergence of `EG-LS` for monotone $1$-symmetric
$(L_0, L_1)$-Lipschitz variational inequalities when $\nu > 0$ and $\nu e^\nu < 1$. -/
theorem egLs_monotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1) {K : ℕ} (hK : 0 < K) :
    let C := ν * Real.exp ν
    let γSeq := egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xHatSeq := egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xBar := ergodicAvg γSeq xHatSeq K
    let B := egRestrictedSet U xStar x0 C
    let ugamma := egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar
    xBar ∈ B ∧ restrictedGap F B xBar ≤
      (2 + 1 / Real.sqrt (1 - C ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 / (2 * ugamma * (K : ℝ)) := by
  intro C γSeq xHatSeq xBar B ugamma
  let xSeq := egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have h1C2 : 0 < 1 - C ^ 2 := by nlinarith
  have hfin := (egLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν0.le hlam0 hlam1).2
  have hγ_nn : ∀ k, 0 ≤ γSeq k := fun k ↦ by
    have hl0 := hlam0.trans_le (hfin k).1.1; have hl1 := hlam1.le.trans (hfin k).2.1.1
    dsimp only [γSeq]; rw [egLsGamma_def, egLsTrialGamma_def]; positivity
  have hpred : ∀ {y : E}, y ∈ U → ∀ k : ℕ, ‖xSeq (k + 1) - y‖ ^ 2 ≤
      ‖xSeq k - y‖ ^ 2 - (1 - C ^ 2) * ‖xSeq k - xHatSeq k‖ ^ 2 -
        2 * γSeq k * ⟪F y, xHatSeq k - y⟫ := fun hy k ↦ by
    have hbt := (hfin k).2.2
    rw [norm_sub_rev (egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)] at hbt
    exact eg_step_predescent_monotone hne hcomp hconv hmono hy (hγ_nn k) hbt
  have hdesc_star : ∀ k : ℕ, ‖xSeq (k + 1) - xStar‖ ^ 2 ≤
      ‖xSeq k - xStar‖ ^ 2 - (1 - C ^ 2) * ‖xSeq k - xHatSeq k‖ ^ 2 := fun k ↦ by
    have hp := hpred hsol.mem k
    have hvi := hsol.inner_nonneg (egLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    linarith [mul_nonneg (mul_nonneg zero_le_two (hγ_nn k)) hvi]
  have hsq_bdd : ∀ k : ℕ, ‖xSeq k - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
    intro k; induction k with
    | zero => simp [xSeq]
    | succ k ih =>
      linarith [hdesc_star k, show 0 ≤ (1 - C ^ 2) * ‖xSeq k - xHatSeq k‖ ^ 2 by positivity]
  have hnorm_bdd : ∀ k : ℕ, ‖xSeq k - xStar‖ ≤ ‖x0 - xStar‖ := fun k ↦
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq_bdd k)
  obtain ⟨hug_pos, hug_le⟩ := egLs_gamma_lower_bound hne hcomp hconv hF hx0 hsol.mem
    hρ hν0 hlam0 hlam1 hnorm_bdd
  let s := Real.sqrt (1 - C ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1C2
  have hxHat_memB : ∀ k : ℕ, xHatSeq k ∈ B := fun k ↦ by
    rw [mem_egRestrictedSet_iff]
    refine ⟨egLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k, ?_⟩
    have hdiff_sq : ‖xSeq k - xHatSeq k‖ ^ 2 ≤ (‖x0 - xStar‖ / s) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1C2.le, le_div_iff₀ h1C2]
      linarith [hdesc_star k, hsq_bdd k, sq_nonneg ‖xSeq (k + 1) - xStar‖]
    have hdiff_le : ‖xSeq k - xHatSeq k‖ ≤ ‖x0 - xStar‖ / s :=
      nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hdiff_sq)
    have htri : ‖xHatSeq k - xStar‖ ≤ (1 + 1 / s) * ‖x0 - xStar‖ := by
      calc ‖xHatSeq k - xStar‖ = ‖(xSeq k - xStar) + (xHatSeq k - xSeq k)‖ := by abel_nf
        _ ≤ ‖xSeq k - xStar‖ + ‖xSeq k - xHatSeq k‖ := by
          simpa [norm_sub_rev (xHatSeq k)] using norm_add_le (xSeq k - xStar) (xHatSeq k - xSeq k)
        _ ≤ ‖x0 - xStar‖ + ‖x0 - xStar‖ / s := add_le_add (hnorm_bdd k) hdiff_le
        _ = (1 + 1 / s) * ‖x0 - xStar‖ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by dsimp only [s]; ring)
  have hsum_pos : 0 < ∑ k ∈ Finset.range K, γSeq k :=
    lt_of_lt_of_le (show 0 < (K : ℝ) * ugamma by positivity)
      (by simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hug_le k)
  have hxBar_mem : xBar ∈ B := ergodicAvg_mem_of_convex (convex_egRestrictedSet hconv xStar x0 C)
    (fun k _ ↦ hγ_nn k) hsum_pos (fun k _ ↦ hxHat_memB k)
  refine ⟨hxBar_mem, ?_⟩
  let M_sup := (2 + 1 / s) ^ 2 * ‖x0 - xStar‖ ^ 2 / 2
  have htel_bound : ∀ y ∈ B, ∑ k ∈ Finset.range K, γSeq k * ⟪F y, xHatSeq k - y⟫ ≤ M_sup := by
    intro y hyB; rcases mem_egRestrictedSet_iff.mp hyB with ⟨hyU, hy_rad⟩
    have hsum_step : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, γSeq k * ⟪F y, xHatSeq k - y⟫ ≤
        ‖x0 - y‖ ^ 2 - ‖xSeq m - y‖ ^ 2 := by
      intro m; induction m with
      | zero => simp [xSeq]
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hpred hyU m, show 0 ≤ (1 - C ^ 2) * ‖xSeq m - xHatSeq m‖ ^ 2 by positivity]
    have hy_norm : ‖y - xStar‖ ≤ (1 + 1 / s) * ‖x0 - xStar‖ :=
      nonneg_le_nonneg_of_sq_le_sq (by positivity)
        (by simpa [sq] using hy_rad.trans_eq (show (1 + 1 / Real.sqrt (1 - C ^ 2)) ^ 2 *
          ‖x0 - xStar‖ ^ 2 = ((1 + 1 / s) * ‖x0 - xStar‖) ^ 2 by dsimp only [s]; ring))
    have hx0y : ‖x0 - y‖ ≤ (2 + 1 / s) * ‖x0 - xStar‖ := by
      calc ‖x0 - y‖ = ‖(x0 - xStar) + (xStar - y)‖ := by abel_nf
        _ ≤ ‖x0 - xStar‖ + ‖y - xStar‖ := by
          simpa [norm_sub_rev xStar y] using norm_add_le (x0 - xStar) (xStar - y)
        _ ≤ (2 + 1 / s) * ‖x0 - xStar‖ := by linarith
    have hx0y_sq : ‖x0 - y‖ ^ 2 ≤ (2 + 1 / s) ^ 2 * ‖x0 - xStar‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hx0y 2).trans_eq (by ring)
    dsimp only [M_sup]; linarith [hsum_step K, sq_nonneg ‖xSeq K - y‖]
  exact (restrictedGap_ergodicAvg_le hK hug_pos (fun k _ ↦ hug_le k) hxBar_mem
    htel_bound).trans_eq (by dsimp only [M_sup, s]; ring)

/-- Linear convergence of `EG-LS` in $\|x_k - x^*\|^2$ for $\mu$-strongly monotone $1$-symmetric
$(L_0, L_1)$-Lipschitz variational inequalities when $\nu > 0$ and $\nu e^\nu < 1$. -/
theorem egLs_stronglyMonotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ μ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1) :
    let ugamma := egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar
    let D := 1 - ν ^ 2 * Real.exp (2 * ν)
    ∀ k : ℕ, ‖egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k - xStar‖ ^ 2 ≤
      (1 - 2 * ugamma * μ * D / (2 * ugamma * μ + D)) ^ k * ‖x0 - xStar‖ ^ 2 := by
  intro ugamma D
  let C := ν * Real.exp ν
  let xSeq := egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  let γSeq := egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  let xHatSeq := egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  have hC2_eq : C ^ 2 = ν ^ 2 * Real.exp (2 * ν) := by
    dsimp only [C]; rw [mul_pow, sq (Real.exp ν), ← Real.exp_add, two_mul]
  have hD_eq : D = 1 - C ^ 2 := by dsimp only [D]; rw [hC2_eq]
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hD_pos : 0 < D := by rw [hD_eq]; nlinarith
  have hD_le1 : D ≤ 1 := by
    dsimp only [D]; linarith [show 0 ≤ ν ^ 2 * Real.exp (2 * ν) by positivity]
  have hfin := (egLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν0.le hlam0 hlam1).2
  have hγ_pos : ∀ k, 0 < γSeq k := fun k ↦ by
    have hl0 := hlam0.trans_le (hfin k).1.1; have hl1 := hlam1.le.trans (hfin k).2.1.1
    dsimp only [γSeq]; rw [egLsGamma_def, egLsTrialGamma_def]; positivity
  have hstep : ∀ k : ℕ, ‖xSeq (k + 1) - xStar‖ ^ 2 ≤
      (1 - 2 * γSeq k * μ * D / (2 * γSeq k * μ + D)) * ‖xSeq k - xStar‖ ^ 2 := fun k ↦ by
    have hγk := hγ_pos k
    let β := 2 * γSeq k * μ / D
    have hβ_pos : 0 < β := by dsimp only [β]; positivity
    have hbt := (hfin k).2.2
    rw [norm_sub_rev (egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)] at hbt
    have hp : ‖xSeq (k + 1) - xStar‖ ^ 2 ≤ (1 - 2 * γSeq k * μ / (1 + β)) *
        ‖xSeq k - xStar‖ ^ 2 - (1 - C ^ 2 - 2 * γSeq k * μ / β) * ‖xSeq k - xHatSeq k‖ ^ 2 -
        2 * γSeq k * ⟪F xStar, xHatSeq k - xStar⟫ :=
      eg_step_predescent_strong hne hcomp hconv hsm hμ.le hsol.mem hγk.le hβ_pos hbt
    have hvi := hsol.inner_nonneg (egLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    have hmul_vi : 0 ≤ 2 * γSeq k * ⟪F xStar, xHatSeq k - xStar⟫ := by positivity
    have hden_pos : 0 < 2 * γSeq k * μ + D := by positivity
    have hterm2 : 1 - C ^ 2 - 2 * γSeq k * μ / β = 0 := by
      rw [← hD_eq]; dsimp only [β]; field_simp [hγk.ne', hμ.ne', hD_pos.ne']; ring
    have hcoef1 : 1 - 2 * γSeq k * μ / (1 + β) =
        1 - 2 * γSeq k * μ * D / (2 * γSeq k * μ + D) := by
      dsimp only [β]; field_simp [hD_pos.ne', hden_pos.ne']; ring
    rw [hterm2, zero_mul, sub_zero, hcoef1] at hp; linarith
  have hsq_bdd : ∀ k, ‖xSeq k - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
    simpa [xSeq] using ls_strong_bounded_of_step (V := fun k ↦ ‖xSeq k - xStar‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (fun k ↦ (hγ_pos k).le) hμ hD_pos hstep
  have hnorm_bdd : ∀ k, ‖xSeq k - xStar‖ ≤ ‖x0 - xStar‖ := fun k ↦
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq_bdd k)
  obtain ⟨hug_pos, hug_le⟩ := egLs_gamma_lower_bound hne hcomp hconv hF hx0 hsol.mem
    hρ hν0 hlam0 hlam1 hnorm_bdd
  simpa [xSeq] using ls_strong_linear_of_step (V := fun k ↦ ‖xSeq k - xStar‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hug_pos hug_le hμ hD_pos hD_le1 hstep

/-- Uniform step-difference bound $\|x_k - \hat{x}_{k-1}\| \le M$ for `PEG-LS` under bounded
Lyapunov potential $R_k(x^*) \le R_0(x^*)$ and $\nu e^\nu < 1$. -/
theorem pegLs_norm_sub_prevExtrap_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 xStar : E} (hx0 : x0 ∈ U)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1)
    (hbdd : ∀ k : ℕ, pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar k ≤
      pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar 0) (k : ℕ) :
    ‖pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k -
        pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k‖ ≤
      pegLsCapM ν lam1Init x0 xStar := by
  let xSeq := pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  let xPrevSeq := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  rw [pegLsCapM_def, le_min_iff]
  have hfin := (pegLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν0.le hlam0 hlam1).2
  constructor
  · have hR := hbdd k; rw [pegLsLyapunov_def, pegLsLyapunov_zero] at hR
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by simpa [sq] using (show ‖xSeq k - xPrevSeq k‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 by
        linarith [sq_nonneg ‖xSeq k - xStar‖]))
  · let C := ν * Real.exp ν
    have h1C : 0 < 1 - C := sub_pos.mpr hν1
    let B := ν ^ 2 * Real.exp ν / (lam1Init * (1 - C))
    induction k with
    | zero => simpa [B, C, xSeq, xPrevSeq] using (show 0 ≤ B by dsimp only [B]; positivity)
    | succ k ih =>
      rcases hfin k with ⟨⟨hl0_lo, -⟩, ⟨hl1_lo, -⟩, hbt⟩
      let xHat := pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
      let γk := pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
      have hl0_pos := hlam0.trans_le hl0_lo; have hl1_pos := hlam1.trans_le hl1_lo
      have hγk_nn : 0 ≤ γk := by
        dsimp only [γk]; rw [pegLsGamma_def, pegLsTrialGamma_def]; positivity
      have hstep1 : ‖xSeq (k + 1) - xHat‖ ≤ γk * ‖F xHat - F (xPrevSeq k)‖ := by
        dsimp only [xSeq]; rw [pegLsSeq_succ, pegLsExtrap_def]
        have hp := norm_hilbertProjection_sub_le hne hcomp hconv
          (xSeq k - γk • F xHat) (xSeq k - γk • F (xPrevSeq k))
        have hsub : (xSeq k - γk • F xHat) - (xSeq k - γk • F (xPrevSeq k)) =
            -(γk • (F xHat - F (xPrevSeq k))) := by rw [smul_sub]; abel
        rwa [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγk_nn] at hp
      have hstep2 : ‖xHat - xPrevSeq k‖ ≤ ‖xSeq k - xPrevSeq k‖ + γk * ‖F (xPrevSeq k)‖ := by
        have hxPrev := pegLsPrevExtrap_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k
        have hp := norm_hilbertProjection_sub_le hne hcomp hconv
          (xSeq k - γk • F (xPrevSeq k)) (xPrevSeq k)
        rw [hilbertProjection_eq_self hne hcomp hconv hxPrev,
          show xSeq k - γk • F (xPrevSeq k) - xPrevSeq k =
            (xSeq k - xPrevSeq k) - γk • F (xPrevSeq k) by abel] at hp
        exact hp.trans ((norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hγk_nn]))
      have hstep3 : γk * ‖F (xPrevSeq k)‖ ≤ ν / lam1Init := by
        dsimp only [γk]; rw [pegLsGamma_def, pegLsTrialGamma_def]
        let l0 := pegLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
        let l1 := pegLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
        have hd0 : 0 < l0 + l1 * ‖F (xPrevSeq k)‖ := by positivity
        have hden : 0 < (l0 + l1 * ‖F (xPrevSeq k)‖) * Real.exp (l1 * ‖xSeq k - xPrevSeq k‖) :=
          mul_pos hd0 (Real.exp_pos _)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden hlam1]
        have hp1 : lam1Init * ‖F (xPrevSeq k)‖ ≤ l0 + l1 * ‖F (xPrevSeq k)‖ := by
          nlinarith [norm_nonneg (F (xPrevSeq k))]
        have hp2 : l0 + l1 * ‖F (xPrevSeq k)‖ ≤
            (l0 + l1 * ‖F (xPrevSeq k)‖) * Real.exp (l1 * ‖xSeq k - xPrevSeq k‖) :=
          le_mul_of_one_le_right hd0.le (Real.one_le_exp (by positivity))
        nlinarith [hp1.trans hp2]
      have hrec_eq : C * (B + ν / lam1Init) = B := by
        dsimp only [B, C]; field_simp [hlam1.ne', h1C.ne']; ring
      rw [pegLsPrevExtrap_succ]
      exact (hstep1.trans hbt).trans ((mul_le_mul_of_nonneg_left
        (hstep2.trans (add_le_add ih hstep3)) (by positivity)).trans_eq hrec_eq)

/-- Uniform positivity and stepsize lower bound $\gamma_k \ge \underline{\gamma} > 0$ for `PEG-LS`
whenever $R_k(x^*) \le R_0(x^*)$ for all $k$ and $\nu e^\nu < 1$. -/
theorem pegLs_gamma_lower_bound {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x0 xStar : E} (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1)
    (hbdd : ∀ k : ℕ, pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar k ≤
      pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar 0) :
    0 < pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar ∧
      ∀ k : ℕ, pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar ≤
        pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k := by
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg; have hρ_pos : 0 < ρ := by linarith
  have hmax0_pos : 0 < lsLamMax0 ρ L₀ L₁ lam0Init lam1Init := by rw [lsLamMax0_def]; positivity
  have hmax1_nn : 0 ≤ lsLamMax1 ρ L₀ L₁ lam0Init lam1Init := by rw [lsLamMax1_def]; positivity
  let MF := Real.sqrt 2 * ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) *
    Real.exp (Real.sqrt 2 * L₁ * ‖x0 - xStar‖) + ‖F xStar‖
  have hMF_nn : 0 ≤ MF := by dsimp only [MF]; positivity
  have hden_max_pos : 0 < (lsLamMax0 ρ L₀ L₁ lam0Init lam1Init +
      lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * MF) *
      Real.exp (lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * pegLsCapM ν lam1Init x0 xStar) :=
    mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨by rw [pegLsLowerGamma_def]; exact div_pos hν0 hden_max_pos, fun k ↦ ?_⟩
  rcases (pegLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν0.le hlam0 hlam1).2 k with
    ⟨⟨hl0_lo, hl0_hi⟩, ⟨hl1_lo, hl1_hi⟩, -⟩
  let xk := pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  let xPrev := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  have hxPrev_mem := pegLsPrevExtrap_mem hne hcomp hconv ρ ν lam0Init lam1Init F hx0 k
  have hxPrev_dist : ‖xPrev - xStar‖ ≤ Real.sqrt 2 * ‖x0 - xStar‖ := by
    have hR := hbdd k; rw [pegLsLyapunov_def, pegLsLyapunov_zero] at hR
    have htwo := norm_add_sq_le_two_mul (xPrev - xk) (xk - xStar)
    rw [show (xPrev - xk) + (xk - xStar) = xPrev - xStar by abel, norm_sub_rev xPrev xk] at htwo
    have hsq : ‖xPrev - xStar‖ ^ 2 ≤ (Real.sqrt 2 * ‖x0 - xStar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  have hFxPrev : ‖F xPrev‖ ≤ MF :=
    (norm_F_le_of_dist_le hconv hF hxPrev_mem hxStar hxPrev_dist).trans_eq
      (by dsimp only [MF]; ring_nf)
  have hcap := pegLs_norm_sub_prevExtrap_le hne hcomp hconv hF hx0 hρ hlam0 hlam1 hν0 hν1 hbdd k
  let l0 := pegLsLam0 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  let l1 := pegLsLam1 U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
  have hl0_pos := hlam0.trans_le hl0_lo; have hl1_nn := hlam1.le.trans hl1_lo
  have hd0_pos : 0 < l0 + l1 * ‖F xPrev‖ := by positivity
  have hd0_le : l0 + l1 * ‖F xPrev‖ ≤
      lsLamMax0 ρ L₀ L₁ lam0Init lam1Init + lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * MF :=
    add_le_add hl0_hi (mul_le_mul hl1_hi hFxPrev (norm_nonneg _) hmax1_nn)
  have hexp_le : Real.exp (l1 * ‖xk - xPrev‖) ≤
      Real.exp (lsLamMax1 ρ L₀ L₁ lam0Init lam1Init * pegLsCapM ν lam1Init x0 xStar) :=
    Real.exp_le_exp.mpr (mul_le_mul hl1_hi hcap (norm_nonneg _) hmax1_nn)
  rw [pegLsLowerGamma_def, pegLsGamma_def, pegLsTrialGamma_def]
  exact div_le_div_of_nonneg_left hν0.le (mul_pos hd0_pos (Real.exp_pos _))
    (mul_le_mul hd0_le hexp_le (Real.exp_nonneg _) (by positivity))

/-- Ergodic $\mathcal{O}(K^{-1})$ restricted-gap convergence of `PEG-LS` for monotone
$1$-symmetric $(L_0, L_1)$-Lipschitz variational inequalities when $\nu > 0$ and
$\nu e^\nu \le 1 / 2$. -/
theorem pegLs_monotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν_half : ν * Real.exp ν ≤ 1 / 2) {K : ℕ} (hK : 0 < K) :
    let γSeq := pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xHatSeq := pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
    let xBar := ergodicAvg γSeq xHatSeq K
    let B := pegRestrictedSet U xStar x0
    let ugamma := pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar
    xBar ∈ B ∧ restrictedGap F B xBar ≤
      (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 / (2 * ugamma * (K : ℝ)) := by
  intro γSeq xHatSeq xBar B ugamma
  let C := ν * Real.exp ν
  let xSeq := pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  let xPrevSeq := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  let R := pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have h1_4C2 : 0 ≤ 1 - 4 * C ^ 2 := by nlinarith
  have hν1 : ν * Real.exp ν < 1 := by linarith
  have hfin := (pegLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν0.le hlam0 hlam1).2
  have hγ_nn : ∀ k, 0 ≤ γSeq k := fun k ↦ by
    have hl0 := hlam0.trans_le (hfin k).1.1; have hl1 := hlam1.le.trans (hfin k).2.1.1
    dsimp only [γSeq]; rw [pegLsGamma_def, pegLsTrialGamma_def]; positivity
  have hpred : ∀ {y : E}, y ∈ U → ∀ k : ℕ, R y (k + 1) ≤ R y k -
      (1 - 4 * C ^ 2) * ‖xSeq k - xHatSeq k‖ ^ 2 -
      (1 - 4 * C ^ 2) * ‖xSeq k - xPrevSeq k‖ ^ 2 -
      2 * γSeq k * ⟪F y, xHatSeq k - y⟫ := fun hy k ↦ by
    dsimp only [R]; rw [pegLsLyapunov_succ, pegLsLyapunov_def]
    exact peg_step_predescent_monotone hne hcomp hconv hmono hy (hγ_nn k) (hfin k).2.2
  have hnn_pair : ∀ k, 0 ≤ (1 - 4 * C ^ 2) * ‖xSeq k - xHatSeq k‖ ^ 2 +
      (1 - 4 * C ^ 2) * ‖xSeq k - xPrevSeq k‖ ^ 2 := fun _ ↦ by positivity
  have hR_bdd : ∀ k : ℕ, R xStar k ≤ R xStar 0 := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hvi := hsol.inner_nonneg
        (pegLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
      linarith [hpred hsol.mem k, hnn_pair k, mul_nonneg (mul_nonneg zero_le_two (hγ_nn k)) hvi]
  obtain ⟨hug_pos, hug_le⟩ := pegLs_gamma_lower_bound hne hcomp hconv hF hx0 hsol.mem
    hρ hlam0 hlam1 hν0 hν1 hR_bdd
  have hxHat_memB : ∀ k : ℕ, xHatSeq k ∈ B := fun k ↦ by
    rw [mem_pegRestrictedSet_iff]
    refine ⟨pegLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k, ?_⟩
    have hRk1 := hR_bdd (k + 1)
    dsimp only [R] at hRk1; rw [pegLsLyapunov_succ, pegLsLyapunov_zero] at hRk1
    have htwo := norm_add_sq_le_two_mul (xHatSeq k - xSeq (k + 1)) (xSeq (k + 1) - xStar)
    rw [show (xHatSeq k - xSeq (k + 1)) + (xSeq (k + 1) - xStar) = xHatSeq k - xStar by abel,
      norm_sub_rev (xHatSeq k) (xSeq (k + 1))] at htwo
    linarith
  have hsum_pos : 0 < ∑ k ∈ Finset.range K, γSeq k :=
    lt_of_lt_of_le (show 0 < (K : ℝ) * ugamma by positivity)
      (by simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hug_le k)
  have hxBar_mem : xBar ∈ B := ergodicAvg_mem_of_convex (convex_pegRestrictedSet hconv xStar x0)
    (fun k _ ↦ hγ_nn k) hsum_pos (fun k _ ↦ hxHat_memB k)
  refine ⟨hxBar_mem, ?_⟩
  let M_sup := (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 / 2
  have htel_bound : ∀ y ∈ B, ∑ k ∈ Finset.range K, γSeq k * ⟪F y, xHatSeq k - y⟫ ≤ M_sup := by
    intro y hyB; rcases mem_pegRestrictedSet_iff.mp hyB with ⟨hyU, hy_rad⟩
    have hsum_step : ∀ m : ℕ,
        2 * ∑ k ∈ Finset.range m, γSeq k * ⟪F y, xHatSeq k - y⟫ ≤ R y 0 - R y m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith [hpred hyU m, hnn_pair m]
    have hy_norm : ‖y - xStar‖ ≤ Real.sqrt 2 * ‖x0 - xStar‖ :=
      nonneg_le_nonneg_of_sq_le_sq (by positivity)
        (by simpa [sq] using (show ‖y - xStar‖ ^ 2 ≤ (Real.sqrt 2 * ‖x0 - xStar‖) ^ 2 by
          rw [mul_pow, Real.sq_sqrt zero_le_two]; exact hy_rad))
    have hx0y : ‖x0 - y‖ ≤ (1 + Real.sqrt 2) * ‖x0 - xStar‖ := by
      calc ‖x0 - y‖ = ‖(x0 - xStar) + (xStar - y)‖ := by abel_nf
        _ ≤ ‖x0 - xStar‖ + ‖y - xStar‖ := by
          simpa [norm_sub_rev xStar y] using norm_add_le (x0 - xStar) (xStar - y)
        _ ≤ (1 + Real.sqrt 2) * ‖x0 - xStar‖ := by linarith
    have hx0y_sq : ‖x0 - y‖ ^ 2 ≤ (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hx0y 2).trans_eq (by
        rw [mul_pow]; congr 1; nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)])
    have hR0 : R y 0 = ‖x0 - y‖ ^ 2 := pegLsLyapunov_zero _ _ _ _ _ _ _ _ _ _ _
    have hRK_nn : 0 ≤ R y K := by dsimp only [R]; rw [pegLsLyapunov_def]; positivity
    dsimp only [M_sup]; linarith [hsum_step K]
  exact (restrictedGap_ergodicAvg_le hK hug_pos (fun k _ ↦ hug_le k) hxBar_mem
    htel_bound).trans_eq (by dsimp only [M_sup]; ring)

/-- Linear convergence of `PEG-LS` in $R_k = \|x_k - x^*\|^2 + \|x_k - \hat{x}_{k-1}\|^2$ for
$\mu$-strongly monotone $1$-symmetric $(L_0, L_1)$-Lipschitz variational inequalities when
$\nu > 0$ and $\nu e^\nu < 1 / 2$. -/
theorem pegLs_stronglyMonotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ μ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν_half : ν * Real.exp ν < 1 / 2) :
    let ugamma := pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar
    let D := 1 - 4 * ν ^ 2 * Real.exp (2 * ν)
    ∀ k : ℕ, pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar k ≤
      (1 - 2 * ugamma * μ * D / (2 * ugamma * μ + D)) ^ k *
        pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar 0 := by
  intro ugamma D
  let C := ν * Real.exp ν
  let R := fun k ↦ pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar k
  let γSeq := pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  let xHatSeq := pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0
  have h4C2_eq : 4 * C ^ 2 = 4 * ν ^ 2 * Real.exp (2 * ν) := by
    dsimp only [C]; rw [mul_pow, sq (Real.exp ν), ← Real.exp_add, two_mul, ← mul_assoc]
  have hD_eq : D = 1 - 4 * C ^ 2 := by dsimp only [D]; rw [h4C2_eq]
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hD_pos : 0 < D := by rw [hD_eq]; nlinarith
  have hD_le1 : D ≤ 1 := by
    dsimp only [D]; linarith [show 0 ≤ 4 * ν ^ 2 * Real.exp (2 * ν) by positivity]
  have hν1 : ν * Real.exp ν < 1 := by linarith
  have hfin := (pegLs_finite_while_loops hne hcomp hconv hF hx0 hρ hν0.le hlam0 hlam1).2
  have hR_nn : ∀ k, 0 ≤ R k := fun k ↦ by dsimp only [R]; rw [pegLsLyapunov_def]; positivity
  have hγ_pos : ∀ k, 0 < γSeq k := fun k ↦ by
    have hl0 := hlam0.trans_le (hfin k).1.1; have hl1 := hlam1.le.trans (hfin k).2.1.1
    dsimp only [γSeq]; rw [pegLsGamma_def, pegLsTrialGamma_def]; positivity
  have hstep : ∀ k : ℕ, R (k + 1) ≤ (1 - 2 * γSeq k * μ * D / (2 * γSeq k * μ + D)) * R k := by
    intro k
    have hγk := hγ_pos k
    let β := 2 * γSeq k * μ / D
    have hβ_pos : 0 < β := by dsimp only [β]; positivity
    let xk := pegLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    let xPrev := pegLsPrevExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k
    have hp : R (k + 1) ≤ (1 - 2 * γSeq k * μ / (1 + β)) * R k -
        (1 - 4 * C ^ 2 - 2 * γSeq k * μ / β) * ‖xk - xHatSeq k‖ ^ 2 +
        (4 * C ^ 2 - 1 + 2 * γSeq k * μ / (1 + β)) * ‖xk - xPrev‖ ^ 2 -
        2 * γSeq k * ⟪F xStar, xHatSeq k - xStar⟫ := by
      dsimp only [R]; rw [pegLsLyapunov_succ, pegLsLyapunov_def]
      exact peg_step_predescent_strong hne hcomp hconv hsm hμ.le hsol.mem hγk.le hβ_pos
        (hfin k).2.2
    have hvi := hsol.inner_nonneg (pegLsExtrap_mem U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k)
    have hmul_vi : 0 ≤ 2 * γSeq k * ⟪F xStar, xHatSeq k - xStar⟫ := by positivity
    have hden_pos : 0 < 2 * γSeq k * μ + D := by positivity
    have hterm2 : 1 - 4 * C ^ 2 - 2 * γSeq k * μ / β = 0 := by
      rw [← hD_eq]; dsimp only [β]; field_simp [hγk.ne', hμ.ne', hD_pos.ne']; ring
    have hcoef1 : 1 - 2 * γSeq k * μ / (1 + β) =
        1 - 2 * γSeq k * μ * D / (2 * γSeq k * μ + D) := by
      dsimp only [β]; field_simp [hD_pos.ne', hden_pos.ne']; ring
    have hcoef3 : 4 * C ^ 2 - 1 + 2 * γSeq k * μ / (1 + β) = -(D ^ 2 / (2 * γSeq k * μ + D)) := by
      rw [show 4 * C ^ 2 - 1 = -D by linarith]
      dsimp only [β]; field_simp [hD_pos.ne', hden_pos.ne']; ring
    have hprev_nonpos : (4 * C ^ 2 - 1 + 2 * γSeq k * μ / (1 + β)) * ‖xk - xPrev‖ ^ 2 ≤ 0 := by
      rw [hcoef3]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
    rw [hterm2, zero_mul, sub_zero, hcoef1] at hp; linarith
  have hR_bdd : ∀ k, R k ≤ R 0 :=
    ls_strong_bounded_of_step hR_nn (fun k ↦ (hγ_pos k).le) hμ hD_pos hstep
  obtain ⟨hug_pos, hug_le⟩ := pegLs_gamma_lower_bound hne hcomp hconv hF hx0 hsol.mem
    hρ hlam0 hlam1 hν0 hν1 hR_bdd
  exact ls_strong_linear_of_step hR_nn hug_pos hug_le hμ hD_pos hD_le1 hstep

/-! ### Main-Text Convergence Summary and $\alpha \in (0, 1]$ Extensions -/

/-- Unified convergence summary for adaptive line-search Extragradient (`EG-LS`) and Past
Extragradient (`PEG-LS`) in both monotone ($\mathcal{O}(K^{-1})$ restricted gap) and
$\mu$-strongly monotone (linear iterate/Lyapunov contraction) regimes. -/
theorem egLs_pegLs_convergence_summary {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init) (hν0 : 0 < ν) :
    let ueg := egLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar
    let upeg := pegLsLowerGamma ρ L₀ L₁ ν lam0Init lam1Init F x0 xStar
    (ν * Real.exp ν < 1 → ∀ K > 0,
      let xBar := ergodicAvg (egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0)
        (egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0) K
      let B := egRestrictedSet U xStar x0 (ν * Real.exp ν)
      xBar ∈ B ∧ restrictedGap F B xBar ≤
        (2 + 1 / Real.sqrt (1 - (ν * Real.exp ν) ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 /
          (2 * ueg * (K : ℝ))) ∧
    (ν * Real.exp ν ≤ 1 / 2 → ∀ K > 0,
      let xBar := ergodicAvg (pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0)
        (pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0) K
      let B := pegRestrictedSet U xStar x0
      xBar ∈ B ∧ restrictedGap F B xBar ≤
        (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 / (2 * upeg * (K : ℝ))) ∧
    (∀ μ > 0, IsStronglyMonotoneOperatorOn U μ F → ν * Real.exp ν < 1 → ∀ k : ℕ,
      let D := 1 - ν ^ 2 * Real.exp (2 * ν)
      ‖egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k - xStar‖ ^ 2 ≤
        (1 - 2 * ueg * μ * D / (2 * ueg * μ + D)) ^ k * ‖x0 - xStar‖ ^ 2) ∧
    (∀ μ > 0, IsStronglyMonotoneOperatorOn U μ F → ν * Real.exp ν < 1 / 2 → ∀ k : ℕ,
      let D := 1 - 4 * ν ^ 2 * Real.exp (2 * ν)
      pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar k ≤
        (1 - 2 * upeg * μ * D / (2 * upeg * μ + D)) ^ k *
          pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar 0) :=
  ⟨fun hν1 _ hK ↦ egLs_monotone_convergence hne hcomp hconv hF hmono hx0 hsol
      hρ hlam0 hlam1 hν0 hν1 hK,
    fun hν_half _ hK ↦ pegLs_monotone_convergence hne hcomp hconv hF hmono hx0 hsol
      hρ hlam0 hlam1 hν0 hν_half hK,
    fun _ hμ hsm hν1 k ↦ egLs_stronglyMonotone_convergence hne hcomp hconv hF hsm hμ hx0 hsol
      hρ hlam0 hlam1 hν0 hν1 k,
    fun _ hμ hsm hν_half k ↦ pegLs_stronglyMonotone_convergence hne hcomp hconv hF hsm hμ
      hx0 hsol hρ hlam0 hlam1 hν0 hν_half k⟩

/-- Extension of monotone `EG-LS` $\mathcal{O}(K^{-1})$ restricted-gap convergence to arbitrary
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators ($\alpha \in (0, 1]$) via reduction to
$1$-symmetric $(L_0 + L_1, L_1)$-Lipschitzness. -/
theorem egLs_monotone_of_alpha {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1) {K : ℕ} (hK : 0 < K) :
    let C := ν * Real.exp ν
    let xBar := ergodicAvg (egLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0)
      (egLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0) K
    let B := egRestrictedSet U xStar x0 C
    let ugamma := egLsLowerGamma ρ (L₀ + L₁) L₁ ν lam0Init lam1Init F x0 xStar
    xBar ∈ B ∧ restrictedGap F B xBar ≤
      (2 + 1 / Real.sqrt (1 - C ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 / (2 * ugamma * (K : ℝ)) :=
  egLs_monotone_convergence hne hcomp hconv (hF.to_one hconv) hmono hx0 hsol
    hρ hlam0 hlam1 hν0 hν1 hK

/-- Extension of $\mu$-strongly monotone `EG-LS` linear convergence to arbitrary
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators ($\alpha \in (0, 1]$) via reduction to
$1$-symmetric $(L_0 + L_1, L_1)$-Lipschitzness. -/
theorem egLs_stronglyMonotone_of_alpha {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α ρ L₀ L₁ μ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1) :
    let ugamma := egLsLowerGamma ρ (L₀ + L₁) L₁ ν lam0Init lam1Init F x0 xStar
    let D := 1 - ν ^ 2 * Real.exp (2 * ν)
    ∀ k : ℕ, ‖egLsSeq U hne hcomp hconv ρ ν lam0Init lam1Init F x0 k - xStar‖ ^ 2 ≤
      (1 - 2 * ugamma * μ * D / (2 * ugamma * μ + D)) ^ k * ‖x0 - xStar‖ ^ 2 :=
  egLs_stronglyMonotone_convergence hne hcomp hconv (hF.to_one hconv) hsm hμ hx0 hsol
    hρ hlam0 hlam1 hν0 hν1

/-- Extension of monotone `PEG-LS` $\mathcal{O}(K^{-1})$ restricted-gap convergence to arbitrary
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators ($\alpha \in (0, 1]$) via reduction to
$1$-symmetric $(L_0 + L_1, L_1)$-Lipschitzness. -/
theorem pegLs_monotone_of_alpha {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α ρ L₀ L₁ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν_half : ν * Real.exp ν ≤ 1 / 2) {K : ℕ} (hK : 0 < K) :
    let xBar := ergodicAvg (pegLsGamma U hne hcomp hconv ρ ν lam0Init lam1Init F x0)
      (pegLsExtrap U hne hcomp hconv ρ ν lam0Init lam1Init F x0) K
    let B := pegRestrictedSet U xStar x0
    let ugamma := pegLsLowerGamma ρ (L₀ + L₁) L₁ ν lam0Init lam1Init F x0 xStar
    xBar ∈ B ∧ restrictedGap F B xBar ≤
      (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 / (2 * ugamma * (K : ℝ)) :=
  pegLs_monotone_convergence hne hcomp hconv (hF.to_one hconv) hmono hx0 hsol
    hρ hlam0 hlam1 hν0 hν_half hK

/-- Extension of $\mu$-strongly monotone `PEG-LS` linear convergence to arbitrary
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators ($\alpha \in (0, 1]$) via reduction to
$1$-symmetric $(L_0 + L_1, L_1)$-Lipschitzness. -/
theorem pegLs_stronglyMonotone_of_alpha {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α ρ L₀ L₁ μ ν lam0Init lam1Init : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) {x0 xStar : E} (hx0 : x0 ∈ U) (hsol : IsVariationalInequalitySol U F xStar)
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν_half : ν * Real.exp ν < 1 / 2) :
    let ugamma := pegLsLowerGamma ρ (L₀ + L₁) L₁ ν lam0Init lam1Init F x0 xStar
    let D := 1 - 4 * ν ^ 2 * Real.exp (2 * ν)
    ∀ k : ℕ, pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar k ≤
      (1 - 2 * ugamma * μ * D / (2 * ugamma * μ + D)) ^ k *
        pegLsLyapunov U hne hcomp hconv ρ ν lam0Init lam1Init F x0 xStar 0 :=
  pegLs_stronglyMonotone_convergence hne hcomp hconv (hF.to_one hconv) hsm hμ hx0 hsol
    hρ hlam0 hlam1 hν0 hν_half

end AdaptiveSequences

end Papers.arxiv_2610_16886
