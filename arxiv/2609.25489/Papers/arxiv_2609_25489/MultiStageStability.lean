module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Order
public import Papers.arxiv_2609_25489.MultiStageScheme

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Unconditional Energy Stability and Coefficient Matrix Positivity

This module formalizes the unconditional discrete energy stability analysis of Section 3.2
(`\eqref{eq:stability-aux}`, `\eqref{eq:stability-cond}`, ,
, , `\eqref{eq:gamma_decimal}`)
of `arXiv:2609.25489` (*High-Order Variable-Scaled Energetic Variational Neural Networks for
Phase-Field Gradient Flows* by Xiaobo Jing, Leiyi Dong, and Jia Zhao), building on the variational
extrapolation decomposition of Zaitzeff, Esedoğlu, and Garikipati (2020).

Specifically, it formalizes:
- The backward recursion defining $\tilde{\gamma}_{m,i}$ and $\tilde{S}_{j,m}$
  (`stabTildeGamma`, `stabTildeS`, `stabTildeGamma_eq`, `IsUnconditionallyStableCoeffs`), the
  partial row-sum identity (`partialRowSum_eq_stabTildeS`), positivity of the stage row sums
  $S_m > 0$ under `IsUnconditionallyStableCoeffs`
  (`stageRowSum_pos_of_isUnconditionallyStableCoeffs`), and the exact algebraic sum-of-squares
  identity (`stage_penalty_diff_sum_eq_sum_squares`).
- Unconditional discrete energy dissipation and stability for both exact stage minimizers
  (`multistage_energy_dissipation`, `multistage_unconditional_energy_stability`,
  `multistage_energy_dissipation_iter`) and network stage iterates
  (`network_multistage_energy_dissipation`, `network_multistage_energy_stability`,
  `vsEvnn_network_multistage_energy_stability`).
- Exact rational verification that the 1-, 3-, and 6-stage coefficient matrices from Table 1 and
  Eq. (24) (`gammaOrder1`, `gammaOrder2`, `gammaOrder3Approx`) satisfy $\tilde{S}_{m,m} > 0$,
  together with a concrete non-vacuity witness on a quadratic energy functional.

## Main declarations

- **Backward recursion and algebraic sum-of-squares identity**:
  `stabTildeGamma`, `stabTildeS`, `stabTildeS_def`, `stabTildeGamma_eq`, `stabTildeGamma_last`,
  `IsUnconditionallyStableCoeffs`, `partialRowSum_eq_stabTildeS`,
  `stageRowSum_pos_of_isUnconditionallyStableCoeffs`, `stage_penalty_diff_sum_eq_sum_squares`.
- **Unconditional energy stability**:
  `network_multistage_energy_dissipation`, `network_multistage_energy_stability`,
  `network_multistage_energy_stability_of_pBC_zero`, `multistage_energy_dissipation`,
  `multistage_unconditional_energy_stability`, `multistage_energy_dissipation_iter`,
  `vsEvnn_network_multistage_energy_stability`.
- **Concrete coefficient matrices and non-vacuity**:
  `gammaOrder1`, `gammaOrder2`, `gammaOrder3Approx`, `network_single_stage_energy_stability`,
  `gammaOrder1_unconditionally_stable`, `gammaOrder2_unconditionally_stable`,
  `gammaOrder3Approx_unconditionally_stable`, `gammaOrder2_quadratic_dissipation_witness`.

## Source correspondence

From `arXiv:2609.25489` (Section 3.2):

- `\eqref{eq:stability-aux}`, `\eqref{eq:stability-cond}`, :
  `stabTildeGamma`, `stabTildeS`, `stabTildeGamma_eq`, `IsUnconditionallyStableCoeffs`,
  `stageRowSum_pos_of_isUnconditionallyStableCoeffs`, `stage_penalty_diff_sum_eq_sum_squares`,
  `multistage_energy_dissipation`, `multistage_unconditional_energy_stability`,
  `multistage_energy_dissipation_iter`.
- :
  `network_multistage_energy_dissipation`, `network_multistage_energy_stability`,
  `network_multistage_energy_stability_of_pBC_zero`, `network_single_stage_energy_stability`,
  `vsEvnn_network_multistage_energy_stability`.
- , `\eqref{eq:gamma_decimal}`:
  `gammaOrder1`, `gammaOrder2`, `gammaOrder3Approx`,
  `gammaOrder1_unconditionally_stable`, `gammaOrder2_unconditionally_stable`,
  `gammaOrder3Approx_unconditionally_stable`, `gammaOrder2_quadratic_dissipation_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25489

open InnerProductSpace
open scoped RealInnerProductSpace

private lemma fin_Iic_eq_insert_Iio {k : ℕ} (m : Fin k) :
    Finset.Iic m = insert m (Finset.Iio m) := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, Fin.le_def, Fin.lt_def, Fin.ext_iff]
  omega

/-! ### Backward Recursion and Exact Sum-of-Squares Decomposition -/

section BackwardRecursion

variable {k : ℕ}

private def downOrder (k : ℕ) : Fin k → Fin k → Prop :=
  InvImage (· < ·) (fun m : Fin k ↦ k - 1 - m.1)

private lemma downOrder_wf (k : ℕ) : WellFounded (downOrder k) :=
  InvImage.wf _ wellFounded_lt

private lemma downOrder_of_lt {m j : Fin k} (hmj : m < j) : downOrder k j m := by
  change k - 1 - j.1 < k - 1 - m.1
  omega

/-- Auxiliary backward-recursive coefficients `\tilde{γ}_{m,i}` of Eq. (18), defined from
`m = k - 1` down to `0` by
`\tilde{γ}_{m,i} = γ_{m,i} - ∑_{j > m} \tilde{γ}_{j,i} * (\tilde{S}_{j,m} / \tilde{S}_{j,j})`. -/
def stabTildeGamma (γ : Fin k → Fin k → ℝ) : Fin k → Fin k → ℝ :=
  (downOrder_wf k).fix fun m rec i ↦
    γ m i -
      ∑ j ∈ (Finset.Ioi m).attach,
        let hmj : downOrder k j.1 m := downOrder_of_lt (Finset.mem_Ioi.mp j.2)
        rec j.1 hmj i *
          ((∑ r ∈ Finset.Iic m, rec j.1 hmj r) / (∑ r ∈ Finset.Iic j.1, rec j.1 hmj r))

/-- Auxiliary partial row sums `\tilde{S}_{j,m} = ∑_{i=0}^{m-1} \tilde{γ}_{j,i}` of Eq. (18). -/
def stabTildeS (γ : Fin k → Fin k → ℝ) (j m : Fin k) : ℝ :=
  ∑ i ∈ Finset.Iic m, stabTildeGamma γ j i

/-- Definitional expansion of `stabTildeS`. -/
lemma stabTildeS_def (γ : Fin k → Fin k → ℝ) (j m : Fin k) :
    stabTildeS γ j m = ∑ i ∈ Finset.Iic m, stabTildeGamma γ j i := by
  unfold stabTildeS; rfl

/-- Backward recursion identity Eq. (18) for `stabTildeGamma`. -/
theorem stabTildeGamma_eq (γ : Fin k → Fin k → ℝ) (m i : Fin k) :
    stabTildeGamma γ m i =
      γ m i -
        ∑ j ∈ Finset.Ioi m,
          stabTildeGamma γ j i * (stabTildeS γ j m / stabTildeS γ j j) := by
  conv_lhs => rw [stabTildeGamma, WellFounded.fix_eq]
  change γ m i -
      ∑ j ∈ (Finset.Ioi m).attach,
        stabTildeGamma γ j.1 i * (stabTildeS γ j.1 m / stabTildeS γ j.1 j.1) = _
  rw [Finset.sum_attach (Finset.Ioi m)
    (fun j ↦ stabTildeGamma γ j i * (stabTildeS γ j m / stabTildeS γ j j))]

/-- At the final stage `m = k - 1`, the sum over `j > m` is empty so
`\tilde{γ}_{k-1,i} = γ_{k-1,i}`. -/
lemma stabTildeGamma_last (γ : Fin k → Fin k → ℝ) (hk : 0 < k) (i : Fin k) :
    stabTildeGamma γ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ i =
      γ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ i := by
  rw [stabTildeGamma_eq]
  have hempty : Finset.Ioi (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = ∅ := by
    ext j
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]
    omega
  rw [hempty, Finset.sum_empty, sub_zero]

/-- Algebraic unconditional energy stability condition Eq. (19) on the coefficient matrix `γ`:
`\tilde{S}_{m,m} > 0` for all `m = 1, ..., k`. -/
def IsUnconditionallyStableCoeffs (γ : Fin k → Fin k → ℝ) : Prop :=
  ∀ m : Fin k, 0 < stabTildeS γ m m

/-- Partial row-sum identity relating `∑_{i ≤ r} γ_{m,i}` to the backward-recursive partial sums
`\tilde{S}` for any `r ≤ m`. -/
theorem partialRowSum_eq_stabTildeS (γ : Fin k → Fin k → ℝ) (m r : Fin k) :
    ∑ i ∈ Finset.Iic r, γ m i =
      stabTildeS γ m r +
        ∑ j ∈ Finset.Ioi m, (stabTildeS γ j r * stabTildeS γ j m) / stabTildeS γ j j := by
  rw [stabTildeS_def]
  have hrow : ∀ i ∈ Finset.Iic r,
      stabTildeGamma γ m i =
        γ m i - ∑ j ∈ Finset.Ioi m, stabTildeGamma γ j i * (stabTildeS γ j m / stabTildeS γ j j) :=
    fun i _ ↦ stabTildeGamma_eq γ m i
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Ioi m,
      ∑ i ∈ Finset.Iic r, stabTildeGamma γ j i * (stabTildeS γ j m / stabTildeS γ j j) =
        (stabTildeS γ j r * stabTildeS γ j m) / stabTildeS γ j j := by
    intro j _
    rw [← Finset.sum_mul, ← stabTildeS_def]
    ring
  rw [Finset.sum_congr rfl hinner]
  ring

/-- Any unconditionally stable coefficient matrix (`\tilde{S}_{m,m} > 0` for all `m`) automatically
has strictly positive row sums `stageRowSum γ m > 0` at every stage, ensuring coercivity of the
stage objective `stageObj`. -/
theorem stageRowSum_pos_of_isUnconditionallyStableCoeffs {γ : Fin k → Fin k → ℝ}
    (hγ : IsUnconditionallyStableCoeffs γ) (m : Fin k) :
    0 < stageRowSum γ m := by
  rw [stageRowSum_def, partialRowSum_eq_stabTildeS γ m m]
  have hm : 0 < stabTildeS γ m m := hγ m
  have hsum : 0 ≤ ∑ j ∈ Finset.Ioi m, (stabTildeS γ j m * stabTildeS γ j m) / stabTildeS γ j j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj : 0 < stabTildeS γ j j := hγ j
    exact div_nonneg (mul_self_nonneg _) hj.le
  linarith

section SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sq_sub_norm_sq_increment (U : Fin (k + 1) → H) {m i : Fin k} (him : i ≤ m) :
    ‖U m.succ - U i.castSucc‖ ^ 2 - ‖U m.castSucc - U i.castSucc‖ ^ 2 =
      ‖U m.succ - U m.castSucc‖ ^ 2 +
        2 * ∑ r ∈ Finset.Ico i m, ⟪U m.succ - U m.castSucc, U r.succ - U r.castSucc⟫ := by
  set Δ : Fin k → H := fun r ↦ U r.succ - U r.castSucc
  have hsplit : U m.succ - U i.castSucc = (U m.castSucc - U i.castSucc) + Δ m := by
    simp only [Δ]
    abel
  have htele : U m.castSucc - U i.castSucc = ∑ r ∈ Finset.Ico i m, Δ r := by
    let uNat : ℕ → H := fun n ↦ if h : n < k + 1 then U ⟨n, h⟩ else 0
    have him' : i.1 ≤ m.1 := Fin.le_def.mp him
    have hfin : ∑ n ∈ Finset.Ico i.1 m.1, (uNat (n + 1) - uNat n) = uNat m.1 - uNat i.1 :=
      Finset.sum_Ico_sub uNat him'
    have hm_eq : uNat m.1 = U m.castSucc := by
      simp only [uNat]
      split_ifs
      · congr 1
      · omega
    have hi_eq : uNat i.1 = U i.castSucc := by
      simp only [uNat]
      split_ifs
      · congr 1
      · omega
    have hbij : ∑ n ∈ Finset.Ico i.1 m.1, (uNat (n + 1) - uNat n) = ∑ r ∈ Finset.Ico i m, Δ r := by
      refine Finset.sum_bij
        (fun n hn ↦ ⟨n, Nat.lt_trans (Finset.mem_Ico.mp hn).2 m.isLt⟩) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hn ⊢
        exact hn
      · intro n₁ _ n₂ _ h
        exact congrArg Fin.val h
      · intro r hr
        simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hr
        refine ⟨r.1, Finset.mem_Ico.mpr hr, Fin.ext rfl⟩
      · intro n hn
        have hn1 : n + 1 < k + 1 :=
          Nat.add_lt_add_right (Nat.lt_trans (Finset.mem_Ico.mp hn).2 m.isLt) 1
        have hn0 : n < k + 1 :=
          Nat.lt_succ_of_lt (Nat.lt_trans (Finset.mem_Ico.mp hn).2 m.isLt)
        simp only [uNat, Δ]
        split_ifs
        congr 1
    rw [← hi_eq, ← hm_eq, ← hfin, hbij]
  rw [hsplit, norm_add_sq_real, htele, sum_inner]
  have hcomm : ∑ r ∈ Finset.Ico i m, ⟪Δ r, Δ m⟫ = ∑ r ∈ Finset.Ico i m, ⟪Δ m, Δ r⟫ :=
    Finset.sum_congr rfl fun r _ ↦ real_inner_comm _ _
  rw [hcomm]
  ring

private lemma stage_diff_eq_partialRowSum (γ : Fin k → Fin k → ℝ) (U : Fin (k + 1) → H)
    (m : Fin k) :
    (∑ i ∈ Finset.Iic m, γ m i * ‖U m.succ - U i.castSucc‖ ^ 2 -
      ∑ i ∈ Finset.Iio m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2) =
      (∑ i ∈ Finset.Iic m, γ m i) * ‖U m.succ - U m.castSucc‖ ^ 2 +
        2 * ∑ r ∈ Finset.Iio m,
          (∑ i ∈ Finset.Iic r, γ m i) *
            ⟪U m.succ - U m.castSucc, U r.succ - U r.castSucc⟫ := by
  have hiic : ∑ i ∈ Finset.Iio m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2 =
      ∑ i ∈ Finset.Iic m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2 := by
    rw [fin_Iic_eq_insert_Iio, Finset.sum_insert Finset.notMem_Iio_self]
    simp
  rw [hiic, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.Iic m,
      γ m i * ‖U m.succ - U i.castSucc‖ ^ 2 - γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2 =
        γ m i * ‖U m.succ - U m.castSucc‖ ^ 2 +
          ∑ r ∈ Finset.Ico i m,
            2 * (γ m i * ⟪U m.succ - U m.castSucc, U r.succ - U r.castSucc⟫) := by
    intro i hi
    rw [← mul_sub, norm_sq_sub_norm_sq_increment U (Finset.mem_Iic.mp hi), mul_add,
      Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  have hswap :
      ∑ i ∈ Finset.Iic m, ∑ r ∈ Finset.Ico i m,
        2 * (γ m i * ⟪U m.succ - U m.castSucc, U r.succ - U r.castSucc⟫) =
      ∑ r ∈ Finset.Iio m, ∑ i ∈ Finset.Iic r,
        2 * (γ m i * ⟪U m.succ - U m.castSucc, U r.succ - U r.castSucc⟫) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Ico, Finset.mem_Iio] at hp ⊢
      exact ⟨hp.2.2, hp.2.1⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [eq_of_heq h2]
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Iio, Finset.mem_Iic] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Ico]
      exact ⟨hq.2.trans hq.1.le, hq.2, hq.1⟩
    · intro _ _
      rfl
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma norm_sum_Iic_sq (v : Fin k → H) (j : Fin k) :
    ‖∑ r ∈ Finset.Iic j, v r‖ ^ 2 =
      ∑ m ∈ Finset.Iic j, (‖v m‖ ^ 2 + 2 * ∑ r ∈ Finset.Iio m, ⟪v m, v r⟫) := by
  rcases j with ⟨n, hn⟩
  induction n with
  | zero =>
    have hiic : Finset.Iic (⟨0, hn⟩ : Fin k) = {⟨0, hn⟩} := by
      ext r
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have hiio : Finset.Iio (⟨0, hn⟩ : Fin k) = ∅ := by
      ext r
      simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
      omega
    rw [hiic, Finset.sum_singleton, Finset.sum_singleton, hiio, Finset.sum_empty]
    ring
  | succ n ih =>
    have hn' : n < k := Nat.lt_of_succ_lt hn
    let jPrev : Fin k := ⟨n, hn'⟩
    let jCurr : Fin k := ⟨n + 1, hn⟩
    have hiic_split : Finset.Iic jCurr = insert jCurr (Finset.Iic jPrev) := by
      ext r
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, jCurr, jPrev]
      omega
    have hnotmem : jCurr ∉ Finset.Iic jPrev := by
      simp [jCurr, jPrev, Fin.le_def]
    have hiio_eq : Finset.Iio jCurr = Finset.Iic jPrev := by
      ext r
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, jCurr, jPrev]
      omega
    rw [hiic_split, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
      norm_add_sq_real, hiio_eq, inner_sum, ih hn']

private lemma smul_sq_inner_div_eq {s a : ℝ} (m : Fin k) (b : Fin k → ℝ)
    (u : H) (v : Fin k → H) :
    (1 / s) * (‖a • u‖ ^ 2 + 2 * ∑ r ∈ Finset.Iio m, ⟪a • u, b r • v r⟫) =
      ((a * a) / s) * ‖u‖ ^ 2 + 2 * ∑ r ∈ Finset.Iio m, ((b r * a) / s) * ⟪u, v r⟫ := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exact algebraic sum-of-squares decomposition of Zaitzeff–Esedoğlu–Garikipati (2020,
Theorem 2.1): in any real inner product space, the sum of stage-to-stage quadratic penalty
differences equals a weighted sum of squared linear combinations of stage increments `U_{r+1} - U_r`
with diagonal weights `1 / \tilde{S}_{j,j}`. -/
theorem stage_penalty_diff_sum_eq_sum_squares (γ : Fin k → Fin k → ℝ)
    (hS : ∀ j : Fin k, stabTildeS γ j j ≠ 0) (U : Fin (k + 1) → H) :
    ∑ m : Fin k,
      (∑ i ∈ Finset.Iic m, γ m i * ‖U m.succ - U i.castSucc‖ ^ 2 -
       ∑ i ∈ Finset.Iio m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2) =
    ∑ j : Fin k, (1 / stabTildeS γ j j) *
      ‖∑ r ∈ Finset.Iic j, stabTildeS γ j r • (U r.succ - U r.castSucc)‖ ^ 2 := by
  set Δ : Fin k → H := fun r ↦ U r.succ - U r.castSucc
  have h1 : ∀ m : Fin k,
      (∑ i ∈ Finset.Iic m, γ m i * ‖U m.succ - U i.castSucc‖ ^ 2 -
       ∑ i ∈ Finset.Iio m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2) =
      (1 / stabTildeS γ m m) *
        (‖stabTildeS γ m m • Δ m‖ ^ 2 +
          2 * ∑ r ∈ Finset.Iio m, ⟪stabTildeS γ m m • Δ m, stabTildeS γ m r • Δ r⟫) +
      ∑ j ∈ Finset.Ioi m, (1 / stabTildeS γ j j) *
        (‖stabTildeS γ j m • Δ m‖ ^ 2 +
          2 * ∑ r ∈ Finset.Iio m, ⟪stabTildeS γ j m • Δ m, stabTildeS γ j r • Δ r⟫) := by
    intro m
    rw [stage_diff_eq_partialRowSum γ U m, partialRowSum_eq_stabTildeS γ m m]
    have hrw : ∀ r ∈ Finset.Iio m,
        (∑ i ∈ Finset.Iic r, γ m i) * ⟪Δ m, Δ r⟫ =
          stabTildeS γ m r * ⟪Δ m, Δ r⟫ +
            ∑ j ∈ Finset.Ioi m,
              ((stabTildeS γ j r * stabTildeS γ j m) / stabTildeS γ j j) * ⟪Δ m, Δ r⟫ := by
      intro r _
      rw [partialRowSum_eq_stabTildeS γ m r, add_mul, Finset.sum_mul]
    have hdiag1 :
        stabTildeS γ m m * stabTildeS γ m m / stabTildeS γ m m = stabTildeS γ m m :=
      mul_div_cancel_right₀ _ (hS m)
    have hdiag2 : ∀ r : Fin k,
        stabTildeS γ m r * stabTildeS γ m m / stabTildeS γ m m = stabTildeS γ m r :=
      fun r ↦ mul_div_cancel_right₀ _ (hS m)
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, Finset.sum_comm,
      smul_sq_inner_div_eq (H := H) m (stabTildeS γ m) (Δ m) Δ,
      Finset.sum_congr rfl (fun j _ ↦
        smul_sq_inner_div_eq (H := H) m (stabTildeS γ j) (Δ m) Δ),
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum, hdiag1]
    simp only [hdiag2, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl (fun m _ ↦ h1 m), Finset.sum_add_distrib]
  have hswap :
      ∑ m : Fin k, ∑ j ∈ Finset.Ioi m, (1 / stabTildeS γ j j) *
        (‖stabTildeS γ j m • Δ m‖ ^ 2 +
          2 * ∑ r ∈ Finset.Iio m, ⟪stabTildeS γ j m • Δ m, stabTildeS γ j r • Δ r⟫) =
      ∑ j : Fin k, ∑ m ∈ Finset.Iio j, (1 / stabTildeS γ j j) *
        (‖stabTildeS γ j m • Δ m‖ ^ 2 +
          2 * ∑ r ∈ Finset.Iio m, ⟪stabTildeS γ j m • Δ m, stabTildeS γ j r • Δ r⟫) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio, true_and]
        at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [eq_of_heq h2]
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
      exact hq
    · intro _ _
      rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sum_Iic_sq (fun r ↦ stabTildeS γ j r • Δ r) j,
    fin_Iic_eq_insert_Iio, Finset.sum_insert Finset.notMem_Iio_self]
  simp only [Finset.mul_sum, mul_add]

end SumOfSquares

end BackwardRecursion

/-! ### Unconditional Energy Stability (Exact and Network Settings) -/

section EnergyStability

variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_fin_succ_sub {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ m : Fin k, (f m.succ - f m.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun idx ↦ f idx.castSucc)
    have hcast : ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
    rw [Fin.sum_univ_castSucc]
    simp_rw [hcast]
    rw [hprev]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hlast, Fin.castSucc_zero]
    ring

/-- Quantitative discrete energy dissipation identity/inequality for network stage iterates
satisfying `J_{m,h}(U_m) ≤ J_{m,h}(U_{m-1})` (Remark 2). -/
theorem network_multistage_energy_dissipation {Eh pBC : H → ℝ} {γ : Fin k → Fin k → ℝ}
    {τ : ℝ} {U : Fin (k + 1) → H}
    (hS : ∀ j : Fin k, stabTildeS γ j j ≠ 0)
    (hstep : IsNetworkKStageStep Eh pBC γ τ U) :
    networkAugEnergy Eh pBC (U (Fin.last k)) +
      (1 / (2 * τ)) * ∑ j : Fin k, (1 / stabTildeS γ j j) *
        ‖∑ r ∈ Finset.Iic j, stabTildeS γ j r • (U r.succ - U r.castSucc)‖ ^ 2 ≤
    networkAugEnergy Eh pBC (U 0) := by
  have hstage : ∀ m : Fin k,
      (networkAugEnergy Eh pBC (U m.succ) - networkAugEnergy Eh pBC (U m.castSucc)) +
        (1 / (2 * τ)) *
          (∑ i ∈ Finset.Iic m, γ m i * ‖U m.succ - U i.castSucc‖ ^ 2 -
           ∑ i ∈ Finset.Iio m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2) ≤ 0 := by
    intro m
    have hm := (isNetworkKStageStep_def Eh pBC γ τ U).mp hstep m
    rw [networkStageFunctional_eq_stageObj, networkStageFunctional_eq_stageObj, stageObj_def,
      stageObj_prev] at hm
    have hmul1 :
        ∑ i ∈ Finset.Iic m, (γ m i / (2 * τ)) * ‖U m.succ - U i.castSucc‖ ^ 2 =
          (1 / (2 * τ)) * ∑ i ∈ Finset.Iic m, γ m i * ‖U m.succ - U i.castSucc‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmul2 :
        ∑ i ∈ Finset.Iio m, (γ m i / (2 * τ)) * ‖U m.castSucc - U i.castSucc‖ ^ 2 =
          (1 / (2 * τ)) * ∑ i ∈ Finset.Iio m, γ m i * ‖U m.castSucc - U i.castSucc‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hstage m
  rw [Finset.sum_add_distrib, sum_fin_succ_sub (fun idx ↦ networkAugEnergy Eh pBC (U idx)),
    ← Finset.mul_sum, stage_penalty_diff_sum_eq_sum_squares γ hS U, Finset.sum_const_zero] at hsum
  linarith

/-- Remark 2: if `γ` satisfies `\tilde{S}_{m,m} > 0` for all
`m = 1, ..., k` and `τ > 0`, then any network stage sequence satisfying
`J_{m,h}(U_m) ≤ J_{m,h}(U_{m-1})` satisfies `G_h(U_k) ≤ G_h(U_0)` without global minimization. -/
theorem network_multistage_energy_stability {Eh pBC : H → ℝ} {γ : Fin k → Fin k → ℝ}
    {τ : ℝ} (hγ : IsUnconditionallyStableCoeffs γ) (hτ : 0 < τ)
    {U : Fin (k + 1) → H} (hstep : IsNetworkKStageStep Eh pBC γ τ U) :
    networkAugEnergy Eh pBC (U (Fin.last k)) ≤ networkAugEnergy Eh pBC (U 0) := by
  have hdiss := network_multistage_energy_dissipation (fun j ↦ (hγ j).ne') hstep
  have hnonneg :
      0 ≤ (1 / (2 * τ)) * ∑ j : Fin k, (1 / stabTildeS γ j j) *
        ‖∑ r ∈ Finset.Iic j, stabTildeS γ j r • (U r.succ - U r.castSucc)‖ ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hj := hγ j
    positivity
  linarith

/-- Remark 2 specialization when the boundary penalty vanishes identically:
`E_h(U_k) ≤ E_h(U_0)`. -/
theorem network_multistage_energy_stability_of_pBC_zero {Eh : H → ℝ} {γ : Fin k → Fin k → ℝ}
    {τ : ℝ} (hγ : IsUnconditionallyStableCoeffs γ) (hτ : 0 < τ)
    {U : Fin (k + 1) → H} (hstep : IsNetworkKStageStep Eh (fun _ ↦ 0) γ τ U) :
    Eh (U (Fin.last k)) ≤ Eh (U 0) := by
  simpa using network_multistage_energy_stability hγ hτ hstep

/-- Concrete VS-EVNN instantiation of Remark 2: if a sequence of `CoordResNet d width 1`
networks `nets : Fin (k + 1) → CoordResNet d width 1` decreases the sampled VS-EVNN stage loss
`vsEvnnStageLoss` at every stage `m`, then the augmented discrete energy `networkAugEnergy Eh pBC`
decreases across the full `k`-stage step (`G_h(U_k) ≤ G_h(U_0)`). -/
theorem vsEvnn_network_multistage_energy_stability {k d width M : ℕ}
    {Eh pBC : EuclideanSpace ℝ (Fin M) → ℝ} {γ : Fin k → Fin k → ℝ}
    (hγ : IsUnconditionallyStableCoeffs γ) {τ : ℝ} (hτ : 0 < τ)
    (act : ℝ → ℝ) (c : Fin d → ℝ) (s : ℝ) (grid : Fin M → Fin d → ℝ)
    (nets : Fin (k + 1) → CoordResNet d width 1)
    (U : Fin (k + 1) → EuclideanSpace ℝ (Fin M))
    (hU : ∀ idx : Fin (k + 1), U idx = WithLp.toLp 2 (vsEvnnGridState act c s grid (nets idx)))
    (hdescent : ∀ m : Fin k,
      vsEvnnStageLoss Eh pBC γ τ U m act c s grid (nets m.succ) ≤
        vsEvnnStageLoss Eh pBC γ τ U m act c s grid (nets m.castSucc)) :
    networkAugEnergy Eh pBC (U (Fin.last k)) ≤ networkAugEnergy Eh pBC (U 0) := by
  refine network_multistage_energy_stability hγ hτ ?_
  have hdescent' : ∀ m : Fin k,
      networkStageLoss Eh pBC γ τ U m
        (fun net : CoordResNet d width 1 ↦ WithLp.toLp 2 (vsEvnnGridState act c s grid net))
        (nets m.succ) ≤
      networkStageLoss Eh pBC γ τ U m
        (fun net : CoordResNet d width 1 ↦ WithLp.toLp 2 (vsEvnnGridState act c s grid net))
        (nets m.castSucc) := by
    intro m
    simpa [vsEvnnStageLoss_def] using hdescent m
  exact isNetworkKStageStep_of_stageLoss_descent
    (fun net : CoordResNet d width 1 ↦ WithLp.toLp 2 (vsEvnnGridState act c s grid net))
    Eh pBC γ τ U (fun m ↦ nets m.succ) (fun m ↦ nets m.castSucc)
    (fun m ↦ hU m.succ) (fun m ↦ hU m.castSucc) hdescent'

/-- Quantitative dissipation for exact stage minimizers (Theorem 2). -/
theorem multistage_energy_dissipation {E : H → ℝ} {γ : Fin k → Fin k → ℝ}
    {τ : ℝ} {U : Fin (k + 1) → H}
    (hS : ∀ j : Fin k, stabTildeS γ j j ≠ 0)
    (hexact : IsExactKStageStep E γ τ U) :
    E (U (Fin.last k)) +
      (1 / (2 * τ)) * ∑ j : Fin k, (1 / stabTildeS γ j j) *
        ‖∑ r ∈ Finset.Iic j, stabTildeS γ j r • (U r.succ - U r.castSucc)‖ ^ 2 ≤
    E (U 0) := by
  have hexact' : IsExactKStageStep (networkAugEnergy E (fun _ ↦ 0)) γ τ U := by
    rw [isExactKStageStep_def]
    intro m φ
    simpa [stageObj_def] using (isExactKStageStep_def E γ τ U).mp hexact m φ
  simpa using network_multistage_energy_dissipation hS (isNetworkKStageStep_of_exact hexact')

/-- Theorem 2: if `γ` satisfies `\tilde{S}_{m,m} > 0` for
all `m = 1, ..., k` and `τ > 0`, then the exact `k`-stage variational extrapolation scheme is
unconditionally energy-stable: `E(\phi^{n+1}) ≤ E(\phi^n)` (`E(U_k) ≤ E(U_0)`). -/
theorem multistage_unconditional_energy_stability {E : H → ℝ} {γ : Fin k → Fin k → ℝ}
    {τ : ℝ} (hγ : IsUnconditionallyStableCoeffs γ) (hτ : 0 < τ)
    {U : Fin (k + 1) → H} (hexact : IsExactKStageStep E γ τ U) :
    E (U (Fin.last k)) ≤ E (U 0) := by
  have hdiss := multistage_energy_dissipation (fun j ↦ (hγ j).ne') hexact
  have hnonneg :
      0 ≤ (1 / (2 * τ)) * ∑ j : Fin k, (1 / stabTildeS γ j j) *
        ‖∑ r ∈ Finset.Iic j, stabTildeS γ j r • (U r.succ - U r.castSucc)‖ ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hj := hγ j
    positivity
  linarith

/-- Iterated energy stability across `n ≥ 0` time steps: `E(\phi^n) ≤ E(\phi^0)` along any sequence
of exact `k`-stage steps `U_seq`. -/
theorem multistage_energy_dissipation_iter {E : H → ℝ} {γ : Fin k → Fin k → ℝ}
    {τ : ℝ} (hγ : IsUnconditionallyStableCoeffs γ) (hτ : 0 < τ)
    (U_seq : ℕ → Fin (k + 1) → H)
    (hlink : ∀ n : ℕ, U_seq (n + 1) 0 = U_seq n (Fin.last k))
    (hexact : ∀ n : ℕ, IsExactKStageStep E γ τ (U_seq n)) (n : ℕ) :
    E (U_seq n 0) ≤ E (U_seq 0 0) := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    rw [hlink m]
    exact (multistage_unconditional_energy_stability hγ hτ (hexact m)).trans ih

end EnergyStability

/-! ### Concrete Coefficient Matrices (Table 1 & Eq. (24)) and Non-Vacuity Witness -/

section ConcreteMatrices

/-- First-order 1-stage coefficient matrix `[1]` from Table 1. -/
def gammaOrder1 : Fin 1 → Fin 1 → ℝ :=
  ![![1]]

/-- Definitional expansion of `gammaOrder1`. -/
lemma gammaOrder1_def : gammaOrder1 = ![![1]] := by
  unfold gammaOrder1; rfl

/-- Second-order 3-stage coefficient matrix from Table 1:
`[[5, 0, 0], [-2, 6, 0], [-2, 3/14, 44/7]]`. -/
def gammaOrder2 : Fin 3 → Fin 3 → ℝ :=
  ![![5, 0, 0],
    ![-2, 6, 0],
    ![-2, 3 / 14, 44 / 7]]

/-- Definitional expansion of `gammaOrder2`. -/
lemma gammaOrder2_def :
    gammaOrder2 = ![![5, 0, 0], ![-2, 6, 0], ![-2, 3 / 14, 44 / 7]] := by
  unfold gammaOrder2; rfl

/-- Third-order 6-stage coefficient matrix with exact decimal-fraction entries from Eq. (24). -/
def gammaOrder3Approx : Fin 6 → Fin 6 → ℝ :=
  ![![111666667 / 10000000, 0, 0, 0, 0, 0],
    ![-15 / 2, 97142857 / 5000000, 0, 0, 0, 0],
    ![-21 / 20, -19 / 4, 27952381 / 2000000, 0, 0, 0],
    ![9 / 5, 47619 / 1000000, -78333333 / 10000000, 69 / 5, 0, 0],
    ![31 / 5, -71666667 / 10000000, -13333333 / 10000000, 13 / 8, 23047619 / 2000000, 0],
    ![-28333333 / 10000000, 75 / 16, 24577341 / 10000000, -5775843 / 500000,
      66801207 / 10000000, 119455237 / 10000000]]

/-- Definitional expansion of `gammaOrder3Approx`. -/
lemma gammaOrder3Approx_def :
    gammaOrder3Approx =
      ![![111666667 / 10000000, 0, 0, 0, 0, 0],
        ![-15 / 2, 97142857 / 5000000, 0, 0, 0, 0],
        ![-21 / 20, -19 / 4, 27952381 / 2000000, 0, 0, 0],
        ![9 / 5, 47619 / 1000000, -78333333 / 10000000, 69 / 5, 0, 0],
        ![31 / 5, -71666667 / 10000000, -13333333 / 10000000, 13 / 8, 23047619 / 2000000, 0],
        ![-28333333 / 10000000, 75 / 16, 24577341 / 10000000, -5775843 / 500000,
          66801207 / 10000000, 119455237 / 10000000]] := by
  unfold gammaOrder3Approx; rfl

/-- Single-stage specialization of Remark 2: for `γ = [1]`, the acceptance condition
`J_{1,h}(U_1) ≤ J_{1,h}(U_0)` is `G_h(U_1) + (1 / (2τ)) * ‖U_1 - U_0‖^2 ≤ G_h(U_0)`. -/
theorem network_single_stage_energy_stability {X : Type*} [SeminormedAddCommGroup X]
    {Eh pBC : X → ℝ} {τ : ℝ} {U : Fin 2 → X}
    (hstep : IsNetworkKStageStep Eh pBC gammaOrder1 τ U) :
    networkAugEnergy Eh pBC (U 1) + (1 / (2 * τ)) * ‖U 1 - U 0‖ ^ 2 ≤
      networkAugEnergy Eh pBC (U 0) := by
  have hm := (isNetworkKStageStep_def Eh pBC gammaOrder1 τ U).mp hstep 0
  have hiic : (Finset.Iic (0 : Fin 1)) = {0} := by decide
  simp only [networkStageFunctional_def, hiic, Finset.sum_singleton, gammaOrder1_def,
    Matrix.cons_val_zero, Fin.succ_zero_eq_one, Fin.castSucc_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hm
  exact hm

/-- The 1-stage scheme `gammaOrder1` satisfies `\tilde{S}_{0,0} = 1 > 0`. -/
theorem gammaOrder1_unconditionally_stable : IsUnconditionallyStableCoeffs gammaOrder1 := by
  intro m
  fin_cases m
  have hiic : (Finset.Iic (0 : Fin 1)) = {0} := by decide
  have hioi : (Finset.Ioi (0 : Fin 1)) = ∅ := by decide
  change 0 < stabTildeS gammaOrder1 0 0
  rw [stabTildeS_def, hiic, Finset.sum_singleton, stabTildeGamma_eq, hioi, Finset.sum_empty,
    sub_zero]
  simp only [gammaOrder1_def, Matrix.cons_val_zero]
  norm_num

/-- The 3-stage second-order scheme `gammaOrder2` satisfies `\tilde{S}_{m,m} > 0` for
`m = 0, 1, 2`. -/
theorem gammaOrder2_unconditionally_stable : IsUnconditionallyStableCoeffs gammaOrder2 := by
  have hiic0 : (Finset.Iic (0 : Fin 3)) = {0} := by decide
  have hiic1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hiic2 : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
  have hioi2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
  have hioi1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hioi0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
  have hg2 : ∀ i : Fin 3, stabTildeGamma gammaOrder2 2 i = gammaOrder2 2 i := by
    intro i; rw [stabTildeGamma_eq, hioi2, Finset.sum_empty, sub_zero]
  have hS2 : ∀ r : Fin 3, stabTildeS gammaOrder2 2 r = ∑ i ∈ Finset.Iic r, gammaOrder2 2 i := by
    intro r; rw [stabTildeS_def]; exact Finset.sum_congr rfl fun i _ ↦ hg2 i
  have hg1 : ∀ i : Fin 3,
      stabTildeGamma gammaOrder2 1 i =
        gammaOrder2 1 i -
          gammaOrder2 2 i *
            (stabTildeS gammaOrder2 2 1 / stabTildeS gammaOrder2 2 2) := by
    intro i; rw [stabTildeGamma_eq, hioi1, Finset.sum_singleton, hg2 i]
  have hS1 : ∀ r : Fin 3,
      stabTildeS gammaOrder2 1 r = ∑ i ∈ Finset.Iic r, stabTildeGamma gammaOrder2 1 i :=
    fun r ↦ stabTildeS_def gammaOrder2 1 r
  intro m
  fin_cases m
  · change 0 < stabTildeS gammaOrder2 0 0
    rw [stabTildeS_def, hiic0, Finset.sum_singleton, stabTildeGamma_eq, hioi0,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hg2 0]
    simp only [hS1, hS2, hg1, hiic0, hiic1, hiic2, Finset.sum_singleton, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    simp only [gammaOrder2_def]
    norm_num
  · change 0 < stabTildeS gammaOrder2 1 1
    rw [hS1 1, hiic1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [hg1, hS2, hiic1, hiic2, Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    simp only [gammaOrder2_def]
    norm_num
  · change 0 < stabTildeS gammaOrder2 2 2
    rw [hS2 2, hiic2,
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [gammaOrder2_def]
    norm_num

/-- The 6-stage third-order scheme `gammaOrder3Approx` from Eq. (24) satisfies
`\tilde{S}_{m,m} > 0` for all `m = 0, ..., 5`. -/
theorem gammaOrder3Approx_unconditionally_stable :
    IsUnconditionallyStableCoeffs gammaOrder3Approx := by
  have hioi5 : (Finset.Ioi (5 : Fin 6)) = ∅ := by decide
  have hioi4 : (Finset.Ioi (4 : Fin 6)) = {5} := by decide
  have hioi3 : (Finset.Ioi (3 : Fin 6)) = {4, 5} := by decide
  have hioi2 : (Finset.Ioi (2 : Fin 6)) = {3, 4, 5} := by decide
  have hioi1 : (Finset.Ioi (1 : Fin 6)) = {2, 3, 4, 5} := by decide
  have hioi0 : (Finset.Ioi (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
  have hiic0 : (Finset.Iic (0 : Fin 6)) = {0} := by decide
  have hiic1 : (Finset.Iic (1 : Fin 6)) = {0, 1} := by decide
  have hiic2 : (Finset.Iic (2 : Fin 6)) = {0, 1, 2} := by decide
  have hiic3 : (Finset.Iic (3 : Fin 6)) = {0, 1, 2, 3} := by decide
  have hiic4 : (Finset.Iic (4 : Fin 6)) = {0, 1, 2, 3, 4} := by decide
  have hiic5 : (Finset.Iic (5 : Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  have hg5 : ∀ i : Fin 6, stabTildeGamma gammaOrder3Approx 5 i = gammaOrder3Approx 5 i := by
    intro i; rw [stabTildeGamma_eq, hioi5, Finset.sum_empty, sub_zero]
  have hS5 : ∀ r : Fin 6,
      stabTildeS gammaOrder3Approx 5 r = ∑ i ∈ Finset.Iic r, gammaOrder3Approx 5 i := by
    intro r; rw [stabTildeS_def]; exact Finset.sum_congr rfl fun i _ ↦ hg5 i
  have hg4 : ∀ i : Fin 6,
      stabTildeGamma gammaOrder3Approx 4 i =
        gammaOrder3Approx 4 i -
          gammaOrder3Approx 5 i *
            (stabTildeS gammaOrder3Approx 5 4 / stabTildeS gammaOrder3Approx 5 5) := by
    intro i; rw [stabTildeGamma_eq, hioi4, Finset.sum_singleton, hg5 i]
  have hS4 : ∀ r : Fin 6,
      stabTildeS gammaOrder3Approx 4 r = ∑ i ∈ Finset.Iic r, stabTildeGamma gammaOrder3Approx 4 i :=
    fun r ↦ stabTildeS_def gammaOrder3Approx 4 r
  have hg3 : ∀ i : Fin 6,
      stabTildeGamma gammaOrder3Approx 3 i =
        gammaOrder3Approx 3 i -
          (stabTildeGamma gammaOrder3Approx 4 i *
              (stabTildeS gammaOrder3Approx 4 3 / stabTildeS gammaOrder3Approx 4 4) +
            gammaOrder3Approx 5 i *
              (stabTildeS gammaOrder3Approx 5 3 / stabTildeS gammaOrder3Approx 5 5)) := by
    intro i; rw [stabTildeGamma_eq, hioi3, Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), hg5 i]
  have hS3 : ∀ r : Fin 6,
      stabTildeS gammaOrder3Approx 3 r = ∑ i ∈ Finset.Iic r, stabTildeGamma gammaOrder3Approx 3 i :=
    fun r ↦ stabTildeS_def gammaOrder3Approx 3 r
  have hg2 : ∀ i : Fin 6,
      stabTildeGamma gammaOrder3Approx 2 i =
        gammaOrder3Approx 2 i -
          (stabTildeGamma gammaOrder3Approx 3 i *
              (stabTildeS gammaOrder3Approx 3 2 / stabTildeS gammaOrder3Approx 3 3) +
            stabTildeGamma gammaOrder3Approx 4 i *
              (stabTildeS gammaOrder3Approx 4 2 / stabTildeS gammaOrder3Approx 4 4) +
            gammaOrder3Approx 5 i *
              (stabTildeS gammaOrder3Approx 5 2 / stabTildeS gammaOrder3Approx 5 5)) := by
    intro i
    rw [stabTildeGamma_eq, hioi2,
      Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), hg5 i]
    ring
  have hS2 : ∀ r : Fin 6,
      stabTildeS gammaOrder3Approx 2 r = ∑ i ∈ Finset.Iic r, stabTildeGamma gammaOrder3Approx 2 i :=
    fun r ↦ stabTildeS_def gammaOrder3Approx 2 r
  have hg1 : ∀ i : Fin 6,
      stabTildeGamma gammaOrder3Approx 1 i =
        gammaOrder3Approx 1 i -
          (stabTildeGamma gammaOrder3Approx 2 i *
              (stabTildeS gammaOrder3Approx 2 1 / stabTildeS gammaOrder3Approx 2 2) +
            stabTildeGamma gammaOrder3Approx 3 i *
              (stabTildeS gammaOrder3Approx 3 1 / stabTildeS gammaOrder3Approx 3 3) +
            stabTildeGamma gammaOrder3Approx 4 i *
              (stabTildeS gammaOrder3Approx 4 1 / stabTildeS gammaOrder3Approx 4 4) +
            gammaOrder3Approx 5 i *
              (stabTildeS gammaOrder3Approx 5 1 / stabTildeS gammaOrder3Approx 5 5)) := by
    intro i
    rw [stabTildeGamma_eq, hioi1,
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), hg5 i]
    ring
  have hS1 : ∀ r : Fin 6,
      stabTildeS gammaOrder3Approx 1 r = ∑ i ∈ Finset.Iic r, stabTildeGamma gammaOrder3Approx 1 i :=
    fun r ↦ stabTildeS_def gammaOrder3Approx 1 r
  intro m
  fin_cases m
  · change 0 < stabTildeS gammaOrder3Approx 0 0
    rw [stabTildeS_def, hiic0, Finset.sum_singleton, stabTildeGamma_eq, hioi0,
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), hg5 0]
    simp only [hS1, hS2, hS3, hS4, hS5, hg1, hg2, hg3, hg4, hiic0, hiic1, hiic2, hiic3, hiic4,
      hiic5, Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    simp only [gammaOrder3Approx_def]
    norm_num
  · change 0 < stabTildeS gammaOrder3Approx 1 1
    rw [hS1 1, hiic1, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1)]
    simp only [hg1, hS2 1, hS2 2, hS3 1, hS3 2, hS3 3, hS4 1, hS4 2, hS4 3, hS4 4, hS5 1, hS5 2,
      hS5 3, hS5 4, hS5 5, hg2, hg3, hg4, hiic1, hiic2, hiic3, hiic4, hiic5, Finset.sum_singleton,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true]
    simp only [gammaOrder3Approx_def]
    norm_num
  · change 0 < stabTildeS gammaOrder3Approx 2 2
    rw [hS2 2, hiic2,
      Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (1 : Fin 6) ≠ 2)]
    simp only [hg2, hS3 2, hS3 3, hS4 2, hS4 3, hS4 4, hS5 2, hS5 3, hS5 4, hS5 5, hg3, hg4, hiic2,
      hiic3, hiic4, hiic5, Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    simp only [gammaOrder3Approx_def]
    norm_num
  · change 0 < stabTildeS gammaOrder3Approx 3 3
    rw [hS3 3, hiic3,
      Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (2 : Fin 6) ≠ 3)]
    simp only [hg3, hS4 3, hS4 4, hS5 3, hS5 4, hS5 5, hg4, hiic3, hiic4, hiic5,
      Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    simp only [gammaOrder3Approx_def]
    norm_num
  · change 0 < stabTildeS gammaOrder3Approx 4 4
    rw [hS4 4, hiic4,
      Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3, 4} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (3 : Fin 6) ≠ 4)]
    simp only [hg4, hS5 4, hS5 5, hiic4, hiic5, Finset.sum_singleton, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    simp only [gammaOrder3Approx_def]
    norm_num
  · change 0 < stabTildeS gammaOrder3Approx 5 5
    rw [hS5 5, hiic5]
    simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, gammaOrder3Approx_def]
    norm_num

/-- Non-vacuity witness instantiating `network_multistage_energy_stability` with `gammaOrder2`
(`k = 3`), quadratic energy `E(u) = (1/2) * ‖u‖^2` on `ℝ`, `pBC = 0`, `τ = 1`, and stage
trajectory `U = ![1, 5/6, 11/15, 2/3]`, establishing `E(U_3) ≤ E(U_0)` via Theorem 2 / Remark 2
and strict energy dissipation `E(U_3) < E(U_0)`. -/
theorem gammaOrder2_quadratic_dissipation_witness :
    let E : ℝ → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2
    let pBC : ℝ → ℝ := fun _ ↦ 0
    let U : Fin 4 → ℝ := ![1, 5 / 6, 11 / 15, 2 / 3]
    IsNetworkKStageStep E pBC gammaOrder2 1 U ∧
      E (U (Fin.last 3)) ≤ E (U 0) ∧
      E (U (Fin.last 3)) < E (U 0) := by
  intro E pBC U
  have hiic0 : (Finset.Iic (0 : Fin 3)) = {0} := by decide
  have hiic1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hiic2 : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
  have hstep : IsNetworkKStageStep E pBC gammaOrder2 1 U := by
    rw [isNetworkKStageStep_def]
    intro m
    fin_cases m
    · change networkStageFunctional E pBC gammaOrder2 1 U 0 (U 1) ≤
        networkStageFunctional E pBC gammaOrder2 1 U 0 (U 0)
      rw [networkStageFunctional_def, networkStageFunctional_def, hiic0, Finset.sum_singleton]
      simp only [networkAugEnergy_def, E, pBC, U, gammaOrder2_def, Fin.castSucc_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    · change networkStageFunctional E pBC gammaOrder2 1 U 1 (U 2) ≤
        networkStageFunctional E pBC gammaOrder2 1 U 1 (U 1)
      rw [networkStageFunctional_def, networkStageFunctional_def, hiic1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [networkAugEnergy_def, E, pBC, U, gammaOrder2_def, Fin.castSucc_zero,
        Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]
      norm_num
    · change networkStageFunctional E pBC gammaOrder2 1 U 2 (U 3) ≤
        networkStageFunctional E pBC gammaOrder2 1 U 2 (U 2)
      rw [networkStageFunctional_def, networkStageFunctional_def, hiic2,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [networkAugEnergy_def, E, pBC, U, gammaOrder2_def, Fin.castSucc_zero,
        Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]
      norm_num
  have hstab : E (U (Fin.last 3)) ≤ E (U 0) := by
    simpa [networkAugEnergy_def, pBC] using
      network_multistage_energy_stability gammaOrder2_unconditionally_stable zero_lt_one hstep
  have hstrict : E (U (Fin.last 3)) < E (U 0) := by
    simp only [E, U, Fin.last, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨hstep, hstab, hstrict⟩

end ConcreteMatrices

end Papers.arxiv_2609_25489
