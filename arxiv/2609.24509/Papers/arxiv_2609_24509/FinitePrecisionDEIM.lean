module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Thanasis, Erin Carson, "Error
   Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions",
   arXiv:2609.24509, https://arxiv.org/abs/2609.24509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Papers.arxiv_2609_24509.InexactCUR

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Finite-Precision GEPP DEIM Error Analysis and Precision Selection

This module formalizes under standard Lean axioms the finite-precision DEIM index-selection
analysis and precision-selection guidance of Ioannis Thanasis and Erin Carson, *Error Analysis and
Precision Selection for Mixed-Precision DEIM-CUR Decompositions* (`arXiv:2609.24509`):

1. **IEEE-compatible monotone symmetric floating-point rounding (`IsIEEEFloatRound`)**: relative
   rounding $\mathrm{fl} : \mathbb{R} \to \mathbb{R}$ with $u \ge 0$, monotonicity, oddness, and
   $\mathrm{fl}(1) = 1$, implying $|x| \le 1 \implies |\mathrm{fl}(x)| \le 1$, instantiated on `id`
   and IEEE-754 `FloatingPoint.rnBinade p` across `fp64`, `fp32`, `fp16`, and `q52`.
2. **Constructive rectangular floating-point GEPP DEIM and Higham backward error**: $k$-step
   rectangular GEPP in arithmetic `fl` on $\widehat{V}_k \in \mathbb{R}^{m \times k}$ ($k \le m$),
   producing `flGeppPerm`, `flGeppDeimIndices`, `flGeppL`, and `flGeppT`, with
   $|\widehat{L}_{i j}| \le 1$, unit-lower-triangular $\widehat{P}^{\mathsf{T}} \widehat{L}$, and
   $|\Delta V|_{i j} \le \gamma_k^D (|\widehat{L}| |\widehat{T}|)_{i j}$,
   $\|\Delta V\|_2 \le \gamma_k^D \rho_k \|\widehat{V}_k\|_2$ (`geppGrowthFactor`).
3. **Finite-precision DEIM spectral amplification bounds**: nonsingularity of
   $\widehat{P}^{\mathsf{T}} \widehat{V}_k$ and $\widehat{W}_k^{\mathsf{T}} \widehat{Q}$ and the
   bound $\widehat{\eta}_p \le \frac{2^k \sqrt{m k / 3}}{\sigma_{\min}(\widehat{V}_k) -
   (1 + 2^k \sqrt{m k / 3}) \gamma_k^D \rho_k \|\widehat{V}_k\|_2}$ in general and constructive
   `flGeppDeimIndices` forms.
4. **Precision-selection guidance and end-to-end mixed-precision DEIM-CUR bound**:
   $\gamma_k(u_D) - k u_D = (k u_D)^2 / (1 - k u_D) = O(u_D^2)$, relative closeness to the
   exact-DEIM bound, growth-ratio equivalence, and the mixed-precision `curApprox` bound.
5. **Non-degenerate intended-domain witness**: nonsingular $3 \times 3$ matrix $A$ ($k = 1$),
   non-orthonormal $\widehat{V}_1, \widehat{W}_1$, and IEEE-754 `fp16` (`rnBinade 11`).

## Main declarations

- `Papers.«arxiv-2609.24509».IsIEEEFloatRound`, `Papers.«arxiv-2609.24509».isIEEEFloatRound_id`,
  `Papers.«arxiv-2609.24509».isIEEEFloatRound_rnBinade`,
  `Papers.«arxiv-2609.24509».isIEEEFloatRound_fp64`,
  `Papers.«arxiv-2609.24509».isIEEEFloatRound_fp32`,
  `Papers.«arxiv-2609.24509».isIEEEFloatRound_fp16`,
  `Papers.«arxiv-2609.24509».isIEEEFloatRound_q52`.
- `Papers.«arxiv-2609.24509».geppGrowthFactor`, `Papers.«arxiv-2609.24509».flGeppPerm`,
  `Papers.«arxiv-2609.24509».flGeppDeimIndices`, `Papers.«arxiv-2609.24509».flGeppL`,
  `Papers.«arxiv-2609.24509».flGeppT`, `Papers.«arxiv-2609.24509».flGeppBackwardError`,
  `Papers.«arxiv-2609.24509».entryAbs_flGeppBackwardError_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_flGeppBackwardError_le_entryAbs`,
  `Papers.«arxiv-2609.24509».l2_opNorm_flGeppBackwardError_le`.
- `Papers.«arxiv-2609.24509».leftAmpFactor_fp_gepp_le`,
  `Papers.«arxiv-2609.24509».rightAmpFactor_fp_gepp_le`,
  `Papers.«arxiv-2609.24509».leftAmpFactor_flGeppDeimIndices_le`,
  `Papers.«arxiv-2609.24509».rightAmpFactor_flGeppDeimIndices_le`,
  `Papers.«arxiv-2609.24509».ampFactors_flGeppDeimIndices_le`.
- `Papers.«arxiv-2609.24509».highamGamma_sub_mul_eq`,
  `Papers.«arxiv-2609.24509».isBigO_highamGamma_sub_mul`,
  `Papers.«arxiv-2609.24509».leftAmpFactor_flGeppDeimIndices_le_inv_one_sub_mul_exact`,
  `Papers.«arxiv-2609.24509».fp_gepp_growth_ratio_lt_one_iff`,
  `Papers.«arxiv-2609.24509».leftAmpFactor_flGeppDeimIndices_of_growth_ratio_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_sub_curApprox_flGeppDeim_le`,
  `Papers.«arxiv-2609.24509».fp_deim_cur_witness_fin_three`.

## Source correspondence

- `fpDEIM.tex`, Section 4 (`\label{sec:fpDEIM}`):
  - Equations (`\label{eq:eta-hat}`, `\label{eq:finite-lu-backward}`, lines 11–29):
    `IsIEEEFloatRound`, `geppGrowthFactor`, `flGeppPerm`, `flGeppDeimIndices`, `flGeppL`,
    `flGeppT`, `flGeppBackwardError`, `entryAbs_flGeppBackwardError_le`,
    `l2_opNorm_flGeppBackwardError_le`.
  - Lemma 4.1 (`\label{lem:eta-bound-fp}`, `\label{eq:assumptions}`, `\label{eq:eta-bound-fp}`,
    lines 31–76): `leftAmpFactor_fp_gepp_le`, `rightAmpFactor_fp_gepp_le`,
    `leftAmpFactor_flGeppDeimIndices_le`, `rightAmpFactor_flGeppDeimIndices_le`,
    `ampFactors_flGeppDeimIndices_le`, `l2_opNorm_sub_curApprox_flGeppDeim_le`.
  - Remark 4.2 (`\label{eq:uDEIM}`, lines 83–104): `highamGamma_sub_mul_eq`,
    `isBigO_highamGamma_sub_mul`, `leftAmpFactor_flGeppDeimIndices_le_inv_one_sub_mul_exact`,
    `fp_gepp_growth_ratio_lt_one_iff`, `leftAmpFactor_flGeppDeimIndices_of_growth_ratio_le`.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_24509

/-! ### 1. IEEE-Compatible Monotone Symmetric Floating-Point Rounding -/

section IEEEFloatRound

/-- IEEE-compatible monotone symmetric floating-point rounding operator `fl : ℝ → ℝ` with unit
roundoff `u ≥ 0`: every `fl x` satisfies `FloatingPoint.IsFloatRound u x (fl x)`, `fl` is monotone
and odd (`fl (-x) = -fl x`), and `fl 1 = 1`. -/
def IsIEEEFloatRound (u : ℝ) (fl : ℝ → ℝ) : Prop :=
  0 ≤ u ∧ (∀ x : ℝ, FloatingPoint.IsFloatRound u x (fl x)) ∧ Monotone fl ∧
    (∀ x : ℝ, fl (-x) = -fl x) ∧ fl 1 = 1

/-- Unfolded definition of `IsIEEEFloatRound`. -/
theorem isIEEEFloatRound_def (u : ℝ) (fl : ℝ → ℝ) :
    IsIEEEFloatRound u fl =
      (0 ≤ u ∧ (∀ x : ℝ, FloatingPoint.IsFloatRound u x (fl x)) ∧ Monotone fl ∧
        (∀ x : ℝ, fl (-x) = -fl x) ∧ fl 1 = 1) := by rfl

/-- Characterization of `IsIEEEFloatRound`. -/
@[simp, grind =] theorem isIEEEFloatRound_iff (u : ℝ) (fl : ℝ → ℝ) :
    IsIEEEFloatRound u fl ↔
      0 ≤ u ∧ (∀ x : ℝ, FloatingPoint.IsFloatRound u x (fl x)) ∧ Monotone fl ∧
        (∀ x : ℝ, fl (-x) = -fl x) ∧ fl 1 = 1 := by rfl

theorem IsIEEEFloatRound.nonneg {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) : 0 ≤ u := h.1
theorem IsIEEEFloatRound.isFloatRound {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) (x : ℝ) :
    FloatingPoint.IsFloatRound u x (fl x) := h.2.1 x
theorem IsIEEEFloatRound.mono {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) : Monotone fl :=
  h.2.2.1
theorem IsIEEEFloatRound.map_neg {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) (x : ℝ) :
    fl (-x) = -fl x := h.2.2.2.1 x
theorem IsIEEEFloatRound.map_one {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) : fl 1 = 1 :=
  h.2.2.2.2

/-- Every `IsIEEEFloatRound` rounding map fixes `0`. -/
theorem IsIEEEFloatRound.map_zero {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) : fl 0 = 0 := by
  obtain ⟨δ, _, h0⟩ := (FloatingPoint.isFloatRound_iff u 0 (fl 0)).mp (h.isFloatRound 0)
  simpa using h0

/-- Every `IsIEEEFloatRound` rounding map fixes `-1`. -/
theorem IsIEEEFloatRound.map_neg_one {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) :
    fl (-1) = -1 := by rw [h.map_neg, h.map_one]

/-- Every `IsIEEEFloatRound` rounding map preserves `[0, ∞)`. -/
theorem IsIEEEFloatRound.nonneg_of_nonneg {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fl x := by simpa only [h.map_zero] using h.mono hx

/-- Unit-interval preservation: if `|x| ≤ 1`, then `|fl x| ≤ 1` (ensuring partial-pivoting
multipliers satisfy `|Lhat i j| ≤ 1`). -/
theorem IsIEEEFloatRound.abs_le_one {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) {x : ℝ}
    (hx : |x| ≤ 1) : |fl x| ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by simpa only [h.map_neg_one] using h.mono hlo,
    by simpa only [h.map_one] using h.mono hhi⟩

/-- Absolute rounding error bound `|fl x - x| ≤ u * |x|`. -/
theorem IsIEEEFloatRound.abs_sub_le {u : ℝ} {fl : ℝ → ℝ} (h : IsIEEEFloatRound u fl) (x : ℝ) :
    |fl x - x| ≤ u * |x| := (h.isFloatRound x).abs_sub_le

/-- Exact real arithmetic `id` satisfies `IsIEEEFloatRound 0 id`. -/
theorem isIEEEFloatRound_id : IsIEEEFloatRound 0 id :=
  ⟨le_rfl, fun x ↦ FloatingPoint.isFloatRound_self le_rfl x, monotone_id, fun _ ↦ rfl, rfl⟩

/-- IEEE-754 radix-2 precision-`p` round-to-nearest ties-to-even (`FloatingPoint.rnBinade p`)
satisfies `IsIEEEFloatRound (FloatingPoint.unitRoundoff p)` for every `1 ≤ p`. -/
theorem isIEEEFloatRound_rnBinade {p : ℕ} (hp : 1 ≤ p) :
    IsIEEEFloatRound (FloatingPoint.unitRoundoff p) (FloatingPoint.rnBinade p) :=
  ⟨(FloatingPoint.unitRoundoff_pos p).le, FloatingPoint.isFloatRound_rnBinade p,
    FloatingPoint.rnBinade_mono hp, FloatingPoint.rnBinade_neg p, FloatingPoint.rnBinade_one hp⟩

/-- Bridge `fp64UnitRoundoff = FloatingPoint.unitRoundoff 53`. -/
theorem fp64UnitRoundoff_eq_unitRoundoff : fp64UnitRoundoff = FloatingPoint.unitRoundoff 53 := by
  rw [fp64UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Bridge `fp32UnitRoundoff = FloatingPoint.unitRoundoff 24`. -/
theorem fp32UnitRoundoff_eq_unitRoundoff : fp32UnitRoundoff = FloatingPoint.unitRoundoff 24 := by
  rw [fp32UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Bridge `fp16UnitRoundoff = FloatingPoint.unitRoundoff 11`. -/
theorem fp16UnitRoundoff_eq_unitRoundoff : fp16UnitRoundoff = FloatingPoint.unitRoundoff 11 := by
  rw [fp16UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Bridge `q52UnitRoundoff = FloatingPoint.unitRoundoff 3`. -/
theorem q52UnitRoundoff_eq_unitRoundoff : q52UnitRoundoff = FloatingPoint.unitRoundoff 3 := by
  rw [q52UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- IEEE-754 `fp64` (`p = 53`) round-to-nearest satisfies `IsIEEEFloatRound fp64UnitRoundoff`. -/
theorem isIEEEFloatRound_fp64 : IsIEEEFloatRound fp64UnitRoundoff (FloatingPoint.rnBinade 53) :=
  fp64UnitRoundoff_eq_unitRoundoff ▸ isIEEEFloatRound_rnBinade (by decide)

/-- IEEE-754 `fp32` (`p = 24`) round-to-nearest satisfies `IsIEEEFloatRound fp32UnitRoundoff`. -/
theorem isIEEEFloatRound_fp32 : IsIEEEFloatRound fp32UnitRoundoff (FloatingPoint.rnBinade 24) :=
  fp32UnitRoundoff_eq_unitRoundoff ▸ isIEEEFloatRound_rnBinade (by decide)

/-- IEEE-754 `fp16` (`p = 11`) round-to-nearest satisfies `IsIEEEFloatRound fp16UnitRoundoff`. -/
theorem isIEEEFloatRound_fp16 : IsIEEEFloatRound fp16UnitRoundoff (FloatingPoint.rnBinade 11) :=
  fp16UnitRoundoff_eq_unitRoundoff ▸ isIEEEFloatRound_rnBinade (by decide)

/-- Quarter-precision `q52` (`p = 3`) round-to-nearest satisfies
`IsIEEEFloatRound q52UnitRoundoff`. -/
theorem isIEEEFloatRound_q52 : IsIEEEFloatRound q52UnitRoundoff (FloatingPoint.rnBinade 3) :=
  q52UnitRoundoff_eq_unitRoundoff ▸ isIEEEFloatRound_rnBinade (by decide)

end IEEEFloatRound

/-! ### 2. Constructive Rectangular Floating-Point GEPP DEIM and Backward Error -/

section ConstructiveGEPP

/-- Rectangular GEPP growth factor $\rho_k = \||\widehat{L}| |\widehat{T}|\|_2 / \|\widehat{V}\|_2$
for computed factors $\widehat{L} \in \mathbb{R}^{m \times k}$ and
$\widehat{T} \in \mathbb{R}^{k \times k}$ of $\widehat{V} \in \mathbb{R}^{m \times k}$. -/
noncomputable def geppGrowthFactor {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] (Lhat : Matrix m k ℝ) (That : Matrix k k ℝ)
    (Vhat : Matrix m k ℝ) : ℝ := ‖Lhat.entryAbs * That.entryAbs‖ / ‖Vhat‖

/-- Unfolded definition of `geppGrowthFactor`. -/
theorem geppGrowthFactor_def {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] (Lhat : Matrix m k ℝ) (That : Matrix k k ℝ)
    (Vhat : Matrix m k ℝ) :
    geppGrowthFactor Lhat That Vhat = ‖Lhat.entryAbs * That.entryAbs‖ / ‖Vhat‖ := by rfl

/-- Nonnegativity of `geppGrowthFactor`. -/
theorem geppGrowthFactor_nonneg {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] (Lhat : Matrix m k ℝ) (That : Matrix k k ℝ)
    (Vhat : Matrix m k ℝ) : 0 ≤ geppGrowthFactor Lhat That Vhat :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact cancellation `geppGrowthFactor Lhat That Vhat * ‖Vhat‖ = ‖Lhat.entryAbs * That.entryAbs‖`
whenever `Vhat ≠ 0`. -/
theorem geppGrowthFactor_mul_norm_eq {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] (Lhat : Matrix m k ℝ) (That : Matrix k k ℝ)
    {Vhat : Matrix m k ℝ} (hV : Vhat ≠ 0) :
    geppGrowthFactor Lhat That Vhat * ‖Vhat‖ = ‖Lhat.entryAbs * That.entryAbs‖ :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)

/-- Euclidean spectral-norm monotonicity under entrywise absolute-value domination: if
`|X i j| ≤ Y i j` for all `i, j`, then `‖X‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_le_of_entryAbs_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {X Y : Matrix m n ℝ} (hXY : ∀ i j, |X i j| ≤ Y i j) :
    ‖X‖ ≤ ‖Y‖ := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg Y) fun v ↦ ?_
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ |v.ofLp j|
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w, Real.norm_eq_abs]
  have hpt : ∀ i : m, ‖(X.toEuclideanLin v).ofLp i‖ ≤ ‖(Y.toEuclideanLin w).ofLp i‖ := fun i ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hX_val : (X.toEuclideanLin v).ofLp i = ∑ j : n, X i j * v.ofLp j := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hY_val : (Y.toEuclideanLin w).ofLp i = ∑ j : n, Y i j * |v.ofLp j| := by
      simp [w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hY_nn : 0 ≤ ∑ j : n, Y i j * |v.ofLp j| :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg ((abs_nonneg _).trans (hXY i j)) (abs_nonneg _)
    rw [hX_val, hY_val, abs_of_nonneg hY_nn]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hXY i j) (abs_nonneg _)
  have hsq : ‖X.toEuclideanLin v‖ ^ 2 ≤ ‖Y.toEuclideanLin w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans
    ((Matrix.norm_toEuclideanLin_le Y w).trans (by rw [hw_norm]))

private def geppCandFinset (m s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun r : Fin m ↦ s ≤ (r : ℕ)

private lemma geppCandFinset_nonempty {m s : ℕ} (hsm : s < m) :
    (geppCandFinset m s).Nonempty :=
  ⟨⟨s, hsm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

private noncomputable def geppMaxFinset {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (col : Fin k) : Finset (Fin m) :=
  (geppCandFinset m s).filter fun r : Fin m ↦
    ∀ r' ∈ geppCandFinset m s, |A (π r') col| ≤ |A (π r) col|

private lemma geppMaxFinset_nonempty {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (hsm : s < m) (col : Fin k) :
    (geppMaxFinset A π s col).Nonempty := by
  obtain ⟨r, hrC, hrmax⟩ := Finset.exists_max_image (geppCandFinset m s)
    (fun r : Fin m ↦ |A (π r) col|) (geppCandFinset_nonempty hsm)
  exact ⟨r, Finset.mem_filter.mpr ⟨hrC, hrmax⟩⟩

private noncomputable def geppPivotPos {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (hsm : s < m) (col : Fin k) : Fin m :=
  (geppMaxFinset A π s col).min' (geppMaxFinset_nonempty A π s hsm col)

private lemma geppPivotPos_ge {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (hsm : s < m) (col : Fin k) :
    s ≤ (geppPivotPos A π s hsm col : ℕ) :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp
    (Finset.min'_mem (geppMaxFinset A π s col) (geppMaxFinset_nonempty A π s hsm col))).1).2

private lemma geppPivotPos_max {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (hsm : s < m) (col : Fin k)
    {r' : Fin m} (hr' : s ≤ (r' : ℕ)) :
    |A (π r') col| ≤ |A (π (geppPivotPos A π s hsm col)) col| :=
  (Finset.mem_filter.mp (Finset.min'_mem (geppMaxFinset A π s col)
    (geppMaxFinset_nonempty A π s hsm col))).2 r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)

private noncomputable def geppNextPerm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (hs : s < k) (hkm : k ≤ m) : Equiv.Perm (Fin m) :=
  π * Equiv.swap ⟨s, hs.trans_le hkm⟩ (geppPivotPos A π s (hs.trans_le hkm) ⟨s, hs⟩)

private noncomputable def geppColL (fl : ℝ → ℝ) {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π_next : Equiv.Perm (Fin m)) (s : ℕ) (hs : s < k) (hkm : k ≤ m) (i : Fin m) : ℝ :=
  let r : ℕ := (π_next.symm i : ℕ)
  if r < s then 0 else if r = s then 1
  else fl (A i ⟨s, hs⟩ / A (π_next ⟨s, hs.trans_le hkm⟩) ⟨s, hs⟩)

private noncomputable def geppRowT {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π_next : Equiv.Perm (Fin m)) (s : ℕ) (_hs : s < k) (hkm : k ≤ m) (j : Fin k) : ℝ :=
  if (j : ℕ) < s then 0 else A (π_next ⟨s, _hs.trans_le hkm⟩) j

private noncomputable def geppNextMat (fl : ℝ → ℝ) {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π_next : Equiv.Perm (Fin m)) (s : ℕ) (hs : s < k) (hkm : k ≤ m) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if s < (π_next.symm i : ℕ) ∧ s < (j : ℕ) then
      fl (A i j - fl (geppColL fl A π_next s hs hkm i * geppRowT A π_next s hs hkm j))
    else A i j

private noncomputable def flGeppState (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    (s : ℕ) → s ≤ k → Matrix (Fin m) (Fin k) ℝ × Equiv.Perm (Fin m)
  | 0, _ => (Vhat, 1)
  | s + 1, hs =>
    let prev := flGeppState fl hkm Vhat s (Nat.le_of_succ_le hs)
    let π_next := geppNextPerm prev.1 prev.2 s hs hkm
    (geppNextMat fl prev.1 π_next s hs hkm, π_next)

/-- Final pivot permutation `π_k : Equiv.Perm (Fin m)` produced by `k`-step floating-point GEPP
on `Vhat : Matrix (Fin m) (Fin k) ℝ` (`k ≤ m`). -/
noncomputable def flGeppPerm (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) : Equiv.Perm (Fin m) :=
  (flGeppState fl hkm Vhat k le_rfl).2

/-- Finite-precision DEIM index vector `phat : Fin k → Fin m` (`j ↦ π_k (Fin.castLE hkm j)`)
recording the first `k` pivot rows selected by floating-point GEPP on `Vhat`. -/
noncomputable def flGeppDeimIndices (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) : Fin k → Fin m :=
  fun j ↦ flGeppPerm fl hkm Vhat (Fin.castLE hkm j)

/-- Unfolded definition of `flGeppDeimIndices`. -/
theorem flGeppDeimIndices_def (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    flGeppDeimIndices fl hkm Vhat = fun j ↦ flGeppPerm fl hkm Vhat (Fin.castLE hkm j) := by rfl

@[simp, grind =] theorem flGeppDeimIndices_apply (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) :
    flGeppDeimIndices fl hkm Vhat j = flGeppPerm fl hkm Vhat (Fin.castLE hkm j) := by rfl

/-- The finite-precision GEPP DEIM index map `flGeppDeimIndices` is unconditionally injective. -/
theorem flGeppDeimIndices_injective (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    Function.Injective (flGeppDeimIndices fl hkm Vhat) :=
  (flGeppPerm fl hkm Vhat).injective.comp (Fin.castLE_injective hkm)

/-- Computed multiplier matrix $\widehat{L} \in \mathbb{R}^{m \times k}$ of `k`-step rectangular
floating-point GEPP on `Vhat`. -/
noncomputable def flGeppL (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i s ↦
    let prev := flGeppState fl hkm Vhat s.1 (Nat.le_of_lt s.isLt)
    geppColL fl prev.1 (geppNextPerm prev.1 prev.2 s.1 s.isLt hkm) s.1 s.isLt hkm i

/-- Computed upper-triangular factor $\widehat{T} \in \mathbb{R}^{k \times k}$ of `k`-step
rectangular floating-point GEPP on `Vhat`. -/
noncomputable def flGeppT (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun s j ↦
    let prev := flGeppState fl hkm Vhat s.1 (Nat.le_of_lt s.isLt)
    geppRowT prev.1 (geppNextPerm prev.1 prev.2 s.1 s.isLt hkm) s.1 s.isLt hkm j

/-- Rectangular GEPP backward-error matrix
$\Delta V = \widehat{L} \widehat{T} - \widehat{V}_k \in \mathbb{R}^{m \times k}$. -/
noncomputable def flGeppBackwardError (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  flGeppL fl hkm Vhat * flGeppT fl hkm Vhat - Vhat

/-- Unfolded definition of `flGeppBackwardError`. -/
theorem flGeppBackwardError_def (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    flGeppBackwardError fl hkm Vhat = flGeppL fl hkm Vhat * flGeppT fl hkm Vhat - Vhat := by rfl

/-- Exact additive decomposition $\widehat{V}_k + \Delta V = \widehat{L} \widehat{T}$. -/
@[simp, grind =] theorem add_flGeppBackwardError (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    Vhat + flGeppBackwardError fl hkm Vhat = flGeppL fl hkm Vhat * flGeppT fl hkm Vhat :=
  add_sub_cancel _ _

/-- `flGeppT` is upper triangular (`(flGeppT fl hkm Vhat).IsUpperTriangular`). -/
theorem flGeppT_isUpperTriangular (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) : (flGeppT fl hkm Vhat).IsUpperTriangular := fun s j hsj ↦ by
  change geppRowT _ _ s.1 s.isLt hkm j = 0; simp [geppRowT, show (j : ℕ) < (s : ℕ) from hsj]

private lemma flGeppState_perm_apply_of_lt (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    ∀ {s t : ℕ} (hst : s ≤ t) (ht : t ≤ k) (a : Fin m), (a : ℕ) < s →
      (flGeppState fl hkm Vhat t ht).2 a = (flGeppState fl hkm Vhat s (hst.trans ht)).2 a := by
  intro s t hst
  induction hst with
  | refl => intro _ _ _; rfl
  | @step u hsu ih =>
    intro hu1 a ha
    have hu : u ≤ k := Nat.le_of_succ_le hu1
    have hult : u < k := Nat.lt_of_succ_le hu1
    have hum : u < m := hult.trans_le hkm
    change geppNextPerm (flGeppState fl hkm Vhat u hu).1 (flGeppState fl hkm Vhat u hu).2
      u hult hkm a = _
    dsimp only [geppNextPerm, Equiv.Perm.mul_apply]
    have hau : (a : ℕ) < u := ha.trans_le hsu
    have hge := geppPivotPos_ge (flGeppState fl hkm Vhat u hu).1
      (flGeppState fl hkm Vhat u hu).2 u hum ⟨u, hult⟩
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hau.ne (congrArg Fin.val h))
      (fun h ↦ (hau.trans_le hge).ne (congrArg Fin.val h))]
    exact ih hu a ha

private lemma gepp_symm_trichotomy (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) {s : ℕ} (hs : s < k) (i : Fin m) :
    let prev := flGeppState fl hkm Vhat s (Nat.le_of_lt hs)
    let π_next := geppNextPerm prev.1 prev.2 s hs hkm
    let π_k := flGeppPerm fl hkm Vhat
    (((π_next.symm i : ℕ) < s ↔ (π_k.symm i : ℕ) < s) ∧
      ((π_next.symm i : ℕ) = s ↔ (π_k.symm i : ℕ) = s) ∧
      (s < (π_next.symm i : ℕ) ↔ s < (π_k.symm i : ℕ))) := by
  have hs1 : s + 1 ≤ k := hs
  let π_s1 := (flGeppState fl hkm Vhat (s + 1) hs1).2
  let π_k := flGeppPerm fl hkm Vhat
  have hagrees : ∀ a : Fin m, (a : ℕ) ≤ s → π_k a = π_s1 a := fun a ha ↦
    flGeppState_perm_apply_of_lt fl hkm Vhat hs1 le_rfl a (Nat.lt_succ_of_le ha)
  have hle_iff : ∀ a : Fin m, (a : ℕ) ≤ s → (π_s1.symm i = a ↔ π_k.symm i = a) := fun a ha ↦ by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hagrees a ha]
  have hlt : (π_s1.symm i : ℕ) < s ↔ (π_k.symm i : ℕ) < s :=
    ⟨fun h ↦ by rwa [(hle_iff (π_s1.symm i) h.le).mp rfl],
      fun h ↦ by rwa [(hle_iff (π_k.symm i) h.le).mpr rfl]⟩
  have heq_s : (π_s1.symm i : ℕ) = s ↔ (π_k.symm i : ℕ) = s := by
    simpa [Fin.ext_iff] using hle_iff ⟨s, hs.trans_le hkm⟩ le_rfl
  have hgt : s < (π_s1.symm i : ℕ) ↔ s < (π_k.symm i : ℕ) := by omega
  exact ⟨hlt, heq_s, hgt⟩

private lemma gepp_abs_le_pivot {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin m)) (s : ℕ) (hs : s < k) (hkm : k ≤ m) (i : Fin m)
    (hi : s ≤ ((geppNextPerm A π s hs hkm).symm i : ℕ)) :
    |A i ⟨s, hs⟩| ≤ |A (geppNextPerm A π s hs hkm ⟨s, hs.trans_le hkm⟩) ⟨s, hs⟩| := by
  let s_fin : Fin m := ⟨s, hs.trans_le hkm⟩
  let r_max : Fin m := geppPivotPos A π s (hs.trans_le hkm) ⟨s, hs⟩
  let π_next := geppNextPerm A π s hs hkm
  have hpiv_eq : π_next s_fin = π r_max := by simp [π_next, geppNextPerm, s_fin, r_max]
  let r' : Fin m := Equiv.swap s_fin r_max (π_next.symm i)
  have hr'_ge : s ≤ (r' : ℕ) := by
    dsimp only [r']
    by_cases h1 : π_next.symm i = s_fin
    · rw [h1, Equiv.swap_apply_left]; exact geppPivotPos_ge A π s (hs.trans_le hkm) ⟨s, hs⟩
    · by_cases h2 : π_next.symm i = r_max
      · rw [h2, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  rw [(π_next.apply_symm_apply i).symm, hpiv_eq]
  exact geppPivotPos_max A π s (hs.trans_le hkm) ⟨s, hs⟩ hr'_ge

/-- Every entry of `flGeppL` has magnitude at most `1` under `IsIEEEFloatRound u_D fl`. -/
theorem abs_flGeppL_apply_le_one {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m k : ℕ} (hkm : k ≤ m) (Vhat : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (s : Fin k) :
    |flGeppL fl hkm Vhat i s| ≤ 1 := by
  let prev := flGeppState fl hkm Vhat s.1 (Nat.le_of_lt s.isLt)
  let π_next := geppNextPerm prev.1 prev.2 s.1 s.isLt hkm
  change |geppColL fl prev.1 π_next s.1 s.isLt hkm i| ≤ 1
  dsimp only [geppColL]
  split_ifs with hlt heq
  · norm_num
  · norm_num
  · have hgt : s.1 < (π_next.symm i : ℕ) := by omega
    refine hfl.abs_le_one ?_; rw [abs_div]
    exact div_le_one_of_le₀ (gepp_abs_le_pivot prev.1 prev.2 s.1 s.isLt hkm i hgt.le)
      (abs_nonneg _)

/-- Euclidean spectral-norm bound `‖flGeppL fl hkm Vhat‖ ≤ Real.sqrt (m * k)` under
`IsIEEEFloatRound u_D fl`. -/
theorem l2_opNorm_flGeppL_le {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m k : ℕ} (hkm : k ≤ m) (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    ‖flGeppL fl hkm Vhat‖ ≤ Real.sqrt ((m : ℝ) * k) := by
  refine (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul _).1.trans
    (Real.sqrt_le_sqrt ?_)
  calc ∑ i : Fin m, ∑ s : Fin k, ‖flGeppL fl hkm Vhat i s‖ ^ 2
      ≤ ∑ _i : Fin m, ∑ _s : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun s _ ↦ by
          rw [Real.norm_eq_abs]
          simpa only [one_pow] using
            pow_le_pow_left₀ (abs_nonneg _) (abs_flGeppL_apply_le_one hfl hkm Vhat i s) 2
    _ = (m : ℝ) * k := by simp

/-- Selected rows $\widehat{L}_1 = \widehat{P}^{\mathsf{T}} \widehat{L}$ have unit diagonal. -/
theorem transpose_deimSelectionMatrix_flGeppL_diag (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (s : Fin k) :
    ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ *
      flGeppL fl hkm Vhat) s s = 1 := by
  rw [Matrix.transpose_deimSelectionMatrix_mul]
  let i := flGeppDeimIndices fl hkm Vhat s
  have heq := (gepp_symm_trichotomy fl hkm Vhat s.isLt i).2.1.mpr
    (by simp [i, flGeppDeimIndices_apply])
  change geppColL fl _ _ s.1 s.isLt hkm i = 1; simp [geppColL, heq]

/-- Selected rows $\widehat{L}_1 = \widehat{P}^{\mathsf{T}} \widehat{L}$ vanish strictly above the
diagonal. -/
theorem transpose_deimSelectionMatrix_flGeppL_upper (fl : ℝ → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) {a s : Fin k} (has : a < s) :
    ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ *
      flGeppL fl hkm Vhat) a s = 0 := by
  rw [Matrix.transpose_deimSelectionMatrix_mul]
  let i := flGeppDeimIndices fl hkm Vhat a
  have hlt := (gepp_symm_trichotomy fl hkm Vhat s.isLt i).1.mpr
    (by simpa [i, flGeppDeimIndices_apply] using has)
  change geppColL fl _ _ s.1 s.isLt hkm i = 0; simp [geppColL, hlt]

/-- Selected top submatrix $\widehat{L}_1 = \widehat{P}^{\mathsf{T}} \widehat{L}$ is nonsingular
and satisfies $\|\widehat{L}_1^{-1}\|_2 \le 2^k / \sqrt{3}$ for $1 \le k \le m$. -/
theorem isUnit_and_l2_opNorm_inv_flGeppL_top_le {u_D : ℝ} {fl : ℝ → ℝ}
    (hfl : IsIEEEFloatRound u_D fl) {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    IsUnit ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ *
        flGeppL fl hkm Vhat) ∧
      ‖((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ *
          flGeppL fl hkm Vhat)⁻¹‖ ≤ (2 : ℝ) ^ k / Real.sqrt 3 := by
  refine l2_opNorm_inv_unitLowerTriangular_le hk _
    (transpose_deimSelectionMatrix_flGeppL_diag fl hkm Vhat)
    (fun a s has ↦ transpose_deimSelectionMatrix_flGeppL_upper fl hkm Vhat has) fun a s ↦ ?_
  rw [Matrix.transpose_deimSelectionMatrix_mul]; exact abs_flGeppL_apply_le_one hfl hkm Vhat _ s

private lemma one_sub_mul_le_one_sub_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * u ≤ (1 - u) ^ n
  | 0 => by simp
  | n + 1 => by
    have hmul := mul_le_mul_of_nonneg_right (one_sub_mul_le_one_sub_pow hu0 hu1 n)
      (by linarith : 0 ≤ 1 - u)
    have hnu : 0 ≤ (n : ℝ) * u * u := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hu0) hu0
    have hexp : (1 - (n : ℝ) * u) * (1 - u) = 1 - ((n : ℝ) + 1) * u + (n : ℝ) * u * u := by ring
    rw [pow_succ, Nat.cast_succ]; linarith

private lemma one_add_delta_bounds {u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ : |δ| ≤ u) :
    0 < 1 + δ ∧ (1 - u ≤ 1 + δ ∧ 1 + δ ≤ (1 - u)⁻¹) ∧
      (1 - u ≤ (1 + δ)⁻¹ ∧ (1 + δ)⁻¹ ≤ (1 - u)⁻¹) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hδ
  have h1u : 0 < 1 - u := by linarith
  have hpos : 0 < 1 + δ := by linarith
  have hup : 1 + δ ≤ (1 - u)⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ h1u]; nlinarith
  exact ⟨hpos, ⟨by linarith, hup⟩, by simpa only [inv_inv] using inv_anti₀ hpos hup,
    inv_anti₀ h1u (by linarith)⟩

private lemma abs_sub_one_le_highamGamma_of_pow_bounds {k n : ℕ} (hnk : n ≤ k) {u P : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hku : (k : ℝ) * u < 1)
    (hlo : (1 - u) ^ n ≤ P) (hhi : P ≤ ((1 - u)⁻¹) ^ n) :
    |P - 1| ≤ highamGamma k u := by
  have h1ku : 0 < 1 - (k : ℝ) * u := by linarith
  have hnk_mul : (n : ℝ) * u ≤ (k : ℝ) * u :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) hu0
  have hpow_ge : 1 - (k : ℝ) * u ≤ (1 - u) ^ n :=
    (by linarith : 1 - (k : ℝ) * u ≤ 1 - (n : ℝ) * u).trans
      (one_sub_mul_le_one_sub_pow hu0 hu1.le n)
  have hP_lo : 1 - highamGamma k u ≤ P := by
    linarith [le_highamGamma k hu0 hku, hpow_ge.trans hlo]
  have hP_hi : P ≤ 1 + highamGamma k u := by
    have hgamma_eq : (1 - (k : ℝ) * u)⁻¹ = 1 + highamGamma k u := by
      rw [highamGamma_def, inv_eq_one_div]; field_simp [h1ku.ne']; ring
    exact hhi.trans ((inv_pow (1 - u) n) ▸ (inv_anti₀ h1ku hpow_ge).trans hgamma_eq.le)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma gepp_unroll_prefix {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m k : ℕ} (hkm : k ≤ m) (hu1 : u_D < 1) (hku : (k : ℝ) * u_D < 1)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    ∀ {n : ℕ} (hn : n ≤ min ((flGeppPerm fl hkm Vhat).symm i : ℕ) j.1),
      ∃ (P_rem : ℝ) (P_sum : Fin n → ℝ),
        (1 - u_D) ^ n ≤ P_rem ∧ P_rem ≤ ((1 - u_D)⁻¹) ^ n ∧
        (∀ a : Fin n, |P_sum a - 1| ≤ highamGamma k u_D) ∧
        Vhat i j =
          (flGeppState fl hkm Vhat n ((hn.trans (Nat.min_le_right _ _)).trans j.isLt.le)).1 i j *
            P_rem +
          ∑ a : Fin n,
            flGeppL fl hkm Vhat i ⟨a.1, (a.isLt.trans_le (hn.trans (Nat.min_le_right _ _))).trans
              j.isLt⟩ *
            flGeppT fl hkm Vhat ⟨a.1, (a.isLt.trans_le (hn.trans (Nat.min_le_right _ _))).trans
              j.isLt⟩ j * P_sum a
  | 0, _ => ⟨1, Fin.elim0, by simp, by simp, fun a ↦ a.elim0, by simp [flGeppState]⟩
  | n + 1, hn1 => by
    have hn : n ≤ min ((flGeppPerm fl hkm Vhat).symm i : ℕ) j.1 := Nat.le_of_succ_le hn1
    obtain ⟨P_rem, P_sum, hrem_lo, hrem_hi, hsum_bd, hv_eq⟩ :=
      gepp_unroll_prefix hfl hkm hu1 hku Vhat i j hn
    have hn_lt_r : n < ((flGeppPerm fl hkm Vhat).symm i : ℕ) :=
      Nat.lt_of_succ_le (hn1.trans (Nat.min_le_left _ _))
    have hn_lt_j : n < j.1 := Nat.lt_of_succ_le (hn1.trans (Nat.min_le_right _ _))
    have hn_lt_k : n < k := hn_lt_j.trans j.isLt
    let s_fin : Fin k := ⟨n, hn_lt_k⟩
    let prev := flGeppState fl hkm Vhat n hn_lt_k.le
    let π_next := geppNextPerm prev.1 prev.2 n hn_lt_k hkm
    have hgt_next : n < (π_next.symm i : ℕ) :=
      (gepp_symm_trichotomy fl hkm Vhat hn_lt_k i).2.2.mpr hn_lt_r
    have hstep_eq : (flGeppState fl hkm Vhat (n + 1) hn_lt_k).1 i j =
        fl (prev.1 i j - fl (flGeppL fl hkm Vhat i s_fin * flGeppT fl hkm Vhat s_fin j)) := by
      change geppNextMat fl prev.1 π_next n hn_lt_k hkm i j = _
      simp [geppNextMat, hgt_next, hn_lt_j, flGeppL, flGeppT, prev, π_next, s_fin]
    obtain ⟨μ, hμ, hfl_mul⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (hfl.isFloatRound (flGeppL fl hkm Vhat i s_fin * flGeppT fl hkm Vhat s_fin j))
    obtain ⟨δ, hδ, hfl_sub⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (hfl.isFloatRound
        (prev.1 i j - fl (flGeppL fl hkm Vhat i s_fin * flGeppT fl hkm Vhat s_fin j)))
    obtain ⟨h1δ_pos, _, hinvδ_lo, hinvδ_hi⟩ := one_add_delta_bounds hfl.nonneg hu1 hδ
    obtain ⟨_, ⟨h1μ_lo, h1μ_hi⟩, _⟩ := one_add_delta_bounds hfl.nonneg hu1 hμ
    have hA_unroll : prev.1 i j =
        (flGeppState fl hkm Vhat (n + 1) hn_lt_k).1 i j * (1 + δ)⁻¹ +
          flGeppL fl hkm Vhat i s_fin * flGeppT fl hkm Vhat s_fin j * (1 + μ) := by
      rw [hstep_eq, hfl_sub, hfl_mul, mul_inv_cancel_right₀ h1δ_pos.ne']; ring
    have h1u_pos : 0 < 1 - u_D := by linarith [hfl.nonneg]
    have hPrem_nn : 0 ≤ P_rem := (pow_nonneg h1u_pos.le n).trans hrem_lo
    let P_rem' : ℝ := (1 + δ)⁻¹ * P_rem
    let Q_last : ℝ := (1 + μ) * P_rem
    have hPrem'_lo : (1 - u_D) ^ (n + 1) ≤ P_rem' := by
      rw [pow_succ']
      exact mul_le_mul hinvδ_lo hrem_lo (pow_nonneg h1u_pos.le n) (h1u_pos.le.trans hinvδ_lo)
    have hPrem'_hi : P_rem' ≤ ((1 - u_D)⁻¹) ^ (n + 1) := by
      rw [pow_succ']; exact mul_le_mul hinvδ_hi hrem_hi hPrem_nn (inv_nonneg.mpr h1u_pos.le)
    have hQ_lo : (1 - u_D) ^ (n + 1) ≤ Q_last := by
      rw [pow_succ']
      exact mul_le_mul h1μ_lo hrem_lo (pow_nonneg h1u_pos.le n) (h1u_pos.le.trans h1μ_lo)
    have hQ_hi : Q_last ≤ ((1 - u_D)⁻¹) ^ (n + 1) := by
      rw [pow_succ']; exact mul_le_mul h1μ_hi hrem_hi hPrem_nn (inv_nonneg.mpr h1u_pos.le)
    have hQ_bd : |Q_last - 1| ≤ highamGamma k u_D :=
      abs_sub_one_le_highamGamma_of_pow_bounds hn_lt_k hfl.nonneg hu1 hku hQ_lo hQ_hi
    let P_sum' : Fin (n + 1) → ℝ := Fin.snoc P_sum Q_last
    refine ⟨P_rem', P_sum', hPrem'_lo, hPrem'_hi, fun a ↦ ?_, ?_⟩
    · refine Fin.lastCases (by simpa only [P_sum', Fin.snoc_last] using hQ_bd)
        (fun a₀ ↦ by simpa only [P_sum', Fin.snoc_castSucc] using hsum_bd a₀) a
    · rw [Fin.sum_univ_castSucc]
      simp only [P_sum', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      change Vhat i j = (flGeppState fl hkm Vhat (n + 1) hn_lt_k).1 i j * P_rem' +
        ((∑ x : Fin n, flGeppL fl hkm Vhat i ⟨x.1, _⟩ * flGeppT fl hkm Vhat ⟨x.1, _⟩ j *
          P_sum x) + flGeppL fl hkm Vhat i s_fin * flGeppT fl hkm Vhat s_fin j * Q_last)
      rw [hv_eq]; change prev.1 i j * P_rem + _ = _; rw [hA_unroll]
      dsimp only [P_rem', Q_last]; ring

/-- **Higham's rectangular GEPP componentwise backward error theorem**: under
`IsIEEEFloatRound u_D fl`, `k ≤ m`, and `(k : ℝ) * u_D < 1`, every entry of
`ΔV = flGeppL fl hkm Vhat * flGeppT fl hkm Vhat - Vhat` satisfies
`|ΔV i j| ≤ highamGamma k u_D * ((flGeppL fl hkm Vhat).entryAbs *
(flGeppT fl hkm Vhat).entryAbs) i j`. -/
theorem entryAbs_flGeppBackwardError_le {u_D : ℝ} {fl : ℝ → ℝ}
    (hfl : IsIEEEFloatRound u_D fl) {m k : ℕ} (hkm : k ≤ m)
    (hku : (k : ℝ) * u_D < 1) (Vhat : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (j : Fin k) :
    |flGeppBackwardError fl hkm Vhat i j| ≤
      highamGamma k u_D *
        ((flGeppL fl hkm Vhat).entryAbs * (flGeppT fl hkm Vhat).entryAbs) i j := by
  have hk_pos : 1 ≤ k := by have := j.isLt; omega
  have hu1 : u_D < 1 := by
    have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
    nlinarith [hfl.nonneg]
  let r : ℕ := ((flGeppPerm fl hkm Vhat).symm i : ℕ)
  let t : ℕ := min r j.1
  have ht_lt_k : t < k := (Nat.min_le_right r j.1).trans_lt j.isLt
  obtain ⟨P_rem, P_sum, hrem_lo, hrem_hi, hsum_bd, hv_unroll⟩ :=
    gepp_unroll_prefix hfl hkm hu1 hku Vhat i j (le_rfl : t ≤ min r j.1)
  have h1u_pos : 0 < 1 - u_D := by linarith [hfl.nonneg]
  have hPrem_nn : 0 ≤ P_rem := (pow_nonneg h1u_pos.le t).trans hrem_lo
  have hterm : ∃ P_term : ℝ, |P_term - 1| ≤ highamGamma k u_D ∧
      (flGeppState fl hkm Vhat t ht_lt_k.le).1 i j * P_rem =
        flGeppL fl hkm Vhat i ⟨t, ht_lt_k⟩ * flGeppT fl hkm Vhat ⟨t, ht_lt_k⟩ j * P_term ∧
      ∀ s : Fin k, t < s.1 → flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j = 0 := by
    by_cases hrj : r ≤ j.1
    · have ht_eq : t = r := Nat.min_eq_left hrj
      let t_fin : Fin k := ⟨t, ht_lt_k⟩
      let prev_t := flGeppState fl hkm Vhat t ht_lt_k.le
      let π_next_t := geppNextPerm prev_t.1 prev_t.2 t ht_lt_k hkm
      have hsymm_eq : (π_next_t.symm i : ℕ) = t :=
        (gepp_symm_trichotomy fl hkm Vhat ht_lt_k i).2.1.mpr ht_eq.symm
      have hpiv_i : π_next_t ⟨t, ht_lt_k.trans_le hkm⟩ = i :=
        π_next_t.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext hsymm_eq.symm)
      have hL_t : flGeppL fl hkm Vhat i t_fin = 1 := by
        change geppColL fl prev_t.1 π_next_t t ht_lt_k hkm i = 1; simp [geppColL, hsymm_eq]
      have hT_t : flGeppT fl hkm Vhat t_fin j = prev_t.1 i j := by
        change geppRowT prev_t.1 π_next_t t ht_lt_k hkm j = prev_t.1 i j
        simp [geppRowT, not_lt.mpr (ht_eq ▸ hrj), hpiv_i]
      refine ⟨P_rem, abs_sub_one_le_highamGamma_of_pow_bounds ht_lt_k.le hfl.nonneg hu1 hku
        hrem_lo hrem_hi, by rw [hL_t, hT_t, one_mul], fun s hs_gt ↦ ?_⟩
      have hr_lt_s : r < s.1 := ht_eq ▸ hs_gt
      have hlt_next := (gepp_symm_trichotomy fl hkm Vhat s.isLt i).1.mpr hr_lt_s
      have hLs0 : flGeppL fl hkm Vhat i s = 0 := by
        change geppColL fl _ _ s.1 s.isLt hkm i = 0; simp [geppColL, hlt_next]
      rw [hLs0, zero_mul]
    · have hjr : j.1 < r := Nat.lt_of_not_ge hrj
      have ht_eq : t = j.1 := Nat.min_eq_right hjr.le
      let prev_j := flGeppState fl hkm Vhat t ht_lt_k.le
      let π_next_j := geppNextPerm prev_j.1 prev_j.2 t ht_lt_k hkm
      have hgt_next : t < (π_next_j.symm i : ℕ) :=
        (gepp_symm_trichotomy fl hkm Vhat ht_lt_k i).2.2.mpr (ht_eq ▸ hjr)
      have hj_fin : (⟨t, ht_lt_k⟩ : Fin k) = j := Fin.ext ht_eq
      have hT_jj : flGeppT fl hkm Vhat ⟨t, ht_lt_k⟩ j =
          prev_j.1 (π_next_j ⟨t, ht_lt_k.trans_le hkm⟩) j := by
        change geppRowT prev_j.1 π_next_j t ht_lt_k hkm j = _; simp [geppRowT, ht_eq]
      have hL_ij : flGeppL fl hkm Vhat i ⟨t, ht_lt_k⟩ =
          fl (prev_j.1 i ⟨t, ht_lt_k⟩ /
            prev_j.1 (π_next_j ⟨t, ht_lt_k.trans_le hkm⟩) ⟨t, ht_lt_k⟩) := by
        change geppColL fl prev_j.1 π_next_j t ht_lt_k hkm i = _
        simp [geppColL, not_lt.mpr hgt_next.le, hgt_next.ne']
      rw [hj_fin] at hL_ij hT_jj ⊢
      have htail_zero : ∀ s : Fin k, t < s.1 →
          flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j = 0 := fun s hs_gt ↦ by
        rw [flGeppT_isUpperTriangular fl hkm Vhat (Fin.lt_def.mpr (ht_eq ▸ hs_gt)), mul_zero]
      by_cases hpiv0 : prev_j.1 (π_next_j ⟨t, ht_lt_k.trans_le hkm⟩) j = 0
      · have hpiv_bd := gepp_abs_le_pivot prev_j.1 prev_j.2 t ht_lt_k hkm i hgt_next.le
        rw [hj_fin, hpiv0, abs_zero] at hpiv_bd
        refine ⟨1, by simpa using highamGamma_nonneg k hfl.nonneg hku, ?_, htail_zero⟩
        rw [abs_nonpos_iff.mp hpiv_bd, hT_jj, hpiv0, zero_mul, mul_zero, zero_mul]
      · obtain ⟨ν, hν, hfl_div⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
          (hfl.isFloatRound (prev_j.1 i j / prev_j.1 (π_next_j ⟨t, ht_lt_k.trans_le hkm⟩) j))
        obtain ⟨h1ν_pos, _, hinvν_lo, hinvν_hi⟩ := one_add_delta_bounds hfl.nonneg hu1 hν
        let P_term : ℝ := (1 + ν)⁻¹ * P_rem
        have hPt_lo : (1 - u_D) ^ (t + 1) ≤ P_term := by
          rw [pow_succ']
          exact mul_le_mul hinvν_lo hrem_lo (pow_nonneg h1u_pos.le t) (h1u_pos.le.trans hinvν_lo)
        have hPt_hi : P_term ≤ ((1 - u_D)⁻¹) ^ (t + 1) := by
          rw [pow_succ']; exact mul_le_mul hinvν_hi hrem_hi hPrem_nn (inv_nonneg.mpr h1u_pos.le)
        refine ⟨P_term, abs_sub_one_le_highamGamma_of_pow_bounds ht_lt_k hfl.nonneg hu1 hku
          hPt_lo hPt_hi, ?_, htail_zero⟩
        rw [hL_ij, hfl_div, hT_jj]; dsimp only [P_term]; field_simp [hpiv0, h1ν_pos.ne']; ring
  obtain ⟨P_term, hPterm_bd, hterm_eq, htail_zero⟩ := hterm
  let P_full : Fin k → ℝ := fun s ↦
    if hs : s.1 < t then P_sum ⟨s.1, hs⟩ else if s.1 = t then P_term else 1
  have hPfull_bd : ∀ s : Fin k, |1 - P_full s| ≤ highamGamma k u_D := fun s ↦ by
    rw [abs_sub_comm]; dsimp only [P_full]; split_ifs with hlt heq
    · exact hsum_bd ⟨s.1, hlt⟩
    · exact hPterm_bd
    · simpa using highamGamma_nonneg k hfl.nonneg hku
  have hv_sum : Vhat i j =
      ∑ s : Fin k, flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * P_full s := by
    rw [hv_unroll, hterm_eq]
    let S_lt : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦ s.1 < t
    let t_fin : Fin k := ⟨t, ht_lt_k⟩
    have ht_not : t_fin ∉ S_lt := by simp [S_lt, t_fin]
    have hsum_split : (∑ s : Fin k, flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * P_full s) =
        flGeppL fl hkm Vhat i t_fin * flGeppT fl hkm Vhat t_fin j * P_full t_fin +
          ∑ s ∈ S_lt, flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * P_full s := by
      rw [← Finset.sum_insert
        (f := fun s : Fin k ↦ flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * P_full s) ht_not]
      refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
      simp only [S_lt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      push Not at hs
      rw [htail_zero s (lt_of_le_of_ne hs.2 fun hv ↦ hs.1 (Fin.ext hv.symm)), zero_mul]
    have hbij : (∑ a : Fin t, flGeppL fl hkm Vhat i ⟨a.1, a.isLt.trans ht_lt_k⟩ *
          flGeppT fl hkm Vhat ⟨a.1, a.isLt.trans ht_lt_k⟩ j * P_sum a) =
        ∑ s ∈ S_lt, flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * P_full s :=
      Finset.sum_bij (fun a _ ↦ ⟨a.1, a.isLt.trans ht_lt_k⟩) (fun a _ ↦ by simp [S_lt, a.isLt])
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ ↦ by simp [P_full, a.isLt])
    rw [hsum_split, show P_full t_fin = P_term by simp [P_full, t_fin], ← hbij, add_comm]
  rw [flGeppBackwardError_def, Matrix.sub_apply, Matrix.mul_apply, hv_sum, ← Finset.sum_sub_distrib,
    show (∑ s : Fin k, (flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j -
      flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * P_full s)) =
      ∑ s : Fin k, flGeppL fl hkm Vhat i s * flGeppT fl hkm Vhat s j * (1 - P_full s) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    Matrix.mul_apply, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
    rw [abs_mul, abs_mul, Matrix.entryAbs_apply, Matrix.entryAbs_apply,
      show |flGeppL fl hkm Vhat i s| * |flGeppT fl hkm Vhat s j| * |1 - P_full s| =
        |1 - P_full s| * (|flGeppL fl hkm Vhat i s| * |flGeppT fl hkm Vhat s j|) by ring]
    exact mul_le_mul_of_nonneg_right (hPfull_bd s) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **Higham's rectangular GEPP spectral backward error bound (entryAbs form)**: under
`IsIEEEFloatRound u_D fl`, `k ≤ m`, and `(k : ℝ) * u_D < 1`,
`‖flGeppBackwardError fl hkm Vhat‖ ≤
highamGamma k u_D * ‖(flGeppL fl hkm Vhat).entryAbs * (flGeppT fl hkm Vhat).entryAbs‖`. -/
theorem l2_opNorm_flGeppBackwardError_le_entryAbs {u_D : ℝ} {fl : ℝ → ℝ}
    (hfl : IsIEEEFloatRound u_D fl) {m k : ℕ} (hkm : k ≤ m)
    (hku : (k : ℝ) * u_D < 1) (Vhat : Matrix (Fin m) (Fin k) ℝ) :
    ‖flGeppBackwardError fl hkm Vhat‖ ≤
      highamGamma k u_D *
        ‖(flGeppL fl hkm Vhat).entryAbs * (flGeppT fl hkm Vhat).entryAbs‖ := by
  have hγ : 0 ≤ highamGamma k u_D := highamGamma_nonneg k hfl.nonneg hku
  let M := (flGeppL fl hkm Vhat).entryAbs * (flGeppT fl hkm Vhat).entryAbs
  have hle : ‖flGeppBackwardError fl hkm Vhat‖ ≤ ‖highamGamma k u_D • M‖ :=
    l2_opNorm_le_of_entryAbs_le fun i j ↦ by
      simpa only [M, Matrix.smul_apply, smul_eq_mul] using
        entryAbs_flGeppBackwardError_le hfl hkm hku Vhat i j
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ] at hle

/-- **Higham's rectangular GEPP spectral backward error bound (growth-factor form)**: under
`IsIEEEFloatRound u_D fl`, `k ≤ m`, `(k : ℝ) * u_D < 1`, and `Vhat ≠ 0`,
`‖flGeppBackwardError fl hkm Vhat‖ ≤ highamGamma k u_D * geppGrowthFactor Lhat That Vhat *
‖Vhat‖`. -/
theorem l2_opNorm_flGeppBackwardError_le {u_D : ℝ} {fl : ℝ → ℝ}
    (hfl : IsIEEEFloatRound u_D fl) {m k : ℕ} (hkm : k ≤ m)
    (hku : (k : ℝ) * u_D < 1) {Vhat : Matrix (Fin m) (Fin k) ℝ} (hV : Vhat ≠ 0) :
    ‖flGeppBackwardError fl hkm Vhat‖ ≤
      highamGamma k u_D *
        geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ := by
  rw [mul_assoc, geppGrowthFactor_mul_norm_eq _ _ hV]
  exact l2_opNorm_flGeppBackwardError_le_entryAbs hfl hkm hku Vhat

end ConstructiveGEPP

/-! ### 3. Finite-Precision DEIM Spectral Amplification Bounds -/

section FinitePrecisionAmplification

private lemma isUnit_transpose_mul_comm_local {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {X Y : Matrix α β ℝ} (h : IsUnit (Xᵀ * Y)) : IsUnit (Yᵀ * X) := by
  have htr : (Xᵀ * Y)ᵀ = Yᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.isUnit_iff_isUnit_det, ← htr, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

private lemma isUnit_and_l2_opNorm_inv_of_minSingularValue_pos {k : ℕ}
    {X : Matrix (Fin k) (Fin k) ℝ} (hpos : 0 < X.minSingularValue) :
    IsUnit X ∧ ‖X⁻¹‖ = (X.minSingularValue)⁻¹ := by
  obtain ⟨_, hinj_euc⟩ := (Matrix.minSingularValue_pos_iff X).mp hpos
  have hinj_mv : Function.Injective X.mulVec := fun x y hxy ↦
    WithLp.toLp_injective 2 (hinj_euc (WithLp.ofLp_injective 2 hxy))
  have hgram : IsUnit (Xᴴ * X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mpr hinj_mv)
  rw [Matrix.det_mul] at hgram
  have hX : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_of_mul_isUnit_right hgram)
  obtain ⟨hleft, hpinv_norm⟩ := l2_opNorm_pinv_eq_inv_minSingularValue hpos
  have hinv_eq : X⁻¹ = X.pinv := Matrix.inv_eq_left_inv hleft
  exact ⟨hX, hinv_eq ▸ hpinv_norm⟩

private lemma minSingularValue_pos_and_l2_opNorm_inv_of_isUnit {k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin k) (Fin k) ℝ} (hX : IsUnit X) :
    0 < X.minSingularValue ∧ ‖X⁻¹‖ = (X.minSingularValue)⁻¹ := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hinj_mv : Function.Injective X.mulVec := Matrix.mulVec_injective_of_isUnit hX
  have hinj_euc : Function.Injective X.toEuclideanLin := fun u v huv ↦
    WithLp.ofLp_injective 2 (hinj_mv (congrArg WithLp.ofLp huv))
  have hpos : 0 < X.minSingularValue := (Matrix.minSingularValue_pos_iff X).mpr ⟨hne, hinj_euc⟩
  exact ⟨hpos, (isUnit_and_l2_opNorm_inv_of_minSingularValue_pos hpos).2⟩

private lemma ne_zero_and_pos_rows_of_minSingularValue_pos {m k : ℕ} (hk : 1 ≤ k)
    {Vhat : Matrix (Fin m) (Fin k) ℝ} (hpos : 0 < Vhat.minSingularValue) :
    Vhat ≠ 0 ∧ 1 ≤ m := by
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hVe0_pos : 0 < ‖Vhat.toEuclideanLin e0‖ := by
    have hle := Matrix.minSingularValue_mul_norm_le Vhat e0
    rw [he0, mul_one] at hle
    exact lt_of_lt_of_le hpos hle
  refine ⟨fun hV0 ↦ ?_, ?_⟩
  · subst hV0; simp at hVe0_pos
  · by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    rw [Subsingleton.elim (Vhat.toEuclideanLin e0) 0, norm_zero] at hVe0_pos
    exact lt_irrefl 0 hVe0_pos

private lemma l2_opNorm_transpose_selection_le_one {m k : ℕ} {p : Fin k → Fin m}
    (hp : Function.Injective p) : ‖(Matrix.deimSelectionMatrix p)ᵀ‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [dotProduct, Real.norm_eq_abs, pow_two] using
    Matrix.deimSelectionMatrix_dotProduct_le hp x.ofLp

/-- **Finite-precision GEPP DEIM left amplification bound (general backward-error form)**:
if $\widehat{V}_k + \Delta V = \widehat{L} \widehat{T}$ with $|\widehat{L}_{i j}| \le 1$,
unit-lower-triangular $\widehat{P}^{\mathsf{T}} \widehat{L}$,
$\|\Delta V\|_2 \le \gamma_k^D \rho_k \|\widehat{V}_k\|_2$, $k u_D < 1$, and
$(1 + 2^k \sqrt{m k / 3}) \gamma_k^D \rho_k \|\widehat{V}_k\|_2 < \sigma_{\min}(\widehat{V}_k)$,
then $\widehat{P}^{\mathsf{T}} \widehat{V}_k$ is nonsingular and
$\widehat{\eta}_p \le \frac{2^k \sqrt{m k / 3}}{\sigma_{\min}(\widehat{V}_k) -
(1 + 2^k \sqrt{m k / 3}) \gamma_k^D \rho_k \|\widehat{V}_k\|_2}$. -/
theorem leftAmpFactor_fp_gepp_le
    {m k : ℕ} (hk : 1 ≤ k)
    (Vhat Lhat : Matrix (Fin m) (Fin k) ℝ) (That : Matrix (Fin k) (Fin k) ℝ)
    (phat : Fin k → Fin m) (ΔV : Matrix (Fin m) (Fin k) ℝ)
    {u_D : ℝ} (hu : 0 ≤ u_D) (hku : (k : ℝ) * u_D < 1)
    (hfac : Vhat + ΔV = Lhat * That)
    (hL_abs : ∀ i j, |Lhat i j| ≤ 1)
    (hL₁_diag : ∀ i : Fin k, ((Matrix.deimSelectionMatrix phat)ᵀ * Lhat) i i = 1)
    (hL₁_upper : ∀ i j : Fin k, i < j → ((Matrix.deimSelectionMatrix phat)ᵀ * Lhat) i j = 0)
    (hΔV : ‖ΔV‖ ≤ highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖)
    (hassump :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
        highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖ <
        Vhat.minSingularValue) :
    IsUnit ((Matrix.deimSelectionMatrix phat)ᵀ * Vhat) ∧
      leftAmpFactor Vhat phat ≤
        ((2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) /
          (Vhat.minSingularValue -
            (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
              highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖) := by
  let C_k : ℝ := (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)
  let ε_B : ℝ := highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖
  have hε_nn : 0 ≤ ε_B := mul_nonneg
    (mul_nonneg (highamGamma_nonneg k hu hku) (geppGrowthFactor_nonneg Lhat That Vhat))
    (norm_nonneg Vhat)
  have hCk_nn : 0 ≤ C_k := by positivity
  have hassump' : (1 + C_k) * ε_B < Vhat.minSingularValue := by dsimp only [C_k, ε_B]; linarith
  have hσ_pos : 0 < Vhat.minSingularValue :=
    lt_of_le_of_lt (mul_nonneg (by linarith) hε_nn) hassump'
  obtain ⟨_, hm_pos⟩ := ne_zero_and_pos_rows_of_minSingularValue_pos hk hσ_pos
  have hmk_pos : 0 < (m : ℝ) * k := mul_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hk)
  have hCk_pos : 0 < C_k := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  let M : Matrix (Fin m) (Fin k) ℝ := Vhat + ΔV
  have hσ_sub_pos : 0 < Vhat.minSingularValue - ε_B := by nlinarith
  have hM_σ : Vhat.minSingularValue - ε_B ≤ M.minSingularValue := by
    linarith [minSingularValue_sub_l2_opNorm_le_add Vhat ΔV]
  obtain ⟨hM_left, hM_pinv_norm⟩ :=
    l2_opNorm_pinv_eq_inv_minSingularValue (lt_of_lt_of_le hσ_sub_pos hM_σ)
  have hT_left_inv : (M.pinv * Lhat) * That = 1 := by rw [Matrix.mul_assoc, ← hfac]; exact hM_left
  have hT_unit : IsUnit That := by
    have hdet : IsUnit ((M.pinv * Lhat) * That).det := by
      rw [hT_left_inv, Matrix.det_one]; exact isUnit_one
    rw [Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det That).mpr (isUnit_of_mul_isUnit_right hdet)
  have hL_norm : ‖Lhat‖ ≤ Real.sqrt ((m : ℝ) * k) := by
    refine (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul Lhat).1.trans
      (Real.sqrt_le_sqrt ?_)
    calc ∑ i : Fin m, ∑ j : Fin k, ‖Lhat i j‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hL_abs i j) 2
      _ = (m : ℝ) * k := by simp
  have hT_inv_norm : ‖That⁻¹‖ ≤ Real.sqrt ((m : ℝ) * k) / (Vhat.minSingularValue - ε_B) := by
    rw [Matrix.inv_eq_left_inv hT_left_inv]
    calc ‖M.pinv * Lhat‖ ≤ ‖M.pinv‖ * ‖Lhat‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (Vhat.minSingularValue - ε_B)⁻¹ * Real.sqrt ((m : ℝ) * k) := by
          rw [hM_pinv_norm]
          exact mul_le_mul (inv_anti₀ hσ_sub_pos hM_σ) hL_norm (norm_nonneg _)
            (inv_nonneg.mpr hσ_sub_pos.le)
      _ = Real.sqrt ((m : ℝ) * k) / (Vhat.minSingularValue - ε_B) := by
          rw [div_eq_mul_inv, mul_comm]
  let Phat := Matrix.deimSelectionMatrix phat
  let Lhat₁ : Matrix (Fin k) (Fin k) ℝ := Phatᵀ * Lhat
  have hL₁_bound : ∀ i j : Fin k, |Lhat₁ i j| ≤ 1 := fun i j ↦ by
    change |(Phatᵀ * Lhat) i j| ≤ 1
    rw [Matrix.transpose_deimSelectionMatrix_mul]; exact hL_abs (phat i) j
  obtain ⟨hL₁_unit, hL₁_inv_le⟩ :=
    l2_opNorm_inv_unitLowerTriangular_le hk Lhat₁ hL₁_diag hL₁_upper hL₁_bound
  let B : Matrix (Fin k) (Fin k) ℝ := Lhat₁ * That
  have hB_inv_le : ‖B⁻¹‖ ≤ C_k / (Vhat.minSingularValue - ε_B) := by
    rw [Matrix.mul_inv_rev Lhat₁ That]
    calc ‖That⁻¹ * Lhat₁⁻¹‖ ≤ ‖That⁻¹‖ * ‖Lhat₁⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (Real.sqrt ((m : ℝ) * k) / (Vhat.minSingularValue - ε_B)) *
            ((2 : ℝ) ^ k / Real.sqrt 3) :=
          mul_le_mul hT_inv_norm hL₁_inv_le (norm_nonneg _) (by positivity)
      _ = C_k / (Vhat.minSingularValue - ε_B) := by
          dsimp only [C_k]; rw [Real.sqrt_div hmk_pos.le 3]; field_simp [hσ_sub_pos.ne']
  obtain ⟨hB_pos, hB_inv_eq_σ⟩ :=
    minSingularValue_pos_and_l2_opNorm_inv_of_isUnit hk (hL₁_unit.mul hT_unit)
  have hB_σ_ge : (Vhat.minSingularValue - ε_B) / C_k ≤ B.minSingularValue := by
    rw [hB_inv_eq_σ] at hB_inv_le
    have h1 := inv_anti₀ (inv_pos.mpr hB_pos) hB_inv_le
    rwa [inv_inv, inv_div] at h1
  have hphat_inj : Function.Injective phat :=
    injective_of_isUnit_transpose_deimSelectionMatrix_mul hL₁_unit
  have hΔV₁_le : ‖Phatᵀ * ΔV‖ ≤ ε_B :=
    (Matrix.l2_opNorm_mul Phatᵀ ΔV).trans
      ((mul_le_of_le_one_left (norm_nonneg ΔV)
        (l2_opNorm_transpose_selection_le_one hphat_inj)).trans hΔV)
  have hPV_eq : Phatᵀ * Vhat = B - Phatᵀ * ΔV := by
    have hmul : Phatᵀ * (Vhat + ΔV) = B := by rw [hfac, ← Matrix.mul_assoc]
    rw [Matrix.mul_add] at hmul; exact eq_sub_of_add_eq hmul
  have hPV_σ_ge :
      (Vhat.minSingularValue - (1 + C_k) * ε_B) / C_k ≤ (Phatᵀ * Vhat).minSingularValue := by
    have hweyl := minSingularValue_sub_l2_opNorm_le_sub B (Phatᵀ * ΔV)
    rw [← hPV_eq] at hweyl
    have halg : (Vhat.minSingularValue - ε_B) / C_k - ε_B =
        (Vhat.minSingularValue - (1 + C_k) * ε_B) / C_k := by field_simp [hCk_pos.ne']; ring
    linarith
  have hnum_pos : 0 < Vhat.minSingularValue - (1 + C_k) * ε_B := sub_pos.mpr hassump'
  have hPV_pos : 0 < (Phatᵀ * Vhat).minSingularValue :=
    lt_of_lt_of_le (div_pos hnum_pos hCk_pos) hPV_σ_ge
  obtain ⟨hPV_unit, hPV_inv_norm⟩ := isUnit_and_l2_opNorm_inv_of_minSingularValue_pos hPV_pos
  refine ⟨hPV_unit, ?_⟩
  rw [leftAmpFactor_def, hPV_inv_norm]
  have hinv_le := inv_anti₀ (div_pos hnum_pos hCk_pos) hPV_σ_ge
  rw [inv_div] at hinv_le
  simpa only [C_k, ε_B, mul_assoc] using hinv_le

/-- **Finite-precision GEPP DEIM right amplification bound (general backward-error form)**:
analogous nonsingularity of $\widehat{W}_k^{\mathsf{T}} \widehat{Q}$ and spectral bound on
$\widehat{\eta}_q = \|(\widehat{W}_k^{\mathsf{T}} \widehat{Q})^{-1}\|_2$ for
$\widehat{W}_k \in \mathbb{R}^{n \times k}$. -/
theorem rightAmpFactor_fp_gepp_le
    {n k : ℕ} (hk : 1 ≤ k)
    (What Lhat : Matrix (Fin n) (Fin k) ℝ) (That : Matrix (Fin k) (Fin k) ℝ)
    (qhat : Fin k → Fin n) (ΔW : Matrix (Fin n) (Fin k) ℝ)
    {u_D : ℝ} (hu : 0 ≤ u_D) (hku : (k : ℝ) * u_D < 1)
    (hfac : What + ΔW = Lhat * That)
    (hL_abs : ∀ i j, |Lhat i j| ≤ 1)
    (hL₁_diag : ∀ i : Fin k, ((Matrix.deimSelectionMatrix qhat)ᵀ * Lhat) i i = 1)
    (hL₁_upper : ∀ i j : Fin k, i < j → ((Matrix.deimSelectionMatrix qhat)ᵀ * Lhat) i j = 0)
    (hΔW : ‖ΔW‖ ≤ highamGamma k u_D * geppGrowthFactor Lhat That What * ‖What‖)
    (hassump :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
        highamGamma k u_D * geppGrowthFactor Lhat That What * ‖What‖ <
        What.minSingularValue) :
    IsUnit (Whatᵀ * Matrix.deimSelectionMatrix qhat) ∧
      rightAmpFactor What qhat ≤
        ((2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) /
          (What.minSingularValue -
            (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
              highamGamma k u_D * geppGrowthFactor Lhat That What * ‖What‖) := by
  obtain ⟨hQW_unit, hleft_bd⟩ := leftAmpFactor_fp_gepp_le hk What Lhat That qhat ΔW hu hku hfac
    hL_abs hL₁_diag hL₁_upper hΔW hassump
  exact ⟨isUnit_transpose_mul_comm_local hQW_unit,
    rightAmpFactor_eq_leftAmpFactor What qhat ▸ hleft_bd⟩

/-- **Constructive finite-precision GEPP DEIM left amplification theorem**: for
$\widehat{V}_k \in \mathbb{R}^{m \times k}$ ($1 \le k \le m$) with DEIM index vector
`flGeppDeimIndices fl hkm Vhat` computed by GEPP in floating-point arithmetic `fl` satisfying
`IsIEEEFloatRound u_D fl`, if $k u_D < 1$ and
$(1 + 2^k \sqrt{m k / 3}) \gamma_k^D \rho_k \|\widehat{V}_k\|_2 < \sigma_{\min}(\widehat{V}_k)$
with $\rho_k = \mathrm{geppGrowthFactor}(\widehat{L}, \widehat{T}, \widehat{V}_k)$, then
$\widehat{P}^{\mathsf{T}} \widehat{V}_k$ is nonsingular and
$\widehat{\eta}_p \le \frac{2^k \sqrt{m k / 3}}{\sigma_{\min}(\widehat{V}_k) -
(1 + 2^k \sqrt{m k / 3}) \gamma_k^D \rho_k \|\widehat{V}_k\|_2}$. -/
theorem leftAmpFactor_flGeppDeimIndices_le
    {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hku : (k : ℝ) * u_D < 1)
    (Vhat : Matrix (Fin m) (Fin k) ℝ)
    (hassump :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
        highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ <
        Vhat.minSingularValue) :
    IsUnit ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ * Vhat) ∧
      leftAmpFactor Vhat (flGeppDeimIndices fl hkm Vhat) ≤
        ((2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) /
          (Vhat.minSingularValue -
            (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
              highamGamma k u_D *
                geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖) := by
  have hlhs_nn : 0 ≤ (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
      highamGamma k u_D *
        geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (highamGamma_nonneg k hfl.nonneg hku))
      (geppGrowthFactor_nonneg _ _ _)) (norm_nonneg Vhat)
  have hV_ne : Vhat ≠ 0 :=
    (ne_zero_and_pos_rows_of_minSingularValue_pos hk (lt_of_le_of_lt hlhs_nn hassump)).1
  exact leftAmpFactor_fp_gepp_le hk Vhat (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat)
    (flGeppDeimIndices fl hkm Vhat) (flGeppBackwardError fl hkm Vhat) hfl.nonneg hku
    (add_flGeppBackwardError fl hkm Vhat) (abs_flGeppL_apply_le_one hfl hkm Vhat)
    (transpose_deimSelectionMatrix_flGeppL_diag fl hkm Vhat)
    (fun i j hij ↦ transpose_deimSelectionMatrix_flGeppL_upper fl hkm Vhat hij)
    (l2_opNorm_flGeppBackwardError_le hfl hkm hku hV_ne) hassump

/-- **Constructive finite-precision GEPP DEIM right amplification theorem**: analogous
nonsingularity of $\widehat{W}_k^{\mathsf{T}} \widehat{Q}$ and spectral bound on
$\widehat{\eta}_q$ for `flGeppDeimIndices fl hkn What` ($1 \le k \le n$). -/
theorem rightAmpFactor_flGeppDeimIndices_le
    {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hku : (k : ℝ) * u_D < 1)
    (What : Matrix (Fin n) (Fin k) ℝ)
    (hassump :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
        highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkn What) (flGeppT fl hkn What) What * ‖What‖ <
        What.minSingularValue) :
    IsUnit (Whatᵀ * Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkn What)) ∧
      rightAmpFactor What (flGeppDeimIndices fl hkn What) ≤
        ((2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) /
          (What.minSingularValue -
            (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
              highamGamma k u_D *
                geppGrowthFactor (flGeppL fl hkn What) (flGeppT fl hkn What) What * ‖What‖) := by
  obtain ⟨hQW_unit, hleft_bd⟩ := leftAmpFactor_flGeppDeimIndices_le hfl hk hkn hku What hassump
  exact ⟨isUnit_transpose_mul_comm_local hQW_unit,
    rightAmpFactor_eq_leftAmpFactor What _ ▸ hleft_bd⟩

/-- Combined constructive finite-precision GEPP DEIM nonsingularity and amplification bounds for
both $\widehat{V}_k \in \mathbb{R}^{m \times k}$ and $\widehat{W}_k \in \mathbb{R}^{n \times k}$. -/
theorem ampFactors_flGeppDeimIndices_le
    {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (hku : (k : ℝ) * u_D < 1)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (What : Matrix (Fin n) (Fin k) ℝ)
    (hV :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
        highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ <
        Vhat.minSingularValue)
    (hW :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
        highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkn What) (flGeppT fl hkn What) What * ‖What‖ <
        What.minSingularValue) :
    (IsUnit ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ * Vhat) ∧
      leftAmpFactor Vhat (flGeppDeimIndices fl hkm Vhat) ≤
        ((2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) /
          (Vhat.minSingularValue -
            (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
              highamGamma k u_D *
                geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖)) ∧
    (IsUnit (Whatᵀ * Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkn What)) ∧
      rightAmpFactor What (flGeppDeimIndices fl hkn What) ≤
        ((2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) /
          (What.minSingularValue -
            (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
              highamGamma k u_D *
                geppGrowthFactor (flGeppL fl hkn What) (flGeppT fl hkn What) What * ‖What‖)) :=
  ⟨leftAmpFactor_flGeppDeimIndices_le hfl hk hkm hku Vhat hV,
    rightAmpFactor_flGeppDeimIndices_le hfl hk hkn hku What hW⟩

end FinitePrecisionAmplification

/-! ### 4. Precision-Selection Guidance and End-to-End Mixed-Precision DEIM-CUR Bound -/

section PrecisionSelectionAndEndToEnd

/-- Exact quadratic remainder identity relating $\gamma_k(u_D)$ to $k u_D$:
$\gamma_k(u_D) - k u_D = \frac{(k u_D)^2}{1 - k u_D}$ whenever $k u_D \ne 1$. -/
theorem highamGamma_sub_mul_eq (k : ℕ) {u_D : ℝ} (hku : (k : ℝ) * u_D ≠ 1) :
    highamGamma k u_D - (k : ℝ) * u_D = ((k : ℝ) * u_D) ^ 2 / (1 - (k : ℝ) * u_D) := by
  have h1 : 1 - (k : ℝ) * u_D ≠ 0 := sub_ne_zero.mpr hku.symm
  rw [highamGamma_def]; field_simp [h1]; ring

/-- Asymptotic $O(u_D^2)$ closeness $\gamma_k(u_D) - k u_D = O(u_D^2)$ as $u_D \to 0$. -/
theorem isBigO_highamGamma_sub_mul (k : ℕ) :
    (fun u_D : ℝ ↦ highamGamma k u_D - (k : ℝ) * u_D) =O[𝓝 (0 : ℝ)] fun u_D : ℝ ↦ u_D ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (k : ℝ) ^ 2, ?_⟩
  let δ₀ : ℝ := (2 * ((k : ℝ) + 1))⁻¹
  have hδ₀_pos : 0 < δ₀ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with u_D hu_ball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu_ball
  have hku_abs : (k : ℝ) * |u_D| ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hu_ball.le (Nat.cast_nonneg k)).trans ?_
    dsimp only [δ₀]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hku_le : (k : ℝ) * u_D ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self u_D) (Nat.cast_nonneg k)).trans hku_abs
  have hden_pos : 0 < 1 - (k : ℝ) * u_D := by linarith
  rw [highamGamma_sub_mul_eq k (by linarith), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg u_D), abs_div, abs_of_nonneg (sq_nonneg _),
    abs_of_pos hden_pos, div_le_iff₀ hden_pos, show ((k : ℝ) * u_D) ^ 2 = (k : ℝ) ^ 2 * u_D ^ 2
      by ring]
  have hprod_nn : 0 ≤ (k : ℝ) ^ 2 * u_D ^ 2 := by positivity
  nlinarith

/-- **Relative closeness of finite-precision and exact-DEIM worst-case bounds**: if
$(1 + 2^k \sqrt{m k / 3}) \frac{\gamma_k^D \rho_k \|\widehat{V}_k\|_2}{\sigma_{\min}(\widehat{V}_k)}
\le \varepsilon$ with $\varepsilon < 1$ and $\sigma_{\min}(\widehat{V}_k) > 0$, then
$\widehat{P}^{\mathsf{T}} \widehat{V}_k$ is nonsingular and
$\widehat{\eta}_p \le (1 - \varepsilon)^{-1}
\frac{2^k \sqrt{m k / 3}}{\sigma_{\min}(\widehat{V}_k)}$. -/
theorem leftAmpFactor_flGeppDeimIndices_le_inv_one_sub_mul_exact
    {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hku : (k : ℝ) * u_D < 1)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (hσ : 0 < Vhat.minSingularValue)
    {ε : ℝ} (hε1 : ε < 1)
    (hrel :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
        ((highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖) /
            Vhat.minSingularValue) ≤ ε) :
    IsUnit ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ * Vhat) ∧
      leftAmpFactor Vhat (flGeppDeimIndices fl hkm Vhat) ≤
        (1 - ε)⁻¹ * (((2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) / Vhat.minSingularValue) := by
  let C_k : ℝ := (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)
  let ε_B : ℝ :=
    highamGamma k u_D * geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖
  have hmul_le : (1 + C_k) * ε_B ≤ ε * Vhat.minSingularValue := by
    have h1 : (1 + C_k) * (ε_B / Vhat.minSingularValue) ≤ ε := hrel
    rw [← mul_div_assoc, div_le_iff₀ hσ] at h1; exact h1
  have hassump : (1 + C_k) * ε_B < Vhat.minSingularValue := lt_of_le_of_lt hmul_le (by nlinarith)
  obtain ⟨hunit, hbd⟩ := leftAmpFactor_flGeppDeimIndices_le hfl hk hkm hku Vhat
    (by simpa only [C_k, ε_B, mul_assoc] using hassump)
  refine ⟨hunit, hbd.trans ?_⟩
  have hdiv_le : C_k / (Vhat.minSingularValue - (1 + C_k) * ε_B) ≤
      C_k / ((1 - ε) * Vhat.minSingularValue) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hε1) hσ) (by linarith)
  have heq : C_k / ((1 - ε) * Vhat.minSingularValue) =
      (1 - ε)⁻¹ * (C_k / Vhat.minSingularValue) := by
    field_simp [(sub_pos.mpr hε1).ne', hσ.ne']
  change C_k / _ ≤ (1 - ε)⁻¹ * (C_k / Vhat.minSingularValue)
  simpa only [C_k, ε_B, mul_assoc] using hdiv_le.trans heq.le

/-- **Exact equivalence of the precision-selection growth ratio**: when
$\gamma_k^D \rho_k \|\widehat{V}_k\|_2 < \sigma_{\min}(\widehat{V}_k)$, the strict ratio bound
$\frac{\gamma_k^D \rho_k \|\widehat{V}_k\|_2 \sqrt{m k / 3} \, 2^k}{\sigma_{\min}(\widehat{V}_k) -
\gamma_k^D \rho_k \|\widehat{V}_k\|_2} < 1$ holds if and only if
$(1 + 2^k \sqrt{m k / 3}) \gamma_k^D \rho_k \|\widehat{V}_k\|_2 < \sigma_{\min}(\widehat{V}_k)$. -/
theorem fp_gepp_growth_ratio_lt_one_iff {m k : ℕ} {u_D : ℝ}
    (Vhat Lhat : Matrix (Fin m) (Fin k) ℝ) (That : Matrix (Fin k) (Fin k) ℝ)
    (hsub : highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖ <
      Vhat.minSingularValue) :
    (highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖ *
        Real.sqrt ((m : ℝ) * k / 3) * (2 : ℝ) ^ k) /
        (Vhat.minSingularValue -
          highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖) < 1 ↔
      (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
        highamGamma k u_D * geppGrowthFactor Lhat That Vhat * ‖Vhat‖ <
        Vhat.minSingularValue := by
  rw [div_lt_one (sub_pos.mpr hsub)]; constructor <;> intro h <;> linarith

/-- **Quantitative amplification-growth control under the precision-selection ratio**: if
$\gamma_k^D \rho_k \|\widehat{V}_k\|_2 < \sigma_{\min}(\widehat{V}_k)$ and
$\frac{\gamma_k^D \rho_k \|\widehat{V}_k\|_2 \sqrt{m k / 3} \, 2^k}{\sigma_{\min}(\widehat{V}_k) -
\gamma_k^D \rho_k \|\widehat{V}_k\|_2} \le c$ with $c < 1$, then
$\widehat{P}^{\mathsf{T}} \widehat{V}_k$ is nonsingular and
$\widehat{\eta}_p \le (1 - c)^{-1} \frac{2^k \sqrt{m k / 3}}{\sigma_{\min}(\widehat{V}_k) -
\gamma_k^D \rho_k \|\widehat{V}_k\|_2}$. -/
theorem leftAmpFactor_flGeppDeimIndices_of_growth_ratio_le
    {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hku : (k : ℝ) * u_D < 1)
    (Vhat : Matrix (Fin m) (Fin k) ℝ)
    (hsub : highamGamma k u_D *
      geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ <
        Vhat.minSingularValue)
    {c : ℝ} (hc1 : c < 1)
    (hratio :
      (highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ *
            Real.sqrt ((m : ℝ) * k / 3) * (2 : ℝ) ^ k) /
        (Vhat.minSingularValue -
          highamGamma k u_D *
            geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖) ≤ c) :
    IsUnit ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ * Vhat) ∧
      leftAmpFactor Vhat (flGeppDeimIndices fl hkm Vhat) ≤
        (1 - c)⁻¹ *
          (((2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) /
            (Vhat.minSingularValue -
              highamGamma k u_D *
                geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖)) := by
  let C_k : ℝ := (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)
  let ε_B : ℝ :=
    highamGamma k u_D * geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖
  have hsub_pos : 0 < Vhat.minSingularValue - ε_B := sub_pos.mpr hsub
  have hmul_c : ε_B * C_k ≤ c * (Vhat.minSingularValue - ε_B) := by
    have hr' : (ε_B * C_k) / (Vhat.minSingularValue - ε_B) ≤ c := by
      convert hratio using 2; dsimp only [C_k, ε_B]; ring
    exact (div_le_iff₀ hsub_pos).mp hr'
  have hassump := (fp_gepp_growth_ratio_lt_one_iff Vhat _ _ hsub).mp (lt_of_le_of_lt hratio hc1)
  obtain ⟨hunit, hbd⟩ := leftAmpFactor_flGeppDeimIndices_le hfl hk hkm hku Vhat hassump
  refine ⟨hunit, hbd.trans ?_⟩
  have hdiv_le : C_k / (Vhat.minSingularValue - (1 + C_k) * ε_B) ≤
      C_k / ((1 - c) * (Vhat.minSingularValue - ε_B)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hc1) hsub_pos) (by linarith)
  have heq : C_k / ((1 - c) * (Vhat.minSingularValue - ε_B)) =
      (1 - c)⁻¹ * (C_k / (Vhat.minSingularValue - ε_B)) := by
    field_simp [(sub_pos.mpr hc1).ne', hsub_pos.ne']
  change C_k / _ ≤ (1 - c)⁻¹ * (C_k / (Vhat.minSingularValue - ε_B))
  simpa only [C_k, ε_B, mul_assoc] using hdiv_le.trans heq.le

/-- **End-to-end mixed-precision DEIM-CUR spectral approximation bound**: for
$A \in \mathbb{R}^{m \times n}$ ($1 \le k \le \min(m, n)$), inexact SVD factors
$\widehat{V}_k, \widehat{S}_k, \widehat{W}_k$ satisfying
$\|A - \widehat{V}_k \widehat{S}_k \widehat{W}_k^{\mathsf{T}}\|_2 \le \theta \sigma_{k+1}(A) +
\varphi$, and finite-precision GEPP DEIM indices
$\hat{p} = \mathrm{flGeppDeimIndices}(\widehat{V}_k)$ and
$\hat{q} = \mathrm{flGeppDeimIndices}(\widehat{W}_k)$ executed with rounding `fl`
(`IsIEEEFloatRound u_D fl`), both $\widehat{P}^{\mathsf{T}} \widehat{V}_k$ and
$\widehat{W}_k^{\mathsf{T}} \widehat{Q}$ are nonsingular and `curApprox A phat qhat` satisfies the
explicit mixed-precision error bound. -/
theorem l2_opNorm_sub_curApprox_flGeppDeim_le
    {u_D : ℝ} {fl : ℝ → ℝ} (hfl : IsIEEEFloatRound u_D fl)
    {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (hku : (k : ℝ) * u_D < 1)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ)
    (What : Matrix (Fin n) (Fin k) ℝ) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hV :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
        highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ <
        Vhat.minSingularValue)
    (hW :
      (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
        highamGamma k u_D *
          geppGrowthFactor (flGeppL fl hkn What) (flGeppT fl hkn What) What * ‖What‖ <
        What.minSingularValue) :
    let phat := flGeppDeimIndices fl hkm Vhat
    let qhat := flGeppDeimIndices fl hkn What
    let ρ_V := geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat
    let ρ_W := geppGrowthFactor (flGeppL fl hkn What) (flGeppT fl hkn What) What
    IsUnit ((Matrix.deimSelectionMatrix phat)ᵀ * Vhat) ∧
      IsUnit (Whatᵀ * Matrix.deimSelectionMatrix qhat) ∧
      ‖A - curApprox A phat qhat‖ ≤
        (‖What‖ *
            (((2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) /
              (What.minSingularValue -
                (1 + (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) * k / 3)) *
                  highamGamma k u_D * ρ_W * ‖What‖)) +
          ‖Vhat‖ *
            (((2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) /
              (Vhat.minSingularValue -
                (1 + (2 : ℝ) ^ k * Real.sqrt ((m : ℝ) * k / 3)) *
                  highamGamma k u_D * ρ_V * ‖Vhat‖))) *
          (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  obtain ⟨hInvP, hAmpP⟩ := leftAmpFactor_flGeppDeimIndices_le hfl hk hkm hku Vhat hV
  obtain ⟨hInvQ, hAmpQ⟩ := rightAmpFactor_flGeppDeimIndices_le hfl hk hkn hku What hW
  have hcur := l2_opNorm_sub_curApprox_le hk A Vhat Shat What
    (flGeppDeimIndices fl hkm Vhat) (flGeppDeimIndices fl hkn What) hSVD hInvP hInvQ
  refine ⟨hInvP, hInvQ, hcur.trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hSVD))⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hAmpQ (norm_nonneg What))
    (mul_le_mul_of_nonneg_left hAmpP (norm_nonneg Vhat))

end PrecisionSelectionAndEndToEnd

/-! ### 5. Non-Degenerate Intended-Domain Witness (`3 × 3`, `k = 1`, IEEE-754 `fp16`) -/

section NonVacuityWitness

private lemma rank_one_entryAbs_mul_opNorm_le {u_D : ℝ} {fl : ℝ → ℝ}
    (hfl : IsIEEEFloatRound u_D fl) {m : ℕ} (hm : 1 ≤ m) (M : Matrix (Fin m) (Fin 1) ℝ) :
    ‖(flGeppL fl hm M).entryAbs * (flGeppT fl hm M).entryAbs‖ ≤ Real.sqrt (m : ℝ) * ‖M‖ := by
  have hentry : ∀ r : Fin m, |M r 0| ≤ ‖M‖ := fun r ↦ by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have h1 := PiLp.norm_apply_le (M.toEuclideanLin e0) r
    rw [show (M.toEuclideanLin e0).ofLp r = M r 0 by simp [e0, Matrix.toLpLin_apply],
      Real.norm_eq_abs] at h1
    exact h1.trans ((Matrix.norm_toEuclideanLin_le M e0).trans
      (by simp [e0, PiLp.norm_single]))
  have hT00 : |(flGeppT fl hm M) 0 0| ≤ ‖M‖ := by
    change |geppRowT _ _ 0 (Nat.zero_lt_one) hm 0| ≤ ‖M‖
    simpa [geppRowT, flGeppState] using hentry _
  have hprod_le : ∀ i : Fin m, ∀ j : Fin 1,
      ‖((flGeppL fl hm M).entryAbs * (flGeppT fl hm M).entryAbs) i j‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    fun i j ↦ by
      fin_cases j
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.entryAbs_apply, Matrix.entryAbs_apply,
        Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_of_le_one_left (abs_nonneg _)
          (abs_flGeppL_apply_le_one hfl hm M i 0)).trans hT00) 2
  refine (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul _).1.trans ?_
  have hsum : (∑ i : Fin m, ∑ j : Fin 1,
      ‖((flGeppL fl hm M).entryAbs * (flGeppT fl hm M).entryAbs) i j‖ ^ 2) ≤
      (m : ℝ) * ‖M‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hprod_le i j).trans
      (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans
    (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg M)])

private lemma fin_three_col_bounds {M : Matrix (Fin 3) (Fin 1) ℝ} {lb B : ℝ}
    (h0 : lb ≤ M 0 0) (hlb : 0 < lb) (hB : 0 ≤ B)
    (hsq : (M 0 0) ^ 2 + (M 1 0) ^ 2 + (M 2 0) ^ 2 ≤ B ^ 2) :
    lb ≤ M.minSingularValue ∧ ‖M‖ ≤ B := by
  have hmin : lb ≤ M.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    change lb ≤ (Matrix.toEuclideanLin M).singularValues 0
    rw [← Matrix.l2_opNorm_eq_singularValues_zero]
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have h := PiLp.norm_apply_le (M.toEuclideanLin e0) 0
    rw [show (M.toEuclideanLin e0).ofLp 0 = M 0 0 by simp [e0, Matrix.toLpLin_apply],
      Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
    exact h0.trans (h.trans ((Matrix.norm_toEuclideanLin_le M e0).trans
      (by simp [e0, PiLp.norm_single])))
  have hnorm : ‖M‖ ≤ B := by
    refine (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M).1.trans ?_
    have hsum : (∑ i : Fin 3, ∑ j : Fin 1, ‖M i j‖ ^ 2) ≤ B ^ 2 := by
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
    exact (Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_sq hB])
  exact ⟨hmin, hnorm⟩

/-- **Joint intended-domain non-vacuity witness on `Matrix (Fin 3) (Fin 3) ℝ` (`k = 1`,
IEEE-754 `fp16`)**: there exist a nonsingular $3 \times 3$ matrix $A$ with $\sigma_2(A) = 2 > 0$,
genuinely non-orthonormal inexact rank-$1$ factors $\widehat{V}_1, \widehat{S}_1, \widehat{W}_1$,
and genuine IEEE-754 half-precision rounding `fl = FloatingPoint.rnBinade 11`
(`u_D = fp16UnitRoundoff`) jointly satisfying `IsIEEEFloatRound u_D fl`, all hypotheses of the
finite-precision GEPP DEIM amplification theorems, nonsingularity of $\widehat{P}^{\mathsf{T}}
\widehat{V}_1$ and $\widehat{W}_1^{\mathsf{T}} \widehat{Q}$, and the end-to-end mixed-precision
CUR approximation bound. -/
theorem fp_deim_cur_witness_fin_three :
    let fl := FloatingPoint.rnBinade 11
    let u_D := fp16UnitRoundoff
    let hkm : 1 ≤ 3 := by decide
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Vhat : Matrix (Fin 3) (Fin 1) ℝ)
      (Shat : Matrix (Fin 1) (Fin 1) ℝ) (What : Matrix (Fin 3) (Fin 1) ℝ),
      1 < min 3 3 ∧ IsIEEEFloatRound u_D fl ∧ ((1 : ℕ) : ℝ) * u_D < 1 ∧
      IsUnit A ∧ (Matrix.toEuclideanLin A).singularValues 1 = 2 ∧
      ¬ Vhat.IsUnitaryCols ∧ ¬ What.IsUnitaryCols ∧
      ‖A - Vhat * Shat * Whatᵀ‖ ≤ 1 * (Matrix.toEuclideanLin A).singularValues 1 + 2 ∧
      (1 + (2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) *
        highamGamma 1 u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ <
        Vhat.minSingularValue ∧
      (1 + (2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) *
        highamGamma 1 u_D *
          geppGrowthFactor (flGeppL fl hkm What) (flGeppT fl hkm What) What * ‖What‖ <
        What.minSingularValue ∧
      IsUnit ((Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm Vhat))ᵀ * Vhat) ∧
      IsUnit (Whatᵀ * Matrix.deimSelectionMatrix (flGeppDeimIndices fl hkm What)) ∧
      ‖A - curApprox A (flGeppDeimIndices fl hkm Vhat) (flGeppDeimIndices fl hkm What)‖ ≤
        (‖What‖ *
            (((2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) /
              (What.minSingularValue -
                (1 + (2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) *
                  highamGamma 1 u_D *
                    geppGrowthFactor (flGeppL fl hkm What) (flGeppT fl hkm What) What * ‖What‖)) +
          ‖Vhat‖ *
            (((2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) /
              (Vhat.minSingularValue -
                (1 + (2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) *
                  highamGamma 1 u_D *
                    geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖))) *
          (1 * (Matrix.toEuclideanLin A).singularValues 1 + 2) := by
  let fl := FloatingPoint.rnBinade 11
  let u_D := fp16UnitRoundoff
  have hkm : 1 ≤ 3 := by decide
  have hfl : IsIEEEFloatRound u_D fl := isIEEEFloatRound_fp16
  have hku : ((1 : ℕ) : ℝ) * u_D < 1 := by dsimp only [u_D]; rw [fp16UnitRoundoff_def]; norm_num
  have hγ : highamGamma 1 u_D = 1 / 2047 := by
    dsimp only [u_D]; rw [highamGamma_def, fp16UnitRoundoff_def]; norm_num
  have hsqrt1 : Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3) = 1 := by norm_num
  have hsqrt3_le : Real.sqrt (3 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  let d : Fin 3 → ℝ := ![4, 2, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let Vhat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![2], ![1], ![0]]
  let Shat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ) / 2]]
  let What : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3], ![0], ![1]]
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 8 := by simp [A, d, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
    exact hdet ▸ isUnit_iff_ne_zero.mpr (by norm_num)
  have hσ1 : (Matrix.toEuclideanLin A).singularValues 1 = 2 := by
    have hd_nonneg : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ by fin_cases i <;> norm_num [d]
    have hd_anti : Antitone d := fun i j hij ↦ by
      revert hij; fin_cases i <;> fin_cases j <;> norm_num [d]
    have hA_fac : A = ((1 : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        Matrix.diagonal (fun i : Fin 3 ↦ (d i : ℝ)) *
        ((1 : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by simp; rfl
    simpa [d] using Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      A d hd_nonneg hd_anti 1 1 hA_fac (1 : Fin 3)
  have hV_not_unitary : ¬ Vhat.IsUnitaryCols := fun h ↦ by
    have h00 := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp h) 0) 0
    simp [Vhat, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hW_not_unitary : ¬ What.IsUnitaryCols := fun h ↦ by
    have h00 := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp h) 0) 0
    simp [What, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ 1 * (Matrix.toEuclideanLin A).singularValues 1 + 2 := by
    rw [hσ1]
    have hfrob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
      (A - Vhat * Shat * Whatᵀ)).1
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖(A - Vhat * Shat * Whatᵀ) i j‖ ^ 2) ≤ 4 ^ 2 := by
      simp only [Fin.sum_univ_three]
      simp [A, d, Vhat, Shat, What, Matrix.vecHead, Function.swap, Real.norm_eq_abs]; norm_num
    linarith [hfrob.trans ((Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_sq (by norm_num)]))]
  obtain ⟨hV_min, hV_norm⟩ := fin_three_col_bounds (M := Vhat) (lb := 2) (B := 3)
    (by norm_num [Vhat]) (by norm_num) (by norm_num) (by norm_num [Vhat])
  obtain ⟨hW_min, hW_norm⟩ := fin_three_col_bounds (M := What) (lb := 3) (B := 4)
    (by norm_num [What]) (by norm_num) (by norm_num) (by norm_num [What])
  have hV_ne : Vhat ≠ 0 := (ne_zero_and_pos_rows_of_minSingularValue_pos le_rfl
    (lt_of_lt_of_le (by norm_num) hV_min)).1
  have hW_ne : What ≠ 0 := (ne_zero_and_pos_rows_of_minSingularValue_pos le_rfl
    (lt_of_lt_of_le (by norm_num) hW_min)).1
  have hV_assump :
      (1 + (2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) *
        highamGamma 1 u_D *
          geppGrowthFactor (flGeppL fl hkm Vhat) (flGeppT fl hkm Vhat) Vhat * ‖Vhat‖ <
        Vhat.minSingularValue := by
    rw [mul_assoc (_ * _), geppGrowthFactor_mul_norm_eq _ _ hV_ne, hsqrt1, hγ]
    have h1 := rank_one_entryAbs_mul_opNorm_le hfl hkm Vhat
    rw [Nat.cast_ofNat] at h1
    have h2 : Real.sqrt 3 * ‖Vhat‖ ≤ 2 * 3 :=
      mul_le_mul hsqrt3_le hV_norm (norm_nonneg _) (by norm_num)
    linarith
  have hW_assump :
      (1 + (2 : ℝ) ^ (1 : ℕ) * Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3)) *
        highamGamma 1 u_D *
          geppGrowthFactor (flGeppL fl hkm What) (flGeppT fl hkm What) What * ‖What‖ <
        What.minSingularValue := by
    rw [mul_assoc (_ * _), geppGrowthFactor_mul_norm_eq _ _ hW_ne, hsqrt1, hγ]
    have h1 := rank_one_entryAbs_mul_opNorm_le hfl hkm What
    rw [Nat.cast_ofNat] at h1
    have h2 : Real.sqrt 3 * ‖What‖ ≤ 2 * 4 :=
      mul_le_mul hsqrt3_le hW_norm (norm_nonneg _) (by norm_num)
    linarith
  obtain ⟨hInvP, hInvQ, hCUR⟩ := l2_opNorm_sub_curApprox_flGeppDeim_le hfl le_rfl hkm hkm hku
    A Vhat Shat What hSVD hV_assump hW_assump
  exact ⟨A, Vhat, Shat, What, by decide, hfl, hku, hA_unit, hσ1, hV_not_unitary, hW_not_unitary,
    hSVD, hV_assump, hW_assump, hInvP, hInvQ, hCUR⟩

end NonVacuityWitness

end Papers.arxiv_2609_24509
