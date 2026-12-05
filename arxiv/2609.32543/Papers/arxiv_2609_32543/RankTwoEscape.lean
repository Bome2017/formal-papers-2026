module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Massey, "Near-cancellation of
   enstrophy and strain requires shear or a balanced vortex", arXiv:2609.32543 (v1),
   https://arxiv.org/abs/2609.32543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_32543.InvariantFramework
public import Papers.arxiv_2609_32543.ShearAndBalancedVortex
public import Papers.arxiv_2609_32543.WallAndSheetEscape

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rank-Two Nilpotent Escape, Cube-Root Balanced Spectrum, and Invariant-Plane Dichotomy

This module formalizes under standard Lean axioms the rank-two nilpotent perturbation analysis,
cube-root equilateral eigenvalue splitting, normalised invariant-plane trajectory asymptotics, and
active-branch dichotomy of the invariant metric `m` from `arXiv:2609.32543v1`.

For any `3 × 3` real pure-shear (nilpotent) tensor `P`, we prove the Cayley–Hamilton cofactor
identity `P.adjugate = P ^ 2` and characterize `P.adjugate ≠ 0` by `P.rank = 2`. Dressing `P` with
a trace-free residual `b` as `dressedRankTwo g P ε b = g • P + ε • b`, we show that its pressure
Poisson source `-\mathrm{tr}(a^2) = -2 g \varepsilon \mathrm{tr}(P b) + O(\varepsilon^2)` has the
same order, linearity in `g`, sign rule, and per-layer `sheetGate` decomposition as a dressed
rank-one sheet, whereas its third invariant carries a non-vanishing `O(g^2 \varepsilon)` term
`-g^2 \varepsilon \mathrm{tr}(P^2 b) + O(g \varepsilon^2)` closed on the canonical two-layer chain
`equalRankTwoShear 1` by the single element `b 2 0` (`b_{31}` in `1`-indexed coordinates).

Consequently, when `\mathrm{tr}(P^2 b) ≠ 0`, the depressed characteristic cubic is dominated by its
constant term: its three roots escape at the cube-root scale `(g^2 \varepsilon)^{1/3}` — larger
than `(g \varepsilon)^{1/2}` by `(g / \varepsilon)^{1/6}` — yet sit asymptotically at `120°`
(`1, e^{\pm 2\pi i / 3}`), forming a balanced equilateral triple whose squares cancel identically.
Comparing trajectories in the normalised `(\hat{r}, \hat{q})` plane, a dressed rank-one sheet
leaves the pure-shear origin tangentially along the `\hat{q}`-axis (`\hat{r} = O(\varepsilon^2)`,
`\hat{r} / \hat{q} \to 0`) with active `\hat{q}`-branch of `m`, whereas a dressed rank-two
nilpotent leaves with `\hat{q}` and `\hat{r}` both of order `\varepsilon / g` in any of the four
quadrants and activates the `\hat{r}`-branch of `m`.

## Main declarations

- `Papers.arxiv_2609_32543.adjugate_fin_three_eq_sq_sub_trace`,
  `Papers.arxiv_2609_32543.adjugate_eq_sq_of_isPureShear`,
  `Papers.arxiv_2609_32543.pow_two_ne_zero_iff_rank_eq_two_of_isPureShear`,
  `Papers.arxiv_2609_32543.adjugate_ne_zero_iff_rank_eq_two_of_isPureShear`.
- `Papers.arxiv_2609_32543.dressedRankTwo`,
  `Papers.arxiv_2609_32543.trace_dressedRankTwo`,
  `Papers.arxiv_2609_32543.trace_dressedRankTwo_sq`,
  `Papers.arxiv_2609_32543.secondInvariant_dressedRankTwo`,
  `Papers.arxiv_2609_32543.neg_trace_dressedRankTwo_sq_sub_leading`,
  `Papers.arxiv_2609_32543.trace_two_layers_mul_eq_sum_sheetGate`,
  `Papers.arxiv_2609_32543.thirdInvariant_dressedRankTwo`,
  `Papers.arxiv_2609_32543.thirdInvariant_dressedRankTwo_add_isBigO`,
  `Papers.arxiv_2609_32543.trace_equalRankTwoShear_one_sq_mul`,
  `Papers.arxiv_2609_32543.trace_equalRankTwoShear_one_mul`.
- `Papers.arxiv_2609_32543.rankTwoEscapeScale`,
  `Papers.arxiv_2609_32543.rankTwoEscapeScale_pow_three`,
  `Papers.arxiv_2609_32543.abs_rankTwoEscapeScale`,
  `Papers.arxiv_2609_32543.cubeRoot_div_sqrt_scale`,
  `Papers.arxiv_2609_32543.sum_sq_equilateralMultiset`,
  `Papers.arxiv_2609_32543.dressedRankTwo_escape`.
- `Papers.arxiv_2609_32543.tendsto_normSecondInvariant_dressedSheet_div`,
  `Papers.arxiv_2609_32543.normThirdInvariant_dressedSheet_isBigO_sq`,
  `Papers.arxiv_2609_32543.tendsto_normThirdInvariant_div_normSecondInvariant_dressedSheet`,
  `Papers.arxiv_2609_32543.dressedSheet_activeBranch_normSecondInvariant`,
  `Papers.arxiv_2609_32543.tendsto_normSecondInvariant_dressedRankTwo_div`,
  `Papers.arxiv_2609_32543.tendsto_normThirdInvariant_dressedRankTwo_div`,
  `Papers.arxiv_2609_32543.exists_dressedRankTwo_all_quadrants`,
  `Papers.arxiv_2609_32543.dressedRankTwo_activeBranch_normThirdInvariant`.

## Source correspondence

- `arXiv:2609.32543v1`, Section 4.2.5 ("What the rank assumption fixes", ):
  nilpotent cofactor identity `\mathrm{adj}\, P = P^2`, rank-two non-vanishing cofactor
  characterization, dressed rank-two invariants `Q_a` and `R_a = -g^2 \varepsilon \mathrm{tr}(P^2 b)
  + O(g \varepsilon^2)`, two-layer gate decomposition, `b_{31}` chain-closing element, cube-root
  `(g^2 \varepsilon)^{1/3}` scale and `(g / \varepsilon)^{1/6}` amplification ratio, `120°`
  balanced eigenvalue escape, and active `\hat{q}` vs `\hat{r}` branch dichotomy of `m`.
- `arXiv:2609.32543v1`, Figure 1: normalised invariant-plane trajectories of
  the dressed rank-one sheet (upward swirl and downward strain tangentially along `\hat{q}`) versus
  the dressed rank-two nilpotent (same-order `(\hat{r}, \hat{q})` rays in all four quadrants).

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Asymptotics

namespace Papers.arxiv_2609_32543

/-! ### Nilpotent Cofactor Identity `\mathrm{adj}\,P = P^2` and Rank-Two Characterization -/

/-- Exact Cayley–Hamilton adjugate formula for any `3 × 3` real matrix `M`:
`\mathrm{adj}(M) = M^2 - \mathrm{tr}(M) M + \frac{1}{2}(\mathrm{tr}(M)^2 - \mathrm{tr}(M^2)) I`. -/
theorem adjugate_fin_three_eq_sq_sub_trace (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.adjugate = M ^ 2 - M.trace • M + ((1 / 2 : ℝ) * (M.trace ^ 2 - (M ^ 2).trace)) • 1 := by
  ext i j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply] <;> ring

/-- For any `3 × 3` real pure-shear (nilpotent) tensor `P`, `\mathrm{adj}(P) = P^2`. -/
theorem adjugate_eq_sq_of_isPureShear {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsPureShear P) :
    P.adjugate = P ^ 2 := by
  rw [adjugate_fin_three_eq_sq_sub_trace, hP.trace_eq_zero,
    isSilent_iff_trace_sq_eq_zero.mp hP.isSilent]
  simp

private lemma rte_rank_le_one_of_sq_eq_zero {P : Matrix (Fin 3) (Fin 3) ℝ} (hsq : P ^ 2 = 0) :
    P.rank ≤ 1 := by
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← sq, hsq, Matrix.zero_mulVec]
  have hmono : Module.finrank ℝ (LinearMap.range P.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker P.mulVecLin) := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank ℝ (LinearMap.range P.mulVecLin) ≤ 1
  omega

/-- A `3 × 3` real pure-shear tensor `P` satisfies `P ^ 2 ≠ 0` if and only if `P.rank = 2`. -/
theorem pow_two_ne_zero_iff_rank_eq_two_of_isPureShear {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) : P ^ 2 ≠ 0 ↔ P.rank = 2 := by
  constructor
  · intro hsq_ne
    have hP_ne : P ≠ 0 := fun h0 ↦ hsq_ne (by simp [h0])
    rcases rank_eq_one_or_two_of_isPureShear hP hP_ne with hrk1 | hrk2
    · obtain ⟨g, t, n, -, -, -, hort, rfl⟩ := isPureShear_and_rank_eq_one_iff.mp ⟨hP, hrk1⟩
      exact absurd (planeShearLayer_sq_of_ortho g hort) hsq_ne
    · exact hrk2
  · intro hrk2 hsq0
    have hle := rte_rank_le_one_of_sq_eq_zero hsq0
    omega

/-- For a `3 × 3` real pure-shear tensor `P`, its cofactor matrix is nonzero (`P.adjugate ≠ 0`)
if and only if `P.rank = 2`. -/
theorem adjugate_ne_zero_iff_rank_eq_two_of_isPureShear {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) : P.adjugate ≠ 0 ↔ P.rank = 2 := by
  rw [adjugate_eq_sq_of_isPureShear hP, pow_two_ne_zero_iff_rank_eq_two_of_isPureShear hP]

/-- For a `3 × 3` real pure-shear tensor `P`, `P.adjugate = 0` if and only if `P.rank ≤ 1`. -/
theorem adjugate_eq_zero_iff_rank_le_one_of_isPureShear {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) : P.adjugate = 0 ↔ P.rank ≤ 1 := by
  constructor
  · intro hadj0
    by_cases hP0 : P = 0
    · subst hP0; simp
    · rcases rank_eq_one_or_two_of_isPureShear hP hP0 with hrk1 | hrk2
      · omega
      · exact absurd hadj0 ((adjugate_ne_zero_iff_rank_eq_two_of_isPureShear hP).mpr hrk2)
  · intro hle
    by_contra hne
    have hrk2 := (adjugate_ne_zero_iff_rank_eq_two_of_isPureShear hP).mp hne
    omega

/-! ### Dressed Rank-Two Nilpotent, Two-Layer Gates, and Exact Invariants -/

/-- A pure-shear nilpotent `P` of strength `g` dressed with a residual perturbation `\varepsilon b`:
`\boldsymbol{a} = g \mathsf{P} + \varepsilon \boldsymbol{b}`. -/
def dressedRankTwo (g : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  g • P + ε • b

/-- Definitional expansion of `dressedRankTwo`. -/
theorem dressedRankTwo_def (g : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    dressedRankTwo g P ε b = g • P + ε • b := by rfl

/-- Entrywise evaluation `(dressedRankTwo g P ε b) i j = g * P i j + ε * b i j`. -/
@[simp, grind =]
theorem dressedRankTwo_apply (g : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    dressedRankTwo g P ε b i j = g * P i j + ε * b i j := by
  rw [dressedRankTwo_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]

/-- A dressed rank-one sheet `dressedSheet g t n ε b` is the specialization of `dressedRankTwo` to
`P = planeShearLayer 1 t n`. -/
theorem dressedSheet_eq_dressedRankTwo (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    dressedSheet g t n ε b = dressedRankTwo g (planeShearLayer 1 t n) ε b := by
  ext i j; simp [dressedSheet_apply, planeShearLayer_apply]; ring

/-- When `IsPureShear P` and `b.trace = 0`, `dressedRankTwo g P ε b` is trace-free. -/
theorem trace_dressedRankTwo {g ε : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) (hb : b.trace = 0) :
    (dressedRankTwo g P ε b).trace = 0 := by
  rw [dressedRankTwo_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP.trace_eq_zero,
    hb, smul_zero, smul_zero, add_zero]

/-- `IsTraceFree` predicate form of `trace_dressedRankTwo`. -/
theorem isTraceFree_dressedRankTwo {g ε : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) (hb : IsTraceFree b) :
    IsTraceFree (dressedRankTwo g P ε b) :=
  isTraceFree_iff.mpr (trace_dressedRankTwo hP (isTraceFree_iff.mp hb))

/-- Exact quadratic trace expansion for a dressed pure-shear tensor:
`\mathrm{tr}((g \mathsf{P} + \varepsilon \boldsymbol{b})^2) =
2 g \varepsilon \, \mathrm{tr}(\mathsf{P}\boldsymbol{b}) + \varepsilon^2 \mathrm{tr}(b^2)`. -/
theorem trace_dressedRankTwo_sq {g ε : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) :
    ((dressedRankTwo g P ε b) ^ 2).trace =
      2 * g * ε * (P * b).trace + ε ^ 2 * (b ^ 2).trace := by
  have hsq : (dressedRankTwo g P ε b) ^ 2 =
      g ^ 2 • (P ^ 2) + (g * ε) • (P * b + b * P) + ε ^ 2 • (b ^ 2) := by
    rw [dressedRankTwo_def, sq (g • P + ε • b), sq g, sq P, sq ε, sq b]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    rw [mul_comm ε g]; abel
  rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    isSilent_iff_trace_sq_eq_zero.mp hP.isSilent, smul_zero, zero_add, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_mul_comm b P, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact second invariant `Q_a` of `dressedRankTwo g P ε b` for pure-shear `P`. -/
theorem secondInvariant_dressedRankTwo {g ε : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) :
    secondInvariant (dressedRankTwo g P ε b) =
      -g * ε * (P * b).trace - (1 / 2 : ℝ) * ε ^ 2 * (b ^ 2).trace := by
  rw [secondInvariant_def, trace_dressedRankTwo_sq hP]; ring

/-- Quadratic remainder bound `Q_a + g \varepsilon \, \mathrm{tr}(P b) = O(\varepsilon^2)` as
`\varepsilon \to 0` for `dressedRankTwo`. -/
theorem secondInvariant_dressedRankTwo_add_isBigO {g : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) :
    (fun ε : ℝ ↦ secondInvariant (dressedRankTwo g P ε b) + g * ε * (P * b).trace) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have h : (fun ε : ℝ ↦ secondInvariant (dressedRankTwo g P ε b) + g * ε * (P * b).trace) =
      fun ε : ℝ ↦ (-(1 / 2 : ℝ) * (b ^ 2).trace) * ε ^ 2 := by
    ext ε; rw [secondInvariant_dressedRankTwo hP]; ring
  rw [h]
  exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left _

/-- Pressure-source linearity and sign-rule identity for `dressedRankTwo`: subtracting the leading
term `-2 g \varepsilon \, \mathrm{tr}(\mathsf{P}\boldsymbol{b})` from `-\mathrm{tr}(a^2)` leaves
only the `-\varepsilon^2 \mathrm{tr}(b^2)` residual source, identical in form to the rank-one
sheet. -/
theorem neg_trace_dressedRankTwo_sq_sub_leading {g ε : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) :
    -((dressedRankTwo g P ε b) ^ 2).trace - (-2 * g * ε * (P * b).trace) =
      -ε ^ 2 * (b ^ 2).trace := by
  rw [trace_dressedRankTwo_sq hP]; ring

/-- Closed-gate silence for `dressedRankTwo`: when `\mathrm{tr}(P b) = 0`, `P` contributes nothing
to the pressure source at any strength `g`. -/
theorem neg_trace_dressedRankTwo_sq_of_trace_mul_eq_zero {g ε : ℝ}
    {P b : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsPureShear P) (hgate : (P * b).trace = 0) :
    -((dressedRankTwo g P ε b) ^ 2).trace = -ε ^ 2 * (b ^ 2).trace := by
  rw [trace_dressedRankTwo_sq hP, hgate]; ring

/-- For any superposition of two plane shear layers, the coupling `\mathrm{tr}(P b)` decomposes as
the weighted sum of the two individual layer gates `sheetGate`. -/
theorem trace_two_layers_mul_eq_sum_sheetGate (w₁ w₂ : ℝ)
    (t₁ n₁ t₂ n₂ : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    ((planeShearLayer w₁ t₁ n₁ + planeShearLayer w₂ t₂ n₂) * b).trace =
      w₁ * sheetGate t₁ n₁ b + w₂ * sheetGate t₂ n₂ b := by
  have hsmul : ∀ (w : ℝ) (t n : EuclideanSpace ℝ (Fin 3)),
      planeShearLayer w t n = w • planeShearLayer 1 t n := fun w t n ↦ by
    ext i j; simp [planeShearLayer_apply, mul_assoc]
  rw [hsmul w₁ t₁ n₁, hsmul w₂ t₂ n₂, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    ← sheetGate_eq_trace, ← sheetGate_eq_trace]

private lemma rte_det_linear_comb_fin_three (g : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    (g • P + ε • b).det =
      g ^ 3 * P.det + g ^ 2 * ε * (P.adjugate * b).trace +
        g * ε ^ 2 * (b.adjugate * P).trace + ε ^ 3 * b.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]; dsimp
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  dsimp [Matrix.vecHead, Matrix.vecTail]; ring

/-- Exact third invariant `R_a = -\det(g \mathsf{P} + \varepsilon \boldsymbol{b})` for pure-shear
`P`, exhibiting the leading `-g^2 \varepsilon \, \mathrm{tr}(\mathsf{P}^2 \boldsymbol{b})` cofactor
term from `\mathrm{adj}(\mathsf{P}) = \mathsf{P}^2`. -/
theorem thirdInvariant_dressedRankTwo {g ε : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) :
    thirdInvariant (dressedRankTwo g P ε b) =
      -g ^ 2 * ε * (P ^ 2 * b).trace - g * ε ^ 2 * (b.adjugate * P).trace - ε ^ 3 * b.det := by
  rw [thirdInvariant_def, dressedRankTwo_def, rte_det_linear_comb_fin_three, hP.det_eq_zero,
    adjugate_eq_sq_of_isPureShear hP]
  ring

/-- Quadratic remainder bound `R_a + g^2 \varepsilon \, \mathrm{tr}(P^2 b) = O(\varepsilon^2)` as
`\varepsilon \to 0` for `dressedRankTwo`. -/
theorem thirdInvariant_dressedRankTwo_add_isBigO {g : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsPureShear P) :
    (fun ε : ℝ ↦
      thirdInvariant (dressedRankTwo g P ε b) + g ^ 2 * ε * (P ^ 2 * b).trace) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have h : (fun ε : ℝ ↦
      thirdInvariant (dressedRankTwo g P ε b) + g ^ 2 * ε * (P ^ 2 * b).trace) =
      fun ε : ℝ ↦ (-g * (b.adjugate * P).trace) * ε ^ 2 + (-b.det) * ε ^ 3 := by
    ext ε; rw [thirdInvariant_dressedRankTwo hP]; ring
  rw [h]
  have h2 := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left
    (-g * (b.adjugate * P).trace)
  have h3 := ((Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO).const_mul_left
    (-b.det)
  exact h2.add h3

/-- For the canonical pair of layers `u_1 = x_2` and `u_2 = x_3` (`equalRankTwoShear 1`), squaring
yields the single rank-one layer `\boldsymbol{e}_0 \otimes \boldsymbol{e}_2`. -/
theorem equalRankTwoShear_one_sq :
    (equalRankTwoShear 1) ^ 2 = planeShearLayer 1 (basisVec 0) (basisVec 2) := by
  ext i j
  rw [sq, Matrix.mul_apply, planeShearLayer_apply]
  fin_cases i <;> fin_cases j <;>
    simp [equalRankTwoShear_apply, basisVec_ofLp]

/-- On `equalRankTwoShear 1`, the chain-closing cofactor trace `\mathrm{tr}(P^2 b)` selects the
single residual entry `b 2 0` (`b_{31}` in `1`-indexed coordinates), i.e. the residual velocity
along the second layer's normal varying along the first layer's velocity direction. -/
theorem trace_equalRankTwoShear_one_sq_mul (b : Matrix (Fin 3) (Fin 3) ℝ) :
    ((equalRankTwoShear 1) ^ 2 * b).trace = b 2 0 := by
  rw [equalRankTwoShear_one_sq, ← sheetGate_eq_trace, sheetGate_def]
  simp [basisVec_ofLp]

/-- On `equalRankTwoShear 1`, the pressure-source trace `\mathrm{tr}(P b)` sums the two layer gates
`b 1 0 + b 2 1` (`b_{21} + b_{32}` in `1`-indexed coordinates). -/
theorem trace_equalRankTwoShear_one_mul (b : Matrix (Fin 3) (Fin 3) ℝ) :
    (equalRankTwoShear 1 * b).trace = b 1 0 + b 2 1 := by
  rw [equalRankTwoShear_def, trace_two_layers_mul_eq_sum_sheetGate, one_mul, one_mul, sheetGate_def,
    sheetGate_def]
  simp [basisVec_ofLp]

/-! ### Cube-Root `120°` Balanced Eigenvalue Escape -/

/-- Signed real cube-root scale `(g^2 \varepsilon c_2)^{1/3}` governing the escaping eigenvalues of
`dressedRankTwo g P ε b` with `c_2 = \mathrm{tr}(P^2 b)`. -/
def rankTwoEscapeScale (g ε c₂ : ℝ) : ℝ :=
  if 0 ≤ c₂ then (g ^ 2 * ε * c₂) ^ ((1 : ℝ) / 3)
  else -((g ^ 2 * ε * (-c₂)) ^ ((1 : ℝ) / 3))

/-- Definitional expansion of `rankTwoEscapeScale`. -/
theorem rankTwoEscapeScale_def (g ε c₂ : ℝ) :
    rankTwoEscapeScale g ε c₂ =
      if 0 ≤ c₂ then (g ^ 2 * ε * c₂) ^ ((1 : ℝ) / 3)
      else -((g ^ 2 * ε * (-c₂)) ^ ((1 : ℝ) / 3)) := by rfl

/-- Exact cube identity `(rankTwoEscapeScale g ε c₂) ^ 3 = g ^ 2 * ε * c₂` for `0 ≤ ε`. -/
theorem rankTwoEscapeScale_pow_three (g : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (c₂ : ℝ) :
    (rankTwoEscapeScale g ε c₂) ^ 3 = g ^ 2 * ε * c₂ := by
  rw [rankTwoEscapeScale_def]
  split_ifs with hc
  · have hnn : 0 ≤ g ^ 2 * ε * c₂ := by positivity
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
  · have hnn : 0 ≤ g ^ 2 * ε * (-c₂) := mul_nonneg (mul_nonneg (sq_nonneg g) hε) (by linarith)
    have hpow : ((g ^ 2 * ε * (-c₂)) ^ ((1 : ℝ) / 3)) ^ 3 = g ^ 2 * ε * (-c₂) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
    calc
      (-((g ^ 2 * ε * (-c₂)) ^ ((1 : ℝ) / 3))) ^ 3 =
          -(((g ^ 2 * ε * (-c₂)) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      _ = -(g ^ 2 * ε * (-c₂)) := by rw [hpow]
      _ = g ^ 2 * ε * c₂ := by ring

/-- Magnitude identity `|rankTwoEscapeScale g ε c₂| = (g^2 \varepsilon |c_2|)^{1/3}` for `0 ≤ ε`. -/
theorem abs_rankTwoEscapeScale (g : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (c₂ : ℝ) :
    |rankTwoEscapeScale g ε c₂| = (g ^ 2 * ε * |c₂|) ^ ((1 : ℝ) / 3) := by
  rw [rankTwoEscapeScale_def]
  split_ifs with hc
  · rw [abs_of_nonneg hc, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  · have hneg : c₂ < 0 := lt_of_not_ge hc
    have hnn : 0 ≤ g ^ 2 * ε * (-c₂) := mul_nonneg (mul_nonneg (sq_nonneg g) hε) (by linarith)
    rw [abs_neg, abs_of_neg hneg, abs_of_nonneg (Real.rpow_nonneg hnn _)]

/-- Factored magnitude `|rankTwoEscapeScale g ε c₂| = g^{2/3} \varepsilon^{1/3} |c_2|^{1/3}` for
`0 ≤ g` and `0 ≤ ε`. -/
theorem abs_rankTwoEscapeScale_eq_mul_rpow {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (c₂ : ℝ) :
    |rankTwoEscapeScale g ε c₂| =
      g ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) * |c₂| ^ ((1 : ℝ) / 3) := by
  rw [abs_rankTwoEscapeScale g hε c₂, Real.mul_rpow (mul_nonneg (sq_nonneg g) hε) (abs_nonneg c₂),
    Real.mul_rpow (sq_nonneg g) hε, ← Real.rpow_natCast g 2, ← Real.rpow_mul hg]
  norm_num

/-- Amplification-ratio identity comparing the rank-two cube-root escape scale
`(g^2 \varepsilon)^{1/3}` against the rank-one square-root escape scale `(g \varepsilon)^{1/2}`:
`(g^2 \varepsilon)^{1/3} / \sqrt{g \varepsilon} = (g / \varepsilon)^{1/6}` for `0 < g`, `0 < ε`. -/
theorem cubeRoot_div_sqrt_scale {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    (g ^ 2 * ε) ^ ((1 : ℝ) / 3) / √(g * ε) = (g / ε) ^ ((1 : ℝ) / 6) := by
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp ?_
  have hnum : ((g ^ 2 * ε) ^ ((1 : ℝ) / 3)) ^ 6 = (g ^ 2 * ε) ^ 2 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 3) * ((6 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden : (√(g * ε)) ^ 6 = (g * ε) ^ 3 := by
    rw [show (√(g * ε)) ^ 6 = ((√(g * ε)) ^ 2) ^ 3 by ring, Real.sq_sqrt (by positivity)]
  have hrhs : ((g / ε) ^ ((1 : ℝ) / 6)) ^ 6 = g / ε := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
  rw [div_pow, hnum, hden, hrhs]
  field_simp [hg.ne', hε.ne']

private lemma rte_omega_pos_eq :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      (-1 / 2 : ℂ) + (((√3 : ℝ) : ℂ) / 2) * Complex.I := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

private lemma rte_omega_neg_eq :
    Complex.exp (-2 * Real.pi * Complex.I / 3) =
      (-1 / 2 : ℂ) - (((√3 : ℝ) : ℂ) / 2) * Complex.I := by
  have harg : (-2 * Real.pi * Complex.I / 3 : ℂ) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (-(2 * Real.pi / 3)) = -1 / 2 := by
    rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (-(2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [Real.sin_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

/-- The sum of the squares of any equilateral `120°` eigenvalue triple `equilateralMultiset z`
vanishes identically. -/
theorem sum_sq_equilateralMultiset (z : ℂ) :
    ((equilateralMultiset z).map (· ^ 2)).sum = 0 := by
  have h3 : (((√3 : ℝ) : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
  rw [equilateralMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, rte_omega_pos_eq, rte_omega_neg_eq]
  ring_nf; rw [Complex.I_sq, h3]; ring

private lemma rte_eigenvalueMultiset_eq_of_vieta {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.trace = 0)
    {z0 zp zm : ℂ} (hsum : z0 + zp + zm = 0)
    (hquad : z0 * zp + z0 * zm + zp * zm = (secondInvariant A : ℂ))
    (hprod : -(z0 * zp * zm) = (thirdInvariant A : ℂ)) :
    eigenvalueMultiset A = {z0, zp, zm} := by
  have hfact : (X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) : ℂ[X]) =
      (X - C z0) * (X - C zp) * (X - C zm) := by
    calc (X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) : ℂ[X])
        = X ^ 3 - C (z0 + zp + zm) * X ^ 2 + C (z0 * zp + z0 * zm + zp * zm) * X +
            C (-(z0 * zp * zm)) := by rw [hsum, hquad, hprod, map_zero, zero_mul, sub_zero]
      _ = (X - C z0) * (X - C zp) * (X - C zm) := by
          simp only [map_add, map_mul, map_neg]; ring
  have hne0p : (X - C z0 : ℂ[X]) * (X - C zp) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero z0) (X_sub_C_ne_zero zp)
  have hne0pm : (X - C z0 : ℂ[X]) * (X - C zp) * (X - C zm) ≠ 0 :=
    mul_ne_zero hne0p (X_sub_C_ne_zero zm)
  rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero hA, hfact,
    Polynomial.roots_mul hne0pm, Polynomial.roots_mul hne0p, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma rte_exists_rescaled_unit_root {p q : ℝ → ℝ} {P₀ Q₀ : ℝ}
    (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀)
    (hp : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, |p ε| ≤ P₀ * ε ^ ((1 : ℝ) / 3))
    (hq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, |q ε + 1| ≤ Q₀ * ε ^ ((1 : ℝ) / 3)) :
    ∃ (w₀ : ℝ → ℝ) (M δ₀ : ℝ), 0 < M ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ ε ∈ Set.Ioo 0 δ₀,
        |w₀ ε - 1| ≤ M * ε ^ ((1 : ℝ) / 3) ∧
        |w₀ ε - 1| ≤ 1 / 4 ∧
        (w₀ ε) ^ 3 + p ε * w₀ ε + q ε = 0 := by
  classical
  let M : ℝ := 2 * (P₀ + Q₀ + 1)
  have hM_pos : 0 < M := by positivity
  let δt : ℝ := min 1 (1 / (4 * M))
  have hδt_pos : 0 < δt := by positivity
  let δ₀ : ℝ := δt ^ 3
  have hδ₀_pos : 0 < δ₀ := pow_pos hδt_pos 3
  have hδ₀_le : δ₀ ≤ 1 := pow_le_one₀ hδt_pos.le (min_le_left _ _)
  let F (ε x : ℝ) : ℝ := x ^ 3 + p ε * x + q ε
  have hne : ∀ ε ∈ Set.Ioo 0 δ₀,
      ∃ r : ℝ, |r - 1| ≤ M * ε ^ ((1 : ℝ) / 3) ∧ |r - 1| ≤ 1 / 4 ∧ F ε r = 0 := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, lt_of_lt_of_le hε.2 hδ₀_le⟩
    let t : ℝ := ε ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos _
    have ht3 : t ^ 3 = ε := by
      dsimp only [t]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε_pos.le]; norm_num
    have ht_lt : t < δt := lt_of_pow_lt_pow_left₀ 3 hδt_pos.le (by rw [ht3]; exact hε.2)
    have hMt_le : M * t ≤ 1 / 4 := by
      have hlt : t < 1 / (4 * M) := lt_of_lt_of_le ht_lt (min_le_right _ _)
      have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp hlt
      linarith
    have hp_bd : |p ε| ≤ P₀ * t := hp ε hε1
    have hq_bd : |q ε + 1| ≤ Q₀ * t := hq ε hε1
    have hrem : ∀ η : ℝ, |η| = M * t →
        |3 * η ^ 2 + η ^ 3 + p ε * (1 + η) + (q ε + 1)| ≤ (2 * M) * t := by
      intro η hη
      have hη_quarter : |η| ≤ 1 / 4 := hη ▸ hMt_le
      have hη_sq : η ^ 2 = (M * t) ^ 2 := by rw [← sq_abs, hη]
      have h1 : |3 * η ^ 2 + η ^ 3| ≤ M * t := by
        have hfact : |3 * η ^ 2 + η ^ 3| = η ^ 2 * |3 + η| := by
          rw [show 3 * η ^ 2 + η ^ 3 = η ^ 2 * (3 + η) by ring, abs_mul,
            abs_of_nonneg (sq_nonneg η)]
        have h3η : |3 + η| ≤ 4 := by linarith [abs_add_le 3 η, show |(3 : ℝ)| = 3 by norm_num]
        calc |3 * η ^ 2 + η ^ 3|
            = η ^ 2 * |3 + η| := hfact
          _ = (M * t) ^ 2 * |3 + η| := by rw [hη_sq]
          _ ≤ (M * t) ^ 2 * 4 := mul_le_mul_of_nonneg_left h3η (sq_nonneg (M * t))
          _ = (M * t) * (4 * (M * t)) := by ring
          _ ≤ (M * t) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hMt_le]) (mul_pos hM_pos ht_pos).le
          _ = M * t := mul_one _
      have h2 : |p ε * (1 + η)| ≤ 2 * P₀ * t := by
        have h1η : |1 + η| ≤ 2 := by linarith [abs_add_le 1 η, show |(1 : ℝ)| = 1 by norm_num]
        rw [abs_mul]
        calc |p ε| * |1 + η| ≤ (P₀ * t) * 2 :=
              mul_le_mul hp_bd h1η (abs_nonneg _) (by positivity)
          _ = 2 * P₀ * t := by ring
      have htri : |3 * η ^ 2 + η ^ 3 + p ε * (1 + η) + (q ε + 1)| ≤
          |3 * η ^ 2 + η ^ 3| + |p ε * (1 + η)| + |q ε + 1| := by
        linarith [abs_add_le (3 * η ^ 2 + η ^ 3 + p ε * (1 + η)) (q ε + 1),
          abs_add_le (3 * η ^ 2 + η ^ 3) (p ε * (1 + η))]
      dsimp only [M] at h1 ⊢
      nlinarith
    have hF_shift : ∀ η : ℝ,
        F ε (1 + η) = 3 * η + (3 * η ^ 2 + η ^ 3 + p ε * (1 + η) + (q ε + 1)) := fun η ↦ by
      dsimp only [F]; ring
    have hMt_pos : 0 < M * t := mul_pos hM_pos ht_pos
    have hrem_neg := hrem (-(M * t)) (by rw [abs_neg, abs_of_pos hMt_pos])
    have hrem_pos := hrem (M * t) (abs_of_pos hMt_pos)
    have hlow : F ε (1 - M * t) ≤ 0 := by
      rw [show 1 - M * t = 1 + (-(M * t)) by ring, hF_shift]
      linarith [(abs_le.mp hrem_neg).2]
    have hhigh : 0 ≤ F ε (1 + M * t) := by
      rw [hF_shift]
      linarith [(abs_le.mp hrem_pos).1]
    have hcont : ContinuousOn (F ε) (Set.Icc (1 - M * t) (1 + M * t)) :=
      (((continuous_id.pow 3).add (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn
    obtain ⟨r, hr_mem, hr0⟩ :=
      intermediate_value_Icc (by linarith : 1 - M * t ≤ 1 + M * t) hcont ⟨hlow, hhigh⟩
    have hr_abs : |r - 1| ≤ M * t := abs_le.mpr ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
    exact ⟨r, hr_abs, hr_abs.trans hMt_le, hr0⟩
  have hex : ∀ ε : ℝ, ∃ r : ℝ, ε ∈ Set.Ioo 0 δ₀ →
      |r - 1| ≤ M * ε ^ ((1 : ℝ) / 3) ∧ |r - 1| ≤ 1 / 4 ∧ F ε r = 0 := fun ε ↦ by
    by_cases hε : ε ∈ Set.Ioo 0 δ₀
    · obtain ⟨r, hr⟩ := hne ε hε; exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨1, fun h ↦ absurd h hε⟩
  choose w₀ hw₀ using hex
  exact ⟨w₀, M, δ₀, hM_pos, hδ₀_pos, hδ₀_le, hw₀⟩

private lemma rte_tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ p) 0 := continuousAt_id.rpow_const (Or.inr hp.le)
  simpa only [Real.zero_rpow hp.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma rte_tendsto_of_sub_isBigO_rpow_one_third {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {f : ℝ → 𝕜} {u : 𝕜}
    (hO : (fun ε : ℝ ↦ f ε - u) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / 3))) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have hsub : Tendsto (fun ε : ℝ ↦ f ε - u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hO.trans_tendsto (rte_tendsto_rpow_pos_nhdsGT_zero (p := (1 : ℝ) / 3) (by norm_num))
  simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := u))

/-- Cube-root `120°` balanced eigenvalue escape for a dressed rank-two pure-shear tensor: for
`0 < g`, `IsPureShear P`, `b.trace = 0`, and `(P ^ 2 * b).trace ≠ 0`, the three eigenvalues of
`dressedRankTwo g P ε b` split as a real root and a non-real conjugate pair escaping at scale
`rankTwoEscapeScale g ε (P ^ 2 * b).trace` along `1, e^{2\pi i / 3}, e^{-2\pi i / 3}` up to
`O(\varepsilon^{2/3})`, so the leading equilateral triple is balanced (`\sum \lambda_i^2 = 0`). -/
theorem dressedRankTwo_escape {g : ℝ} {P b : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g) (hP : IsPureShear P) (hb : b.trace = 0) (hc₂ : (P ^ 2 * b).trace ≠ 0) :
    let c₂ := (P ^ 2 * b).trace
    ∃ (lamZero : ℝ → ℝ) (lamPlus lamMinus : ℝ → ℂ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (lamPlus ε).im ≠ 0 ∧ lamMinus ε = star (lamPlus ε) ∧
        eigenvalueMultiset (dressedRankTwo g P ε b) =
          {(lamZero ε : ℂ), lamPlus ε, lamMinus ε}) ∧
      ((fun ε ↦ lamZero ε - rankTwoEscapeScale g ε c₂) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε ^ ((2 : ℝ) / 3))) ∧
      ((fun ε ↦ lamPlus ε -
          (rankTwoEscapeScale g ε c₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ ((2 : ℝ) / 3))) ∧
      ((fun ε ↦ lamMinus ε -
          (rankTwoEscapeScale g ε c₂ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ ((2 : ℝ) / 3))) ∧
      Tendsto (fun ε ↦ lamZero ε / rankTwoEscapeScale g ε c₂) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε ↦ lamPlus ε / (rankTwoEscapeScale g ε c₂ : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (2 * Real.pi * Complex.I / 3))) ∧
      Tendsto (fun ε ↦ lamMinus ε / (rankTwoEscapeScale g ε c₂ : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (-2 * Real.pi * Complex.I / 3))) ∧
      (∀ ε : ℝ, ((equilateralMultiset (rankTwoEscapeScale g ε c₂ : ℂ)).map (· ^ 2)).sum = 0) := by
  dsimp only
  let c₂ : ℝ := (P ^ 2 * b).trace
  let c₁ : ℝ := (P * b).trace
  let q₂ : ℝ := -(1 / 2 : ℝ) * (b ^ 2).trace
  let r₂ : ℝ := -g * (b.adjugate * P).trace
  let r₃ : ℝ := -b.det
  let s (ε : ℝ) : ℝ := rankTwoEscapeScale g ε c₂
  let α : ℝ := (g ^ 2 * |c₂|) ^ ((1 : ℝ) / 3)
  have hc₂_abs : 0 < |c₂| := abs_pos.mpr hc₂
  have hg2c2_pos : 0 < g ^ 2 * |c₂| := mul_pos (sq_pos_of_ne_zero hg.ne') hc₂_abs
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hg2c2_pos _
  have hs_abs : ∀ ε : ℝ, 0 < ε → |s ε| = α * ε ^ ((1 : ℝ) / 3) := fun ε hε ↦ by
    dsimp only [s, α]
    rw [abs_rankTwoEscapeScale g hε.le c₂,
      show g ^ 2 * ε * |c₂| = (g ^ 2 * |c₂|) * ε by ring,
      Real.mul_rpow hg2c2_pos.le hε.le]
  have hs_ne : ∀ ε : ℝ, 0 < ε → s ε ≠ 0 := fun ε hε ↦ by
    refine abs_ne_zero.mp ?_
    rw [hs_abs ε hε]
    exact (mul_pos hα_pos (Real.rpow_pos_of_pos hε _)).ne'
  let p (ε : ℝ) : ℝ := secondInvariant (dressedRankTwo g P ε b) / (s ε) ^ 2
  let q (ε : ℝ) : ℝ := thirdInvariant (dressedRankTwo g P ε b) / (s ε) ^ 3
  let P₀ : ℝ := (|g * c₁| + |q₂|) / α ^ 2
  let Q₀ : ℝ := (|r₂| + |r₃|) / (g ^ 2 * |c₂|)
  have hp_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, |p ε| ≤ P₀ * ε ^ ((1 : ℝ) / 3) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_le : ε ≤ 1 := hε.2.le
    let t : ℝ := ε ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos _
    have ht3 : t ^ 3 = ε := by
      dsimp only [t]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε_pos.le]; norm_num
    have hs2 : (s ε) ^ 2 = α ^ 2 * t ^ 2 := by
      rw [← sq_abs (s ε), hs_abs ε hε_pos]; dsimp only [t]; ring
    have hp_eq : p ε = (-g * c₁ + q₂ * ε) * t / α ^ 2 := by
      dsimp only [p, c₁, q₂]
      rw [secondInvariant_dressedRankTwo hP, hs2, ← ht3]
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hα_ne : α ≠ 0 := hα_pos.ne'
      field_simp; ring
    have hnum_le : |-g * c₁ + q₂ * ε| ≤ |g * c₁| + |q₂| := by
      calc |-g * c₁ + q₂ * ε|
          ≤ |-g * c₁| + |q₂ * ε| := abs_add_le _ _
        _ = |g * c₁| + |q₂| * ε := by
            rw [show -g * c₁ = -(g * c₁) by ring, abs_neg, abs_mul q₂, abs_of_pos hε_pos]
        _ ≤ |g * c₁| + |q₂| * 1 := by
            linarith [mul_le_mul_of_nonneg_left hε_le (abs_nonneg q₂)]
        _ = |g * c₁| + |q₂| := by ring
    rw [hp_eq, abs_div, abs_mul, abs_of_pos ht_pos, abs_of_pos (sq_pos_of_ne_zero hα_pos.ne')]
    dsimp only [P₀, t]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le ht_pos.le) (sq_nonneg α)
  have hq_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, |q ε + 1| ≤ Q₀ * ε ^ ((1 : ℝ) / 3) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_le : ε ≤ 1 := hε.2.le
    let t : ℝ := ε ^ ((1 : ℝ) / 3)
    have ht_le_one : t ≤ 1 := Real.rpow_le_one hε_pos.le hε_le (by norm_num)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos _
    have ht3 : t ^ 3 = ε := by
      dsimp only [t]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε_pos.le]; norm_num
    have hs3 : (s ε) ^ 3 = g ^ 2 * ε * c₂ := rankTwoEscapeScale_pow_three g hε_pos.le c₂
    have hq_eq : q ε + 1 = (r₂ + r₃ * ε) * ε / (g ^ 2 * c₂) := by
      dsimp only [q, r₂, r₃]
      rw [thirdInvariant_dressedRankTwo hP, hs3]
      dsimp only [c₂] at hc₂ ⊢
      have hg_ne : g ≠ 0 := hg.ne'
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      field_simp [hc₂]; ring
    have hnum_le : |r₂ + r₃ * ε| ≤ |r₂| + |r₃| := by
      calc |r₂ + r₃ * ε|
          ≤ |r₂| + |r₃ * ε| := abs_add_le _ _
        _ = |r₂| + |r₃| * ε := by rw [abs_mul r₃ ε, abs_of_pos hε_pos]
        _ ≤ |r₂| + |r₃| * 1 := by
            linarith [mul_le_mul_of_nonneg_left hε_le (abs_nonneg r₃)]
        _ = |r₂| + |r₃| := by ring
    have hε_le_t : ε ≤ t := by
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht_pos, ht_le_one]
      rw [← ht3]
      nlinarith [mul_le_mul_of_nonneg_right ht2_le ht_pos.le]
    rw [hq_eq, abs_div, abs_mul, abs_of_pos hε_pos, abs_mul, abs_of_pos (sq_pos_of_ne_zero hg.ne')]
    dsimp only [Q₀, t]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hnum_le hε_le_t hε_pos.le (by positivity)) hg2c2_pos.le
  obtain ⟨w₀, M, δ₀, hM_pos, hδ₀_pos, hδ₀_le, hw₀_mem⟩ :=
    rte_exists_rescaled_unit_root (by positivity) (by positivity) hp_bd hq_bd
  let Dw (ε : ℝ) : ℝ := p ε + (3 / 4 : ℝ) * (w₀ ε) ^ 2
  let KD : ℝ := P₀ + (27 / 16 : ℝ) * M
  have hKD_pos : 0 < KD := by positivity
  let δt₁ : ℝ := min 1 ((3 / 8 : ℝ) / KD)
  have hδt₁_pos : 0 < δt₁ := by positivity
  let δ₁ : ℝ := min δ₀ (δt₁ ^ 3)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (pow_pos hδt₁_pos 3)
  have hDw_props : ∀ ε ∈ Set.Ioo 0 δ₁,
      (3 / 8 : ℝ) ≤ Dw ε ∧ |Dw ε - 3 / 4| ≤ KD * ε ^ ((1 : ℝ) / 3) ∧
      |√(Dw ε) - √3 / 2| ≤ (2 * KD / √3) * ε ^ ((1 : ℝ) / 3) := by
    intro ε hεδ₁
    have hε_pos : 0 < ε := hεδ₁.1
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hε_pos, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, lt_of_lt_of_le hεδ₀.2 hδ₀_le⟩
    obtain ⟨hw_bd, hw_quarter, -⟩ := hw₀_mem ε hεδ₀
    let t : ℝ := ε ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos _
    have ht3 : t ^ 3 = ε := by
      dsimp only [t]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε_pos.le]; norm_num
    have ht_lt : t < δt₁ := lt_of_pow_lt_pow_left₀ 3 hδt₁_pos.le
      (by rw [ht3]; exact lt_of_lt_of_le hεδ₁.2 (min_le_right _ _))
    have hKDt_le : KD * t ≤ 3 / 8 := by
      have hlt : t < (3 / 8 : ℝ) / KD := lt_of_lt_of_le ht_lt (min_le_right _ _)
      linarith [(lt_div_iff₀ hKD_pos).mp hlt]
    have hw_plus : |w₀ ε + 1| ≤ 9 / 4 := by
      rw [show w₀ ε + 1 = (w₀ ε - 1) + 2 by ring]
      linarith [abs_add_le (w₀ ε - 1) 2, hw_quarter, show |(2 : ℝ)| = 2 by norm_num]
    have hDw_diff : |Dw ε - 3 / 4| ≤ KD * t := by
      have hid : Dw ε - 3 / 4 = p ε + (3 / 4 : ℝ) * ((w₀ ε - 1) * (w₀ ε + 1)) := by
        dsimp only [Dw]; ring
      have hw_bd_t : |w₀ ε - 1| ≤ M * t := hw_bd
      have hp_t : |p ε| ≤ P₀ * t := hp_bd ε hε1
      have hprod : |w₀ ε - 1| * |w₀ ε + 1| ≤ (M * t) * (9 / 4) :=
        mul_le_mul hw_bd_t hw_plus (abs_nonneg _) (by positivity)
      calc |Dw ε - 3 / 4|
          = |p ε + (3 / 4 : ℝ) * ((w₀ ε - 1) * (w₀ ε + 1))| := by rw [hid]
        _ ≤ |p ε| + |(3 / 4 : ℝ) * ((w₀ ε - 1) * (w₀ ε + 1))| := abs_add_le _ _
        _ = |p ε| + (3 / 4 : ℝ) * (|w₀ ε - 1| * |w₀ ε + 1|) := by
            rw [abs_mul (3 / 4 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
              abs_mul (w₀ ε - 1) (w₀ ε + 1)]
        _ ≤ P₀ * t + (3 / 4 : ℝ) * ((M * t) * (9 / 4)) := by linarith
        _ = KD * t := by dsimp only [KD]; ring
    have hDw_low : (3 / 8 : ℝ) ≤ Dw ε := by linarith [(abs_le.mp hDw_diff).1]
    have hs3_pos : 0 < √3 := Real.sqrt_pos.mpr (by positivity)
    have hsum_sqrt : √3 / 2 ≤ √(Dw ε) + √3 / 2 := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hprod_sqrt : |√(Dw ε) - √3 / 2| * (√(Dw ε) + √3 / 2) = |Dw ε - 3 / 4| := by
      have hsum_pos : 0 < √(Dw ε) + √3 / 2 := by positivity
      rw [← abs_of_pos hsum_pos, ← abs_mul]
      congr 1
      calc (√(Dw ε) - √3 / 2) * (√(Dw ε) + √3 / 2)
          = (√(Dw ε)) ^ 2 - (√3) ^ 2 / 4 := by ring
        _ = Dw ε - 3 / 4 := by
            rw [Real.sq_sqrt (by linarith : 0 ≤ Dw ε), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
    have hsqrt_bd : |√(Dw ε) - √3 / 2| ≤ (2 * KD / √3) * t := by
      have hmul : |√(Dw ε) - √3 / 2| * (√3 / 2) ≤ KD * t := by
        nlinarith [abs_nonneg (√(Dw ε) - √3 / 2)]
      have hdiv := (le_div_iff₀ (by positivity : 0 < √3 / 2)).mpr hmul
      calc |√(Dw ε) - √3 / 2| ≤ KD * t / (√3 / 2) := hdiv
        _ = (2 * KD / √3) * t := by field_simp [hs3_pos.ne']
    exact ⟨hDw_low, hDw_diff, hsqrt_bd⟩
  let wp (ε : ℝ) : ℂ := ((-(1 / 2 : ℝ) * w₀ ε : ℝ) : ℂ) + ((√(Dw ε) : ℝ) : ℂ) * Complex.I
  let wm (ε : ℝ) : ℂ := ((-(1 / 2 : ℝ) * w₀ ε : ℝ) : ℂ) - ((√(Dw ε) : ℝ) : ℂ) * Complex.I
  let lamZero (ε : ℝ) : ℝ := s ε * w₀ ε
  let lamPlus (ε : ℝ) : ℂ := (s ε : ℂ) * wp ε
  let lamMinus (ε : ℝ) : ℂ := (s ε : ℂ) * wm ε
  have hev_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (lamPlus ε).im ≠ 0 ∧ lamMinus ε = star (lamPlus ε) ∧
      eigenvalueMultiset (dressedRankTwo g P ε b) =
        {(lamZero ε : ℂ), lamPlus ε, lamMinus ε} := by
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hεδ₁
    have hε_pos : 0 < ε := hεδ₁.1
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hε_pos, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    obtain ⟨-, -, hw_root⟩ := hw₀_mem ε hεδ₀
    have hDw_pos : 0 < Dw ε := lt_of_lt_of_le (by positivity) (hDw_props ε hεδ₁).1
    have hs_nz : s ε ≠ 0 := hs_ne ε hε_pos
    have him : (lamPlus ε).im ≠ 0 := by
      dsimp only [lamPlus, wp]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero,
        zero_add]
      exact mul_ne_zero hs_nz (Real.sqrt_pos.mpr hDw_pos).ne'
    have hconj : lamMinus ε = star (lamPlus ε) := by
      dsimp only [lamPlus, lamMinus, wp, wm]
      simp [Complex.ext_iff]
    have hwp_wm : wp ε * wm ε = ((p ε + (w₀ ε) ^ 2 : ℝ) : ℂ) := by
      have hr : (-(1 / 2 : ℝ) * w₀ ε) ^ 2 + (√(Dw ε)) ^ 2 = p ε + (w₀ ε) ^ 2 := by
        rw [Real.sq_sqrt hDw_pos.le]; dsimp only [Dw]; ring
      have hc_eq : (((-(1 / 2 : ℝ) * w₀ ε) ^ 2 + (√(Dw ε)) ^ 2 : ℝ) : ℂ) =
          ((p ε + (w₀ ε) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hr
      dsimp only [wp, wm]
      rw [← hc_eq]; push_cast
      linear_combination -Complex.I_sq * ((√(Dw ε) : ℝ) : ℂ) ^ 2
    refine ⟨him, hconj, ?_⟩
    apply rte_eigenvalueMultiset_eq_of_vieta (trace_dressedRankTwo hP hb)
    · dsimp only [lamZero, lamPlus, lamMinus, wp, wm]; push_cast; ring
    · have hQ_eq : (s ε) ^ 2 * p ε = secondInvariant (dressedRankTwo g P ε b) := by
        dsimp only [p]; field_simp [hs_nz]
      have hquad_w : (w₀ ε : ℂ) * wp ε + (w₀ ε : ℂ) * wm ε + wp ε * wm ε = (p ε : ℂ) := by
        rw [hwp_wm]; dsimp only [wp, wm]; push_cast; ring
      calc ((lamZero ε : ℂ) * lamPlus ε + (lamZero ε : ℂ) * lamMinus ε + lamPlus ε * lamMinus ε)
          = (s ε : ℂ) ^ 2 * ((w₀ ε : ℂ) * wp ε + (w₀ ε : ℂ) * wm ε + wp ε * wm ε) := by
              dsimp only [lamZero, lamPlus, lamMinus]; push_cast; ring
        _ = (s ε : ℂ) ^ 2 * (p ε : ℂ) := by rw [hquad_w]
        _ = (secondInvariant (dressedRankTwo g P ε b) : ℂ) := by exact_mod_cast hQ_eq
    · have hR_eq : (s ε) ^ 3 * q ε = thirdInvariant (dressedRankTwo g P ε b) := by
        dsimp only [q]; field_simp [hs_nz]
      have hprod_w : -(w₀ ε * (p ε + (w₀ ε) ^ 2)) = q ε := by linarith [hw_root]
      calc -((lamZero ε : ℂ) * lamPlus ε * lamMinus ε)
          = (s ε : ℂ) ^ 3 * (-(w₀ ε : ℂ) * (wp ε * wm ε)) := by
              dsimp only [lamZero, lamPlus, lamMinus]; push_cast; ring
        _ = (s ε : ℂ) ^ 3 * (-((w₀ ε * (p ε + (w₀ ε) ^ 2) : ℝ) : ℂ)) := by
              rw [hwp_wm]; push_cast; ring
        _ = (thirdInvariant (dressedRankTwo g P ε b) : ℂ) := by
              have hr : (s ε) ^ 3 * (-(w₀ ε * (p ε + (w₀ ε) ^ 2))) =
                  thirdInvariant (dressedRankTwo g P ε b) := by rw [hprod_w, hR_eq]
              exact_mod_cast hr
  have ht_sq_rpow : ∀ {ε : ℝ}, 0 < ε →
      (ε ^ ((1 : ℝ) / 3)) * (ε ^ ((1 : ℝ) / 3)) = ε ^ ((2 : ℝ) / 3) := fun {ε} hε ↦ by
    rw [← Real.rpow_add hε]; norm_num
  have hO_w0 : (fun ε ↦ w₀ ε - 1) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ ((1 : ℝ) / 3)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨M, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hε.1 _)]
    exact (hw₀_mem ε hε).1
  let ωp : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let ωm : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 3)
  let Cw : ℝ := (1 / 2 : ℝ) * M + 2 * KD / √3
  have hwp_diff_bd : ∀ ε ∈ Set.Ioo 0 δ₁, ‖wp ε - ωp‖ ≤ Cw * ε ^ ((1 : ℝ) / 3) := by
    intro ε hεδ₁
    have hεδ₀ : ε ∈ Set.Ioo 0 δ₀ := ⟨hεδ₁.1, lt_of_lt_of_le hεδ₁.2 (min_le_left _ _)⟩
    have hsplit : wp ε - ωp =
        ((-(1 / 2 : ℝ) * (w₀ ε - 1) : ℝ) : ℂ) +
          ((√(Dw ε) - √3 / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [wp, ωp]; rw [rte_omega_pos_eq]; push_cast; ring
    rw [hsplit]
    have htri := norm_add_le (((-(1 / 2 : ℝ) * (w₀ ε - 1) : ℝ) : ℂ))
      (((√(Dw ε) - √3 / 2 : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs] at htri
    have h1 := (hw₀_mem ε hεδ₀).1
    have h2 := (hDw_props ε hεδ₁).2.2
    dsimp only [Cw]
    linarith
  have hwm_conj_diff : ∀ ε : ℝ, wm ε - ωm = star (wp ε - ωp) := fun ε ↦ by
    dsimp only [wp, wm, ωp, ωm]
    rw [rte_omega_pos_eq, rte_omega_neg_eq]
    simp [Complex.ext_iff]
  have hO_wp : (fun ε ↦ wp ε - ωp) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ ((1 : ℝ) / 3)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨Cw, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hε
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hε.1 _)]
    exact hwp_diff_bd ε hε
  have hO_wm : (fun ε ↦ wm ε - ωm) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ ((1 : ℝ) / 3)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨Cw, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hε
    rw [hwm_conj_diff, norm_star, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hε.1 _)]
    exact hwp_diff_bd ε hε
  have hO_z0 : (fun ε ↦ lamZero ε - s ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ ((2 : ℝ) / 3)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨α * M, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    rw [show lamZero ε - s ε = s ε * (w₀ ε - 1) by dsimp only [lamZero]; ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hs_abs ε hε_pos,
      abs_of_pos (Real.rpow_pos_of_pos hε_pos _), ← ht_sq_rpow hε_pos]
    calc α * ε ^ ((1 : ℝ) / 3) * |w₀ ε - 1|
        ≤ α * ε ^ ((1 : ℝ) / 3) * (M * ε ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hw₀_mem ε hε).1 (by positivity)
      _ = α * M * (ε ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) := by ring
  have hO_zp : (fun ε ↦ lamPlus ε - (s ε : ℂ) * ωp) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ ((2 : ℝ) / 3)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨α * Cw, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    rw [show lamPlus ε - (s ε : ℂ) * ωp = (s ε : ℂ) * (wp ε - ωp) by dsimp only [lamPlus]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs ε hε_pos, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hε_pos _), ← ht_sq_rpow hε_pos]
    calc α * ε ^ ((1 : ℝ) / 3) * ‖wp ε - ωp‖
        ≤ α * ε ^ ((1 : ℝ) / 3) * (Cw * ε ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hwp_diff_bd ε hε) (by positivity)
      _ = α * Cw * (ε ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) := by ring
  have hO_zm : (fun ε ↦ lamMinus ε - (s ε : ℂ) * ωm) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ ((2 : ℝ) / 3)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨α * Cw, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    rw [show lamMinus ε - (s ε : ℂ) * ωm = (s ε : ℂ) * (wm ε - ωm) by dsimp only [lamMinus]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs ε hε_pos, hwm_conj_diff, norm_star,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hε_pos _), ← ht_sq_rpow hε_pos]
    calc α * ε ^ ((1 : ℝ) / 3) * ‖wp ε - ωp‖
        ≤ α * ε ^ ((1 : ℝ) / 3) * (Cw * ε ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hwp_diff_bd ε hε) (by positivity)
      _ = α * Cw * (ε ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) := by ring
  have hlim_z0 : Tendsto (fun ε ↦ lamZero ε / s ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine (rte_tendsto_of_sub_isBigO_rpow_one_third hO_w0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [lamZero]
    exact (mul_div_cancel_left₀ (w₀ ε) (hs_ne ε hε)).symm
  have hlim_wp : Tendsto (fun ε ↦ lamPlus ε / (s ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ωp) := by
    refine (rte_tendsto_of_sub_isBigO_rpow_one_third hO_wp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [lamPlus]
    have hs_c : (s ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_ne ε hε)
    exact (mul_div_cancel_left₀ (wp ε) hs_c).symm
  have hlim_wm : Tendsto (fun ε ↦ lamMinus ε / (s ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ωm) := by
    refine (rte_tendsto_of_sub_isBigO_rpow_one_third hO_wm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [lamMinus]
    have hs_c : (s ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_ne ε hε)
    exact (mul_div_cancel_left₀ (wm ε) hs_c).symm
  exact ⟨lamZero, lamPlus, lamMinus, hev_spec, hO_z0, hO_zp, hO_zm, hlim_z0, hlim_wp, hlim_wm,
    fun ε ↦ sum_sq_equilateralMultiset _⟩

/-! ### Normalised Invariant-Plane Trajectories and Active-Branch Dichotomy of `m` -/

private lemma rte_continuous_gradMagSq (g : ℝ) (P b : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (fun ε : ℝ ↦ gradMagSq (dressedRankTwo g P ε b)) := by
  have hterm (i j : Fin 3) : Continuous (fun ε : ℝ ↦ (g * P i j + ε * b i j) ^ 2) :=
    (continuous_const.add (continuous_id.mul continuous_const)).pow 2
  have heq : (fun ε : ℝ ↦ gradMagSq (dressedRankTwo g P ε b)) =
      fun ε : ℝ ↦
        ((g * P 0 0 + ε * b 0 0) ^ 2 + (g * P 0 1 + ε * b 0 1) ^ 2 +
          (g * P 0 2 + ε * b 0 2) ^ 2) +
        ((g * P 1 0 + ε * b 1 0) ^ 2 + (g * P 1 1 + ε * b 1 1) ^ 2 +
          (g * P 1 2 + ε * b 1 2) ^ 2) +
        ((g * P 2 0 + ε * b 2 0) ^ 2 + (g * P 2 1 + ε * b 2 1) ^ 2 +
          (g * P 2 2 + ε * b 2 2) ^ 2) := by
    ext ε; simp [gradMagSq_eq_sum_sq, Fin.sum_univ_three, dressedRankTwo_apply]
  rw [heq]
  exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
    (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
    (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))

private lemma rte_gradMagSq_dressedRankTwo_zero (g : ℝ) (P b : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMagSq (dressedRankTwo g P 0 b) = g ^ 2 * gradMagSq P := by
  rw [gradMagSq_eq_sum_sq, gradMagSq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dressedRankTwo_apply]; ring

private lemma rte_tendsto_gradMagSq_dressedRankTwo (g : ℝ) (P b : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun ε : ℝ ↦ gradMagSq (dressedRankTwo g P ε b)) (𝓝 0) (𝓝 (g ^ 2 * gradMagSq P)) := by
  simpa only [rte_gradMagSq_dressedRankTwo_zero] using
    (rte_continuous_gradMagSq g P b).tendsto 0

private lemma rte_tendsto_gradMag_pow_three_dressedRankTwo {g : ℝ} (hg : 0 ≤ g)
    (P b : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun ε : ℝ ↦ (gradMag (dressedRankTwo g P ε b)) ^ 3) (𝓝 0)
      (𝓝 (g ^ 3 * (gradMag P) ^ 3)) := by
  have hmag_eq : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, gradMag M = √(gradMagSq M) := fun M ↦ by
    rw [gradMagSq_eq_gradMag_sq, Real.sqrt_sq (gradMag_nonneg M)]
  have hlim_mag : Tendsto (fun ε : ℝ ↦ gradMag (dressedRankTwo g P ε b)) (𝓝 0)
      (𝓝 (g * gradMag P)) := by
    simp_rw [hmag_eq (dressedRankTwo g P _ b)]
    have h := (Real.continuous_sqrt.tendsto (g ^ 2 * gradMagSq P)).comp
      (rte_tendsto_gradMagSq_dressedRankTwo g P b)
    rwa [Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg, ← hmag_eq P] at h
  simpa only [mul_pow] using hlim_mag.pow 3

private lemma rte_neg_of_div_neg {a b : ℝ} (hdiv : a / b < 0) (hb : 0 < b) : a < 0 := by
  by_contra hge
  linarith [div_nonneg (not_lt.mp hge) hb.le]

/-- Normalised second-invariant trajectory of `dressedRankTwo`: for `0 < g`, `IsPureShear P`, and
`P ≠ 0`, `\hat{q}(g P + \varepsilon b) / \varepsilon \to -\mathrm{tr}(P b) / (g \, \|P\|^2)` as
`\varepsilon \to 0^+`. -/
theorem tendsto_normSecondInvariant_dressedRankTwo_div {g : ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g) (hP : IsPureShear P) (hP_ne : P ≠ 0) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun ε : ℝ ↦ normSecondInvariant (dressedRankTwo g P ε b) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (-(P * b).trace / (g * gradMagSq P))) := by
  have ha2_pos : 0 < gradMagSq P := gradMagSq_pos_iff.mpr hP_ne
  have hnum : Tendsto (fun ε : ℝ ↦ -g * (P * b).trace - (1 / 2 : ℝ) * ε * (b ^ 2).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (-g * (P * b).trace)) := by
    have hc : Continuous (fun ε : ℝ ↦ -g * (P * b).trace - (1 / 2 : ℝ) * ε * (b ^ 2).trace) :=
      continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ε : ℝ ↦ gradMagSq (dressedRankTwo g P ε b)) (𝓝[>] (0 : ℝ))
      (𝓝 (g ^ 2 * gradMagSq P)) :=
    (rte_tendsto_gradMagSq_dressedRankTwo g P b).mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div hden (mul_pos (sq_pos_of_ne_zero hg.ne') ha2_pos).ne'
  have hval : (-g * (P * b).trace) / (g ^ 2 * gradMagSq P) =
      -(P * b).trace / (g * gradMagSq P) := by
    field_simp [hg.ne', ha2_pos.ne']
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply]
  rw [normSecondInvariant_def, secondInvariant_dressedRankTwo hP]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp

/-- Normalised third-invariant trajectory of `dressedRankTwo`: for `0 < g`, `IsPureShear P`, and
`P ≠ 0`, `\hat{r}(g P + \varepsilon b) / \varepsilon \to -\mathrm{tr}(P^2 b) / (g \, \|P\|^3)` as
`\varepsilon \to 0^+`, showing `|\hat{q}|` and `|\hat{r}|` are both of order `\varepsilon / g`. -/
theorem tendsto_normThirdInvariant_dressedRankTwo_div {g : ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g) (hP : IsPureShear P) (hP_ne : P ≠ 0) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun ε : ℝ ↦ normThirdInvariant (dressedRankTwo g P ε b) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (-(P ^ 2 * b).trace / (g * (gradMag P) ^ 3))) := by
  have ha_pos : 0 < gradMag P := gradMag_pos_iff.mpr hP_ne
  have hnum : Tendsto (fun ε : ℝ ↦
      -g ^ 2 * (P ^ 2 * b).trace - g * ε * (b.adjugate * P).trace - ε ^ 2 * b.det)
      (𝓝[>] (0 : ℝ)) (𝓝 (-g ^ 2 * (P ^ 2 * b).trace)) := by
    have hc : Continuous (fun ε : ℝ ↦
        -g ^ 2 * (P ^ 2 * b).trace - g * ε * (b.adjugate * P).trace - ε ^ 2 * b.det) :=
      (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).sub
        ((continuous_id.pow 2).mul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ε : ℝ ↦ (gradMag (dressedRankTwo g P ε b)) ^ 3) (𝓝[>] (0 : ℝ))
      (𝓝 (g ^ 3 * (gradMag P) ^ 3)) :=
    (rte_tendsto_gradMag_pow_three_dressedRankTwo hg.le P b).mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div hden (mul_pos (pow_pos hg 3) (pow_pos ha_pos 3)).ne'
  have hval : (-g ^ 2 * (P ^ 2 * b).trace) / (g ^ 3 * (gradMag P) ^ 3) =
      -(P ^ 2 * b).trace / (g * (gradMag P) ^ 3) := by
    field_simp [hg.ne', ha_pos.ne']
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply]
  rw [normThirdInvariant_def, thirdInvariant_dressedRankTwo hP]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp

/-- Normalised second-invariant trajectory of `dressedSheet`: for `0 < g`, unit `t, n`, and
`t ⟂ n`, `\hat{q}(g t \otimes n + \varepsilon b) / \varepsilon \to -n_i b_{ij} t_j / g` as
`\varepsilon \to 0^+`. -/
theorem tendsto_normSecondInvariant_dressedSheet_div {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (b : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun ε : ℝ ↦ normSecondInvariant (dressedSheet g t n ε b) / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (-sheetGate t n b / g)) := by
  have hmag : gradMagSq (planeShearLayer 1 t n) = 1 := by
    simpa using gradMagSq_planeShearLayer 1 ht hn
  have hP₀_ne : planeShearLayer 1 t n ≠ 0 := gradMagSq_pos_iff.mp (by rw [hmag]; positivity)
  have hlim := tendsto_normSecondInvariant_dressedRankTwo_div hg
    (isPureShear_planeShearLayer_of_ortho 1 htn) hP₀_ne b
  simpa only [← dressedSheet_eq_dressedRankTwo, ← sheetGate_eq_trace, hmag, mul_one] using hlim

/-- Swirl-side trajectory of `dressedSheet`: when `sheetGate t n b < 0`, a dressed rank-one sheet
leaves the origin upward into `\hat{q} > 0` for small `\varepsilon > 0`. -/
theorem eventually_normSecondInvariant_dressedSheet_pos_of_sheetGate_neg {g : ℝ}
    {t n : EuclideanSpace ℝ (Fin 3)} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hgate : sheetGate t n b < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < normSecondInvariant (dressedSheet g t n ε b) := by
  have hlim_pos : 0 < -sheetGate t n b / g := div_pos (neg_pos.mpr hgate) hg
  have hev := (tendsto_normSecondInvariant_dressedSheet_div hg ht hn htn b).eventually
    (Ioi_mem_nhds hlim_pos)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε_div (hε : 0 < ε)
  exact (div_pos_iff_of_pos_right hε).mp hε_div

/-- Strain-side trajectory of `dressedSheet`: when `0 < sheetGate t n b`, a dressed rank-one sheet
leaves the origin downward into `\hat{q} < 0` for small `\varepsilon > 0`. -/
theorem eventually_normSecondInvariant_dressedSheet_neg_of_sheetGate_pos {g : ℝ}
    {t n : EuclideanSpace ℝ (Fin 3)} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hgate : 0 < sheetGate t n b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), normSecondInvariant (dressedSheet g t n ε b) < 0 := by
  have hlim_neg : -sheetGate t n b / g < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hgate) hg
  have hev := (tendsto_normSecondInvariant_dressedSheet_div hg ht hn htn b).eventually
    (Iio_mem_nhds hlim_neg)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε_div (hε : 0 < ε)
  exact rte_neg_of_div_neg hε_div hε

/-- Quadratic normalised third-invariant limit for `dressedSheet`: for `0 < g` and unit `t, n`,
`\hat{r}(g t \otimes n + \varepsilon b) / \varepsilon^2 \to -\mathrm{tr}(\mathrm{adj}(b)(t \otimes
n)) / g^2` as `\varepsilon \to 0^+`. -/
theorem tendsto_normThirdInvariant_dressedSheet_div_sq {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun ε : ℝ ↦ normThirdInvariant (dressedSheet g t n ε b) / ε ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (-(b.adjugate * planeShearLayer 1 t n).trace / g ^ 2)) := by
  let P₀ := planeShearLayer 1 t n
  have hmag : gradMag P₀ = 1 := by simpa [P₀] using gradMag_planeShearLayer 1 ht hn
  have hnum : Tendsto (fun ε : ℝ ↦ -g * (b.adjugate * P₀).trace - ε * b.det) (𝓝[>] (0 : ℝ))
      (𝓝 (-g * (b.adjugate * P₀).trace)) := by
    have hc : Continuous (fun ε : ℝ ↦ -g * (b.adjugate * P₀).trace - ε * b.det) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ε : ℝ ↦ (gradMag (dressedSheet g t n ε b)) ^ 3) (𝓝[>] (0 : ℝ))
      (𝓝 (g ^ 3)) := by
    have h := (rte_tendsto_gradMag_pow_three_dressedRankTwo hg.le P₀ b).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hmag, one_pow, mul_one] at h
    simpa only [P₀, ← dressedSheet_eq_dressedRankTwo] using h
  have hdiv := hnum.div hden (pow_pos hg 3).ne'
  have hval : (-g * (b.adjugate * P₀).trace) / g ^ 3 = -(b.adjugate * P₀).trace / g ^ 2 := by
    field_simp [hg.ne']
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply, P₀]
  rw [normThirdInvariant_def, thirdInvariant_dressedSheet]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp

/-- For `0 < g` and unit `t, n`, the normalised third invariant of a dressed rank-one sheet
satisfies `\hat{r} = O(\varepsilon^2)` as `\varepsilon \to 0^+`. -/
theorem normThirdInvariant_dressedSheet_isBigO_sq {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (b : Matrix (Fin 3) (Fin 3) ℝ) :
    (fun ε : ℝ ↦ normThirdInvariant (dressedSheet g t n ε b)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hlim := tendsto_normThirdInvariant_dressedSheet_div_sq hg ht hn b
  have hO_one : (fun ε : ℝ ↦ normThirdInvariant (dressedSheet g t n ε b) / ε ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := hlim.isBigO_one ℝ
  refine ((hO_one.mul (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _)).congr' ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_mul_cancel₀ _ (pow_pos hε 2).ne'
  · exact Eventually.of_forall fun ε ↦ one_mul (ε ^ 2)

/-- Tangential `\hat{q}`-axis exit of a dressed rank-one sheet: when `sheetGate t n b ≠ 0`,
`\hat{r} / \hat{q} \to 0` as `\varepsilon \to 0^+`. -/
theorem tendsto_normThirdInvariant_div_normSecondInvariant_dressedSheet {g : ℝ}
    {t n : EuclideanSpace ℝ (Fin 3)} {b : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hgate : sheetGate t n b ≠ 0) :
    Tendsto (fun ε : ℝ ↦
        normThirdInvariant (dressedSheet g t n ε b) /
          normSecondInvariant (dressedSheet g t n ε b))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnum : Tendsto (fun ε : ℝ ↦ normThirdInvariant (dressedSheet g t n ε b) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := (tendsto_normThirdInvariant_dressedSheet_div_sq hg ht hn b).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [id]
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  have hden := tendsto_normSecondInvariant_dressedSheet_div hg ht hn htn b
  have hden_ne : -sheetGate t n b / g ≠ 0 := div_ne_zero (neg_ne_zero.mpr hgate) hg.ne'
  have hdiv := hnum.div hden hden_ne
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hε.ne' _ _

/-- Active `\hat{q}`-branch of `m` for a dressed rank-one sheet: when `sheetGate t n b ≠ 0`,
eventually `(2 |\hat{r}|)^{2/3} < 2 |\hat{q}|` and `invariantMetric = 2 |\hat{q}|`. -/
theorem dressedSheet_activeBranch_normSecondInvariant {g : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : ⟪t, n⟫_ℝ = 0) (hgate : sheetGate t n b ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (2 * |normThirdInvariant (dressedSheet g t n ε b)|) ^ ((2 : ℝ) / 3) <
        2 * |normSecondInvariant (dressedSheet g t n ε b)| ∧
      invariantMetric (dressedSheet g t n ε b) =
        2 * |normSecondInvariant (dressedSheet g t n ε b)| := by
  let S (ε : ℝ) := dressedSheet g t n ε b
  let Lq : ℝ := 2 * |-sheetGate t n b / g|
  let Lr2 : ℝ := 2 * |-(b.adjugate * planeShearLayer 1 t n).trace / g ^ 2|
  have hLq_pos : 0 < Lq := mul_pos two_pos
    (abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hgate) hg.ne'))
  have hq_lim : Tendsto (fun ε : ℝ ↦ 2 * |normSecondInvariant (S ε)| / ε) (𝓝[>] (0 : ℝ))
      (𝓝 Lq) := by
    have h := (continuous_abs.tendsto _).comp
      (tendsto_normSecondInvariant_dressedSheet_div hg ht hn htn b)
    have h2 := h.const_mul 2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_def, S]
    rw [abs_div, abs_of_pos hε]; ring
  have hr_lim : Tendsto (fun ε : ℝ ↦ (2 * |normThirdInvariant (S ε)|) ^ ((2 : ℝ) / 3) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ((continuous_abs.tendsto _).comp
      (tendsto_normThirdInvariant_dressedSheet_div_sq hg ht hn b)).const_mul 2
    have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3)) Lr2 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    have h2 := (hcont_rpow.tendsto.comp h1).mul
      (rte_tendsto_rpow_pos_nhdsGT_zero (p := (1 : ℝ) / 3) (by norm_num))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_def, S]
    have hε2_rpow : (ε ^ 2) ^ ((2 : ℝ) / 3) = ε * ε ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
        show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add hε,
        Real.rpow_one]
    rw [abs_div, abs_of_pos (pow_pos hε 2), ← mul_div_assoc, Real.div_rpow (by positivity)
      (pow_pos hε 2).le, hε2_rpow]
    have hε_ne : ε ≠ 0 := hε.ne'
    have ht_ne : ε ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    field_simp
  have hev := hr_lim.eventually_lt hq_lim hLq_pos
  filter_upwards [hev, self_mem_nhdsWithin] with ε hlt_div (hε : 0 < ε)
  have hlt : (2 * |normThirdInvariant (S ε)|) ^ ((2 : ℝ) / 3) <
      2 * |normSecondInvariant (S ε)| := (div_lt_div_iff_of_pos_right hε).mp hlt_div
  exact ⟨hlt, by rw [invariantMetric_def, max_eq_left hlt.le]⟩

/-- Four-quadrant realisation in the normalised `(\hat{r}, \hat{q})` plane: for
`equalRankTwoShear 1` and `0 < g`, every sign pair `(signQ, signR : Bool)` is realized for small
`\varepsilon > 0` by an explicit unit-norm trace-free residual `b`. -/
theorem exists_dressedRankTwo_all_quadrants {g : ℝ} (hg : 0 < g) (signQ signR : Bool) :
    ∃ b : Matrix (Fin 3) (Fin 3) ℝ,
      ‖b‖ = 1 ∧ b.trace = 0 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (if signQ then 0 < normSecondInvariant (dressedRankTwo g (equalRankTwoShear 1) ε b)
          else normSecondInvariant (dressedRankTwo g (equalRankTwoShear 1) ε b) < 0) ∧
        (if signR then 0 < normThirdInvariant (dressedRankTwo g (equalRankTwoShear 1) ε b)
          else normThirdInvariant (dressedRankTwo g (equalRankTwoShear 1) ε b) < 0) := by
  let αq : ℝ := if signQ then -(1 / √2) else 1 / √2
  let αr : ℝ := if signR then -(1 / √2) else 1 / √2
  let b : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![αq, 0, 0], ![αr, 0, 0]]
  have hαq_sq : αq ^ 2 = 1 / 2 := by
    dsimp only [αq]; split_ifs
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    · rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have hαr_sq : αr ^ 2 = 1 / 2 := by
    dsimp only [αr]; split_ifs
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    · rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have hb_norm : ‖b‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp ?_
    rw [one_pow, ← gradMagSq_def, gradMagSq_eq_sum_sq]
    simp only [b, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linarith
  have hb_tr : b.trace = 0 := by simp [b, Matrix.trace, Fin.sum_univ_three]
  let P := equalRankTwoShear 1
  have hP_ps : IsPureShear P := isPureShear_equalRankTwoShear 1
  have hP_ne : P ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [P] using congrFun (congrFun h0 0) 1)
  have ha2_pos : 0 < gradMagSq P := gradMagSq_pos_iff.mpr hP_ne
  have ha_pos : 0 < gradMag P := gradMag_pos_iff.mpr hP_ne
  have hPb : (P * b).trace = αq := by
    rw [show P = equalRankTwoShear 1 from rfl, trace_equalRankTwoShear_one_mul]
    simp [b]
  have hP2b : (P ^ 2 * b).trace = αr := by
    rw [show P = equalRankTwoShear 1 from rfl, trace_equalRankTwoShear_one_sq_mul]
    simp [b]
  have hlim_q := tendsto_normSecondInvariant_dressedRankTwo_div hg hP_ps hP_ne b
  have hlim_r := tendsto_normThirdInvariant_dressedRankTwo_div hg hP_ps hP_ne b
  rw [hPb] at hlim_q
  rw [hP2b] at hlim_r
  have hs2_pos : 0 < 1 / √2 := div_pos one_pos (Real.sqrt_pos.mpr two_pos)
  have hev_q : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      if signQ then 0 < normSecondInvariant (dressedRankTwo g P ε b)
      else normSecondInvariant (dressedRankTwo g P ε b) < 0 := by
    cases signQ
    · dsimp only [αq, Bool.false_eq_true, ↓reduceIte] at hlim_q ⊢
      have hl : -(1 / √2) / (g * gradMagSq P) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hs2_pos) (mul_pos hg ha2_pos)
      filter_upwards [hlim_q.eventually (Iio_mem_nhds hl), self_mem_nhdsWithin] with ε hdiv
        (hε : 0 < ε)
      exact rte_neg_of_div_neg hdiv hε
    · dsimp only [αq, ↓reduceIte] at hlim_q ⊢
      have hl : 0 < - -(1 / √2) / (g * gradMagSq P) := by
        rw [neg_neg]; exact div_pos hs2_pos (mul_pos hg ha2_pos)
      filter_upwards [hlim_q.eventually (Ioi_mem_nhds hl), self_mem_nhdsWithin] with ε hdiv
        (hε : 0 < ε)
      exact (div_pos_iff_of_pos_right hε).mp hdiv
  have hev_r : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      if signR then 0 < normThirdInvariant (dressedRankTwo g P ε b)
      else normThirdInvariant (dressedRankTwo g P ε b) < 0 := by
    cases signR
    · dsimp only [αr, Bool.false_eq_true, ↓reduceIte] at hlim_r ⊢
      have hl : -(1 / √2) / (g * (gradMag P) ^ 3) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hs2_pos) (mul_pos hg (pow_pos ha_pos 3))
      filter_upwards [hlim_r.eventually (Iio_mem_nhds hl), self_mem_nhdsWithin] with ε hdiv
        (hε : 0 < ε)
      exact rte_neg_of_div_neg hdiv hε
    · dsimp only [αr, ↓reduceIte] at hlim_r ⊢
      have hl : 0 < - -(1 / √2) / (g * (gradMag P) ^ 3) := by
        rw [neg_neg]; exact div_pos hs2_pos (mul_pos hg (pow_pos ha_pos 3))
      filter_upwards [hlim_r.eventually (Ioi_mem_nhds hl), self_mem_nhdsWithin] with ε hdiv
        (hε : 0 < ε)
      exact (div_pos_iff_of_pos_right hε).mp hdiv
  refine ⟨b, hb_norm, hb_tr, ?_⟩
  filter_upwards [hev_q, hev_r] with ε hq hr
  exact ⟨hq, hr⟩

/-- Active `\hat{r}`-branch of `m` for a dressed rank-two nilpotent: when `0 < g`, `IsPureShear P`,
and `(P ^ 2 * b).trace ≠ 0`, eventually `2 |\hat{q}| < (2 |\hat{r}|)^{2/3}` and
`invariantMetric = (2 |\hat{r}|)^{2/3}`. -/
theorem dressedRankTwo_activeBranch_normThirdInvariant {g : ℝ}
    {P b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (hP : IsPureShear P)
    (hc₂ : (P ^ 2 * b).trace ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 * |normSecondInvariant (dressedRankTwo g P ε b)| <
        (2 * |normThirdInvariant (dressedRankTwo g P ε b)|) ^ ((2 : ℝ) / 3) ∧
      invariantMetric (dressedRankTwo g P ε b) =
        (2 * |normThirdInvariant (dressedRankTwo g P ε b)|) ^ ((2 : ℝ) / 3) := by
  have hP_ne : P ≠ 0 := fun h0 ↦ hc₂ (by simp [h0])
  have ha_pos : 0 < gradMag P := gradMag_pos_iff.mpr hP_ne
  let A (ε : ℝ) := dressedRankTwo g P ε b
  let Lr : ℝ := 2 * |-(P ^ 2 * b).trace / (g * (gradMag P) ^ 3)|
  have hLr_pos : 0 < Lr := mul_pos two_pos
    (abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hc₂) (mul_pos hg (pow_pos ha_pos 3)).ne'))
  have hLr_rpow_pos : 0 < Lr ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hLr_pos _
  have hr_lim : Tendsto (fun ε : ℝ ↦
      (2 * |normThirdInvariant (A ε)|) ^ ((2 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3))
      (𝓝[>] (0 : ℝ)) (𝓝 (Lr ^ ((2 : ℝ) / 3))) := by
    have h1 := ((continuous_abs.tendsto _).comp
      (tendsto_normThirdInvariant_dressedRankTwo_div hg hP hP_ne b)).const_mul 2
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3)) Lr :=
      continuousAt_id.rpow_const (Or.inl hLr_pos.ne')
    refine (hcont.tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_def, A]
    rw [abs_div, abs_of_pos hε, ← mul_div_assoc, Real.div_rpow (by positivity) hε.le]
  have hq_lim : Tendsto (fun ε : ℝ ↦
      2 * |normSecondInvariant (A ε)| / ε ^ ((2 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ((continuous_abs.tendsto _).comp
      (tendsto_normSecondInvariant_dressedRankTwo_div hg hP hP_ne b)).const_mul 2
    have h2 := h1.mul (rte_tendsto_rpow_pos_nhdsGT_zero (p := (1 : ℝ) / 3) (by norm_num))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_def, A]
    have hε_split : ε = ε ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hε]; norm_num
    rw [abs_div, abs_of_pos hε]
    calc 2 * (|normSecondInvariant (dressedRankTwo g P ε b)| / ε) * ε ^ ((1 : ℝ) / 3)
        = (2 * |normSecondInvariant (dressedRankTwo g P ε b)|) * ε ^ ((1 : ℝ) / 3) /
            (ε ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) := by
            conv_rhs => rw [← hε_split]
            ring
      _ = 2 * |normSecondInvariant (dressedRankTwo g P ε b)| / ε ^ ((2 : ℝ) / 3) :=
            mul_div_mul_right _ _ (Real.rpow_pos_of_pos hε _).ne'
  have hev := hq_lim.eventually_lt hr_lim hLr_rpow_pos
  filter_upwards [hev, self_mem_nhdsWithin] with ε hlt_div (hε : 0 < ε)
  have hlt : 2 * |normSecondInvariant (A ε)| <
      (2 * |normThirdInvariant (A ε)|) ^ ((2 : ℝ) / 3) :=
    (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos hε _)).mp hlt_div
  exact ⟨hlt, by rw [invariantMetric_def, max_eq_right hlt.le]⟩

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-degenerate rank-two witness: `equalRankTwoShear 1` with an explicit unit-norm trace-free
residual `b` simultaneously satisfies `P.rank = 2`, `P.adjugate ≠ 0`, `b.trace = 0`,
`(P * b).trace ≠ 0`, and `(P ^ 2 * b).trace ≠ 0`, activating the cube-root `120°` escape and the
`\hat{r}`-branch of `invariantMetric`. -/
theorem exists_dressedRankTwo_escape_and_activeBranch_witness :
    ∃ (P b : Matrix (Fin 3) (Fin 3) ℝ),
      IsPureShear P ∧ P.rank = 2 ∧ P.adjugate ≠ 0 ∧
      ‖b‖ = 1 ∧ b.trace = 0 ∧ (P * b).trace ≠ 0 ∧ (P ^ 2 * b).trace ≠ 0 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        invariantMetric (dressedRankTwo 1 P ε b) =
          (2 * |normThirdInvariant (dressedRankTwo 1 P ε b)|) ^ ((2 : ℝ) / 3) := by
  let P := equalRankTwoShear 1
  let b : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![1 / √2, 0, 0], ![1 / √2, 0, 0]]
  have hP : IsPureShear P := isPureShear_equalRankTwoShear 1
  have hrk : P.rank = 2 := rank_equalRankTwoShear one_ne_zero
  have hadj : P.adjugate ≠ 0 := (adjugate_ne_zero_iff_rank_eq_two_of_isPureShear hP).mpr hrk
  have hb_norm : ‖b‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp ?_
    rw [one_pow, ← gradMagSq_def, gradMagSq_eq_sum_sq]
    simp only [b, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    have hs : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    linarith
  have hb_tr : b.trace = 0 := by simp [b, Matrix.trace, Fin.sum_univ_three]
  have hPb : (P * b).trace ≠ 0 := by
    rw [show P = equalRankTwoShear 1 from rfl, trace_equalRankTwoShear_one_mul]
    simp [b]
  have hP2b : (P ^ 2 * b).trace ≠ 0 := by
    rw [show P = equalRankTwoShear 1 from rfl, trace_equalRankTwoShear_one_sq_mul]
    simp [b]
  refine ⟨P, b, hP, hrk, hadj, hb_norm, hb_tr, hPb, hP2b, ?_⟩
  filter_upwards [dressedRankTwo_activeBranch_normThirdInvariant zero_lt_one hP hP2b] with ε hε
  exact hε.2

end Papers.arxiv_2609_32543
