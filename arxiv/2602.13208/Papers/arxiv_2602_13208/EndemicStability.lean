module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.StabilityAnalysis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Endemic Equilibrium Existence, Obstruction, and Local Stability Analysis

Formalizes the endemic equilibrium existence, rodent-threshold obstruction, benchmark parameter
evaluation, endemic Jacobian block factorizations, Routh–Hurwitz stability, unconditional $5 \times
5$ human-block Hurwitz stability, and nonlinear ABC local asymptotic stability of Section 5 under
standard Lean axioms (human-only boundary endemic stability lives in `HumanOnlyEndemic.lean` and
the Section 5.3 eigenvalue and quadratic-coefficient counterexamples live in
`EndemicCounterexamples.lean`):

1. **Rodent endemic obstruction and existence**: proves
   `not_exists_rodent_endemic_of_R0Rodent_le_one` (no nonnegative state with $I_{r*} > 0$ can be a
   rodent equilibrium when $R_{0,r} \le 1$), shows that the benchmark parameters `section7Rates` at
   $\alpha = 9/10$ and $u = 0$ satisfy $R_0 > 1$ yet $R_{0,r} < 1$ (so no positive endemic
   equilibrium with $I_{r*} > 0$ exists there), and proves `exists_positive_endemic_equilibrium`
   whenever $R_{0,r} > 1$ and $u \ge 0$.
2. **Endemic Jacobian block factorizations and unconditional local stability**: defines the exact
   human and rodent endemic blocks (`humanBlockEndemic`, `rodentBlockEndemic`,
   `humanReducedBlockEndemic`) and the literal printed endemic Jacobian (`jacobianEndemicLiteral`),
   proves their characteristic-polynomial factorizations, proves unconditional Hurwitz stability of
   the $3 \times 3$ rodent block via Routh–Hurwitz and of the full $5 \times 5$ human block for
   all nonnegative controls $u \ge 0$ (`isHurwitzStable_humanBlockEndemic_of_equilibrium`), and
   deduces unconditional nonlinear `IsLocallyAsymptoticallyStableABC` stability at every interior
   endemic equilibrium (`exists_endemic_locallyAsymptoticallyStable`).

## Main declarations

- `Papers.«arxiv-2602.13208».not_exists_rodent_endemic_of_R0Rodent_le_one`,
  `Papers.«arxiv-2602.13208».section7Rates_R0_gt_one_and_R0Rodent_lt_one`,
  `Papers.«arxiv-2602.13208».section7Rates_no_positive_rodent_endemic`:
  rodent-cycle threshold obstruction and benchmark parameter evaluation.
- `Papers.«arxiv-2602.13208».rodentEndemicForce`,
  `Papers.«arxiv-2602.13208».exists_positive_endemic_equilibrium`:
  existence of a strictly positive endemic equilibrium whenever $R_{0,r} > 1$.
- `Papers.«arxiv-2602.13208».humanBlockEndemic`, `Papers.«arxiv-2602.13208».rodentBlockEndemic`,
  `Papers.«arxiv-2602.13208».humanReducedBlockEndemic`,
  `Papers.«arxiv-2602.13208».jacobianEndemicLiteral`,
  `Papers.«arxiv-2602.13208».charpoly_jacobianEndemic`,
  `Papers.«arxiv-2602.13208».charpoly_humanBlockEndemic_of_u0_zero`:
  endemic Jacobian blocks and characteristic-polynomial factorizations.
- `Papers.«arxiv-2602.13208».isHurwitzStable_rodentBlockEndemic_of_equilibrium`,
  `Papers.«arxiv-2602.13208».isHurwitzStable_humanBlockEndemic_of_equilibrium`,
  `Papers.«arxiv-2602.13208».isHurwitzStable_jacobianEndemic_of_equilibrium`,
  `Papers.«arxiv-2602.13208».endemic_locallyAsymptoticallyStable_of_equilibrium`,
  `Papers.«arxiv-2602.13208».exists_endemic_locallyAsymptoticallyStable`:
  unconditional rodent-block and $5 \times 5$ human-block Hurwitz stability and nonlinear ABC local
  asymptotic stability at $E_*$.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 5.1 (`\label{eq29}`, lines 1160–1206): endemic equilibrium $E_*$ with $I_h \ne 0$,
    $I_r \ne 0$.
  - Section 5.3 (Theorem 7, lines 1366–1438): endemic Jacobian $J_{E_*}$, claimed eigenvalues
    $\chi_1, \dots, \chi_6$, quadratic $\chi^2 + C \chi + D = 0$, and local stability at $E_*$.
  - Section 7 (lines 1790–1794): numerical simulation parameter set `section7Rates`.

## Formalization notes

- Section 5.3 (Theorem 7, lines 1366–1438): "$R_0 > 1 \implies E_*$ locally asymptotically
  stable" omits $R_{0,r} > 1$ (which fails at `section7Rates` with $\alpha = 0.90$, where
  $R_0 > 1 > R_{0,r}$; see `section7Rates_no_positive_rodent_endemic` and the human-only boundary
  equilibrium `section7Rates_human_only_endemic_stable` in `HumanOnlyEndemic.lean`), the printed
  Jacobian $J_{E_*}$ (lines 1374–1392) omits $1/N_h$ and $1/N_r$ quotient derivatives, and the
  claimed eigenvalues $\chi_1,\dots,\chi_6$ and quadratic coefficients $C, D$ (lines 1401–1429)
  neither factor $\det(\lambda I - J_{E_*})$ nor satisfy $D > 0$; see
  `EndemicCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Polynomial Set
open scoped NNReal Topology

/-! ### Private Algebraic and Block-Matrix Helpers -/

private lemma charpoly_of_bottomLeft_zero {m n : ℕ}
    (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (h0 : ∀ (i : Fin n) (j : Fin m), M (Fin.natAdd m i) (Fin.castAdd n j) = 0) :
    M.charpoly =
      (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)).charpoly *
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)).charpoly := by
  have hblk : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl))
        (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inr))
        0 (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [h0]
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm M]
  change (M.submatrix finSumFinEquiv finSumFinEquiv).charpoly = _
  rw [hblk, Matrix.charpoly_fromBlocks_zero₂₁]

private lemma charpoly_of_topRight_zero {m n : ℕ}
    (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (h0 : ∀ (i : Fin m) (j : Fin n), M (Fin.castAdd n i) (Fin.natAdd m j) = 0) :
    M.charpoly =
      (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)).charpoly *
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)).charpoly := by
  have hblk : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)) 0
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inl))
        (M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [h0]
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm M]
  change (M.submatrix finSumFinEquiv finSumFinEquiv).charpoly = _
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma charpoly_fin_one_eq (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.charpoly = X - C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one]; simp [Matrix.charmatrix]

private lemma charpoly_mul_right_inv {n : ℕ} (P H Q : Matrix (Fin n) (Fin n) ℝ)
    (hQP : Q * P = 1) : (P * H * Q).charpoly = H.charpoly := by
  rw [Matrix.charpoly_mul_comm (P * H) Q, ← Matrix.mul_assoc Q P H, hQP, Matrix.one_mul]

private lemma isHurwitzStable_mul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (P Q : ℝ[X]) (hchar : M.charpoly = P * Q) :
    M.IsHurwitzStable ↔
      (∀ z : ℂ, aeval z P = 0 → z.re < 0) ∧ (∀ z : ℂ, aeval z Q = 0 → z.re < 0) := by
  rw [Matrix.isHurwitzStable_iff]
  simp only [hchar, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hP, hQ⟩ z hz ↦ hz.elim (hP z) (hQ z)⟩

private lemma isLocallyAsymptoticallyStableABC_of_AB {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {xStar : EuclideanSpace ℝ (Fin 8)}
    (h : MeasureTheory.IsLocallyAsymptoticallyStableAB α B F xStar) :
    IsLocallyAsymptoticallyStableABC α B F xStar := by
  have heq : ∀ x₀ x,
      MeasureTheory.IsABVolterraGlobalSolution α B F x₀ x ↔
        IsGlobalABVolterraSolution α B F x₀ x := fun x₀ x ↦ by
    rw [MeasureTheory.isABVolterraGlobalSolution_iff, isGlobalABVolterraSolution_iff]
  rw [MeasureTheory.isLocallyAsymptoticallyStableAB_iff] at h
  rw [isLocallyAsymptoticallyStableABC_iff]
  simpa only [heq] using h

private lemma rpow_nine_tenths_lt {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (h : x ^ 9 < q ^ 10) :
    x ^ (9 / 10 : ℝ) < q := by
  have h1 : (x ^ (9 / 10 : ℝ)) ^ (10 : ℕ) < q ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (9 / 10 : ℝ)) 10, ← Real.rpow_mul hx.le]; norm_num; exact h
  exact lt_of_pow_lt_pow_left₀ 10 hq.le h1

private lemma rpow_nine_tenths_gt {x q : ℝ} (hx : 0 < x) (h : q ^ 10 < x ^ 9) :
    q < x ^ (9 / 10 : ℝ) := by
  have h1 : q ^ (10 : ℕ) < (x ^ (9 / 10 : ℝ)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (9 / 10 : ℝ)) 10, ← Real.rpow_mul hx.le]; norm_num; exact h
  exact lt_of_pow_lt_pow_left₀ 10 (Real.rpow_nonneg hx.le _) h1

/-! ### Part 1: Rodent Threshold Obstruction, Benchmark Parameters, and Endemic Existence -/

/-- Whenever $R_{0,r} \le 1$ and rates are positive, no state $x \in \Omega$ with $I_r(x) > 0$
can satisfy the rodent equilibrium equations, hence no positive endemic equilibrium with
$I_{r*} > 0$ exists. -/
theorem not_exists_rodent_endemic_of_R0Rodent_le_one {p : MonkeypoxRates}
    (hp : p.IsPositive) (α : ℝ) (u : Fin 3 → ℝ) (hR0r : R0Rodent p α ≤ 1)
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion) (hir : 0 < ir x) :
    (er (controlledDrift p α u x) ≠ 0 ∨ ir (controlledDrift p α u x) ≠ 0) ∧
      controlledDrift p α u x ≠ 0 := by
  have hrod : er (controlledDrift p α u x) ≠ 0 ∨ ir (controlledDrift p α u x) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨her0, hir0⟩
    rw [mem_nonnegRegion_iff, mem_rodentNonnegRegion_iff] at hx
    rcases hx with ⟨_, hsr, her, _⟩
    have hNr_pos : 0 < totalRodent x := by rw [totalRodent_apply]; linarith
    have hs_lt_one : sr x / totalRodent x < 1 :=
      (div_lt_one hNr_pos).mpr (by rw [totalRodent_apply]; linarith)
    rw [ir_controlledDrift, ← k5_apply] at hir0
    rw [er_controlledDrift, ← k4_apply] at her0
    have h1 : p.α3 ^ α * er x = k5 p α * ir x := sub_eq_zero.mp hir0
    have h2 : p.β3 ^ α * sr x * ir x / totalRodent x = k4 p α * er x := sub_eq_zero.mp her0
    have hprod : p.α3 ^ α * p.β3 ^ α * (sr x / totalRodent x) * ir x =
        k4 p α * k5 p α * ir x := by
      calc p.α3 ^ α * p.β3 ^ α * (sr x / totalRodent x) * ir x
          = p.α3 ^ α * (p.β3 ^ α * sr x * ir x / totalRodent x) := by ring
        _ = p.α3 ^ α * (k4 p α * er x) := by rw [h2]
        _ = k4 p α * (p.α3 ^ α * er x) := by ring
        _ = k4 p α * (k5 p α * ir x) := by rw [h1]
        _ = k4 p α * k5 p α * ir x := by ring
    have hrel : p.α3 ^ α * p.β3 ^ α * (sr x / totalRodent x) = k4 p α * k5 p α :=
      mul_right_cancel₀ hir.ne' hprod
    have hlt : p.α3 ^ α * p.β3 ^ α * (sr x / totalRodent x) < p.α3 ^ α * p.β3 ^ α :=
      mul_lt_of_lt_one_right (mul_pos (hp.α3_rpow_pos α) (hp.β3_rpow_pos α)) hs_lt_one
    have hR0r_gt : 1 < R0Rodent p α := by
      rw [R0Rodent_apply, one_lt_div (mul_pos (k4_pos hp α) (k5_pos hp α))]
      linarith
    linarith
  refine ⟨hrod, fun h0 ↦ ?_⟩
  rcases hrod with he | hi
  · exact he (by rw [h0, er_zero])
  · exact hi (by rw [h0, ir_zero])

/-- At the benchmark parameter set `section7Rates` with $\alpha = 9/10$ and $u = 0$, the human
reproduction number satisfies $R_0 > 1$ while the rodent reproduction number satisfies
$R_{0,r} < 1$. -/
theorem section7Rates_R0_gt_one_and_R0Rodent_lt_one :
    1 < R0 section7Rates (9 / 10) 0 ∧ R0Rodent section7Rates (9 / 10) < 1 := by
  have hp := section7Rates_isPositive
  have hα1_gt : (1 / 3 : ℝ) < section7Rates.α1 ^ (9 / 10 : ℝ) := by
    rw [section7Rates_α1]; exact rpow_nine_tenths_gt (by norm_num) (by norm_num)
  have hβ2_gt : (7 : ℝ) < section7Rates.β2 ^ (9 / 10 : ℝ) := by
    rw [section7Rates_β2]; exact rpow_nine_tenths_gt (by norm_num) (by norm_num)
  have hμr_gt : (7 / 5 : ℝ) < section7Rates.μr ^ (9 / 10 : ℝ) := by
    rw [section7Rates_μr]; exact rpow_nine_tenths_gt (by norm_num) (by norm_num)
  have hα3_gt : (1 / 5 : ℝ) < section7Rates.α3 ^ (9 / 10 : ℝ) := by
    rw [section7Rates_α3]; exact rpow_nine_tenths_gt (by norm_num) (by norm_num)
  have hδr_gt : (1 / 2 : ℝ) < section7Rates.δr ^ (9 / 10 : ℝ) := by
    rw [section7Rates_δr]; exact rpow_nine_tenths_gt (by norm_num) (by norm_num)
  have hα1_lt : section7Rates.α1 ^ (9 / 10 : ℝ) < 2 / 5 := by
    rw [section7Rates_α1]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hα2_lt : section7Rates.α2 ^ (9 / 10 : ℝ) < 2 := by
    rw [section7Rates_α2]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hμh_lt : section7Rates.μh ^ (9 / 10 : ℝ) < 1 / 25 := by
    rw [section7Rates_μh]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hδh_lt : section7Rates.δh ^ (9 / 10 : ℝ) < 1 / 4 := by
    rw [section7Rates_δh]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hγ_lt : section7Rates.γ ^ (9 / 10 : ℝ) < 1 / 12 := by
    rw [section7Rates_γ]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hα3_lt : section7Rates.α3 ^ (9 / 10 : ℝ) < 1 / 4 := by
    rw [section7Rates_α3]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hβ3_lt : section7Rates.β3 ^ (9 / 10 : ℝ) < 6 := by
    rw [section7Rates_β3]; exact rpow_nine_tenths_lt (by norm_num) (by norm_num) (by norm_num)
  have hk1_pos := k1_pos hp (9 / 10)
  have hk2_pos := k2_pos hp (9 / 10) (u := 0) le_rfl le_rfl
  have hk4_pos := k4_pos hp (9 / 10)
  have hk5_pos := k5_pos hp (9 / 10)
  have hk1_lt : k1 section7Rates (9 / 10) < 61 / 25 := by rw [k1_apply]; linarith
  have hk2_lt : k2 section7Rates (9 / 10) 0 < 28 / 75 := by
    rw [k2_apply]; simp only [Pi.zero_apply, add_zero]; linarith
  have hk4_gt : (8 / 5 : ℝ) < k4 section7Rates (9 / 10) := by rw [k4_apply]; linarith
  have hk5_gt : (19 / 10 : ℝ) < k5 section7Rates (9 / 10) := by rw [k5_apply]; linarith
  have hnum_h :
      (7 / 3 : ℝ) < section7Rates.α1 ^ (9 / 10 : ℝ) * section7Rates.β2 ^ (9 / 10 : ℝ) := by
    nlinarith
  have hden_h : k1 section7Rates (9 / 10) * k2 section7Rates (9 / 10) 0 < 1708 / 1875 := by
    nlinarith
  have hnum_r : section7Rates.α3 ^ (9 / 10 : ℝ) * section7Rates.β3 ^ (9 / 10 : ℝ) < 3 / 2 := by
    have := (hp.α3_rpow_pos (9 / 10)).le; have := (hp.β3_rpow_pos (9 / 10)).le; nlinarith
  have hden_r : (76 / 25 : ℝ) < k4 section7Rates (9 / 10) * k5 section7Rates (9 / 10) := by
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [R0_apply, one_lt_div (mul_pos hk1_pos hk2_pos)]; linarith
  · rw [R0Rodent_apply, div_lt_one (mul_pos hk4_pos hk5_pos)]; linarith

/-- Consequently, at `section7Rates` with $\alpha = 9/10$ and $u = 0$, no nonnegative state
with $I_r(x) > 0$ can be an equilibrium of `controlledDrift`. -/
theorem section7Rates_no_positive_rodent_endemic {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ nonnegRegion) (hir : 0 < ir x) :
    controlledDrift section7Rates (9 / 10) 0 x ≠ 0 :=
  (not_exists_rodent_endemic_of_R0Rodent_le_one section7Rates_isPositive (9 / 10) 0
    section7Rates_R0_gt_one_and_R0Rodent_lt_one.2.le hx hir).2

/-- Endemic rodent force of infection
$\phi_r = (\alpha_3^\alpha \beta_3^\alpha - k_4 k_5) / (k_5 + \alpha_3^\alpha)$. -/
noncomputable def rodentEndemicForce (p : MonkeypoxRates) (α : ℝ) : ℝ :=
  (p.α3 ^ α * p.β3 ^ α - k4 p α * k5 p α) / (k5 p α + p.α3 ^ α)

/-- Pointwise evaluation of `rodentEndemicForce`. -/
@[simp] theorem rodentEndemicForce_apply (p : MonkeypoxRates) (α : ℝ) :
    rodentEndemicForce p α =
      (p.α3 ^ α * p.β3 ^ α - k4 p α * k5 p α) / (k5 p α + p.α3 ^ α) := by rfl

/-- Strict positivity of `rodentEndemicForce` whenever rates are positive and $R_{0,r} > 1$. -/
theorem rodentEndemicForce_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (hR0r : 1 < R0Rodent p α) : 0 < rodentEndemicForce p α := by
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hnum : 0 < p.α3 ^ α * p.β3 ^ α - k4 p α * k5 p α :=
    sub_pos.mpr ((one_lt_div (mul_pos hk4 hk5)).mp (by simpa only [R0Rodent_apply] using hR0r))
  exact div_pos hnum (add_pos hk5 (hp.α3_rpow_pos α))

/-- Existence of a strictly positive interior endemic equilibrium whenever rates are positive,
controls $u_1, u_2, u_3 \ge 0$, and $R_{0,r} > 1$. -/
theorem exists_positive_endemic_equilibrium {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hR0r : 1 < R0Rodent p α) :
    ∃ φh > 0, ∃ φr > 0,
      repairedEndemicPoint p α u φh φr ∈ positiveInteriorRegion ∧
        controlledDrift p α u (repairedEndemicPoint p α u φh φr) = 0 := by
  let φr := rodentEndemicForce p α
  have hφr : 0 < φr := rodentEndemicForce_pos hp α hR0r
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hθh := hp.θh_rpow_pos α; have hθr := hp.θr_rpow_pos α
  have hμh := hp.μh_rpow_pos α; have hμr := hp.μr_rpow_pos α
  have hβ1 := hp.β1_rpow_pos α; have hβ2 := hp.β2_rpow_pos α; have hβ3 := hp.β3_rpow_pos α
  have hα1 := hp.α1_rpow_pos α; have hα2 := hp.α2_rpow_pos α; have hα3 := hp.α3_rpow_pos α
  have hφ := hp.φ_rpow_pos α; have hτ := hp.τ_rpow_pos α; have hγ := hp.γ_rpow_pos α
  have hδh := hp.δh_rpow_pos α
  have hrden : 0 < p.μr ^ α + φr := add_pos hμr hφr
  let IrVal := φr * p.α3 ^ α * p.θr ^ α / (k4 p α * k5 p α * (p.μr ^ α + φr))
  have hIr : 0 < IrVal := by dsimp only [IrVal]; positivity
  let CD := k1 p α * k2 p α u * k3 p α - p.φ ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)
  have hCD : 0 < CD := by
    rw [show CD = p.μh ^ α * k2 p α u * k3 p α +
        p.α2 ^ α * k2 p α u * (p.τ ^ α + p.μh ^ α + p.δh ^ α) +
        p.α1 ^ α * k2 p α u * (p.τ ^ α + p.μh ^ α + p.δh ^ α) +
        p.α1 ^ α * p.φ ^ α * (p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1) by
      dsimp only [CD]; rw [k1_apply, k2_apply, k3_apply]; ring]
    positivity
  let B0 := k1 p α * k2 p α u * k3 p α * (p.μh ^ α + u 0)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  let Blin := p.μh ^ α * (k2 p α u * k3 p α + k3 p α * p.α1 ^ α +
      p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) +
    (p.γ ^ α + u 1) * k3 p α * p.α1 ^ α + p.τ ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)
  have hBlin : 0 < Blin := by dsimp only [Blin]; positivity
  let A2 := p.θh ^ α * Blin
  let A1 := p.θh ^ α * B0 - p.μh ^ α * p.β1 ^ α * IrVal * CD -
    p.μh ^ α * p.β2 ^ α * k3 p α * p.α1 ^ α * p.θh ^ α
  let A0 := -(p.μh ^ α * p.β1 ^ α * IrVal * B0)
  have hA2 : 0 < A2 := mul_pos hθh hBlin
  have hA0 : A0 < 0 := neg_lt_zero.mpr (by positivity)
  let Δ := A1 ^ 2 - 4 * A2 * A0
  have hA1_sq : A1 ^ 2 < Δ := by dsimp only [Δ]; nlinarith
  have hΔ : 0 < Δ := lt_of_le_of_lt (sq_nonneg A1) hA1_sq
  let φh := (-A1 + Real.sqrt Δ) / (2 * A2)
  have hsqrt_gt : A1 < Real.sqrt Δ := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg Δ) ?_
    rw [Real.sq_sqrt hΔ.le]; exact hA1_sq
  have hφh : 0 < φh := div_pos (by linarith) (by positivity)
  have hquad : A2 * φh ^ 2 + A1 * φh + A0 = 0 := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
    have hid : A2 * φh ^ 2 + A1 * φh + A0 = (Real.sqrt Δ ^ 2 - Δ) / (4 * A2) := by
      dsimp only [φh, Δ]; field_simp [hA2.ne']; ring
    rw [hid, hsq, sub_self, zero_div]
  let xStar := repairedEndemicPoint p α u φh φr
  have hself_r : φr * totalRodent xStar = p.β3 ^ α * ir xStar := by
    have hk45 : k5 p α + p.α3 ^ α ≠ 0 := (add_pos hk5 hα3).ne'
    have hφr_mul : φr * (k5 p α + p.α3 ^ α) = p.α3 ^ α * p.β3 ^ α - k4 p α * k5 p α := by
      dsimp only [φr]; rw [rodentEndemicForce_apply]; exact div_mul_cancel₀ _ hk45
    simp only [xStar, totalRodent_apply, sr_repairedEndemicPoint, er_repairedEndemicPoint,
      ir_repairedEndemicPoint]
    field_simp [hk4.ne', hk5.ne', hrden.ne']
    linear_combination hφr_mul
  have hself_h : φh * totalHuman xStar = p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar := by
    have hD_pos := endemicDenom_pos hp α hu0 hu1 hu2 hφh.le
    have hD_eq : endemicDenom p α u φh = CD * φh + B0 := by
      dsimp only [CD, B0]; rw [endemicDenom_apply]; ring
    have hNh_eq :
        totalHuman xStar = p.θh ^ α * (Blin * φh + B0) / (p.μh ^ α * (CD * φh + B0)) := by
      rw [← hD_eq]
      simp only [xStar, totalHuman_apply, sh_repairedEndemicPoint, eh_repairedEndemicPoint,
        ih_repairedEndemicPoint, qh_repairedEndemicPoint, rh_repairedEndemicPoint]
      field_simp [hμh.ne', hD_pos.ne']; dsimp only [Blin, B0]; ring
    have hir_eq : ir xStar = IrVal := ir_repairedEndemicPoint p α u φh φr
    have hih_eq : ih xStar = k3 p α * φh * p.θh ^ α * p.α1 ^ α / (CD * φh + B0) := by
      rw [← hD_eq]; exact ih_repairedEndemicPoint p α u φh φr
    have hden_ne : CD * φh + B0 ≠ 0 := by rw [← hD_eq]; exact hD_pos.ne'
    rw [hNh_eq, hir_eq, hih_eq, ← sub_eq_zero]
    have hdiff : φh * (p.θh ^ α * (Blin * φh + B0) / (p.μh ^ α * (CD * φh + B0))) -
        (p.β1 ^ α * IrVal +
          p.β2 ^ α * (k3 p α * φh * p.θh ^ α * p.α1 ^ α / (CD * φh + B0))) =
        (A2 * φh ^ 2 + A1 * φh + A0) / (p.μh ^ α * (CD * φh + B0)) := by
      field_simp [hμh.ne', hden_ne]; dsimp only [A2, A1, A0]; ring
    rw [hdiff, hquad, zero_div]
  exact ⟨φh, hφh, φr, hφr,
    repairedEndemicPoint_mem_positiveInteriorRegion hp α hu0 hu1 hu2 hφh hφr,
    controlledDrift_repairedEndemicPoint hp α hu0 hu1 hu2 hφh.le hφr.le hself_h hself_r⟩

/-! ### Part 2: Endemic Jacobian Block Factorizations and Local Stability -/

/-- Exact $5 \times 5$ human-compartment Jacobian block of `jacobianEndemic`. -/
noncomputable def humanBlockEndemic (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 5) (Fin 5) ℝ :=
  (jacobianEndemic p α u xStar).submatrix
    (finSumFinEquiv (m := 5) (n := 3) ∘ Sum.inl)
    (finSumFinEquiv (m := 5) (n := 3) ∘ Sum.inl)

/-- Exact $3 \times 3$ rodent-compartment Jacobian block of `jacobianEndemic`. -/
noncomputable def rodentBlockEndemic (p : MonkeypoxRates) (α : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Nr := totalRodent xStar
  let φr := p.β3 ^ α * ir xStar / Nr
  let s := sr xStar / Nr
  !![-(φr * (1 - s) + p.μr ^ α), φr * s, -p.β3 ^ α * s + φr * s;
    φr * (1 - s), -(φr * s + k4 p α), p.β3 ^ α * s - φr * s;
    0, p.α3 ^ α, -k5 p α]

/-- Pointwise evaluation of `rodentBlockEndemic`. -/
@[simp] theorem rodentBlockEndemic_apply (p : MonkeypoxRates) (α : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) (i j : Fin 3) :
    rodentBlockEndemic p α xStar i j =
      (let Nr := totalRodent xStar
      let φr := p.β3 ^ α * ir xStar / Nr
      let s := sr xStar / Nr
      !![-(φr * (1 - s) + p.μr ^ α), φr * s, -p.β3 ^ α * s + φr * s;
        φr * (1 - s), -(φr * s + k4 p α), p.β3 ^ α * s - φr * s;
        0, p.α3 ^ α, -k5 p α]) i j := by rfl

/-- Reduced $4 \times 4$ human-compartment Jacobian block after factoring out
$\lambda + \mu_h^\alpha$ when $u_1 = 0$. -/
noncomputable def humanReducedBlockEndemic (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Nh := totalHuman xStar
  let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
  let s := sh xStar / Nh
  !![-(1 - s) * φh - p.μh ^ α, (1 - s) * φh * s,
      (1 - s) * (-p.β2 ^ α * s + φh * s) - s * (p.γ ^ α + u 1),
      (1 - s) * (p.φ ^ α + φh * s) - s * p.τ ^ α;
    φh, -(φh * s + k1 p α), p.β2 ^ α * s - φh * s, -φh * s;
    0, p.α1 ^ α, -k2 p α u, 0;
    0, p.α2 ^ α, u 2, -k3 p α]

/-- Pointwise evaluation of `humanReducedBlockEndemic`. -/
@[simp] theorem humanReducedBlockEndemic_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) (i j : Fin 4) :
    humanReducedBlockEndemic p α u xStar i j =
      (let Nh := totalHuman xStar
      let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
      let s := sh xStar / Nh
      !![-(1 - s) * φh - p.μh ^ α, (1 - s) * φh * s,
          (1 - s) * (-p.β2 ^ α * s + φh * s) - s * (p.γ ^ α + u 1),
          (1 - s) * (p.φ ^ α + φh * s) - s * p.τ ^ α;
        φh, -(φh * s + k1 p α), p.β2 ^ α * s - φh * s, -φh * s;
        0, p.α1 ^ α, -k2 p α u, 0;
        0, p.α2 ^ α, u 2, -k3 p α]) i j := by rfl

/-- Literal printed endemic Jacobian matrix $J_{E_*}$ from Section 5.3 (omitting the $1/N_h$ and
$1/N_r$ quotient derivatives). -/
noncomputable def jacobianEndemicLiteral (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 8) (Fin 8) ℝ :=
  let Nh := totalHuman xStar
  let Nr := totalRodent xStar
  let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
  let φr := p.β3 ^ α * ir xStar / Nr
  !![-(φh + p.μh ^ α + u 0), 0, -p.β2 ^ α * sh xStar / Nh, p.φ ^ α,
      0, 0, 0, -p.β1 ^ α * sh xStar / Nh;
    φh, -k1 p α, p.β2 ^ α * sh xStar / Nh, 0,
      0, 0, 0, p.β1 ^ α * sh xStar / Nh;
    0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
    0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
    u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
    0, 0, 0, 0, 0, -(φr + p.μr ^ α), 0, -p.β3 ^ α * sr xStar / Nr;
    0, 0, 0, 0, 0, φr, -k4 p α, p.β3 ^ α * sr xStar / Nr;
    0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]

/-- Pointwise evaluation of `jacobianEndemicLiteral`. -/
@[simp] theorem jacobianEndemicLiteral_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    jacobianEndemicLiteral p α u xStar i j =
      (let Nh := totalHuman xStar
      let Nr := totalRodent xStar
      let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
      let φr := p.β3 ^ α * ir xStar / Nr
      !![-(φh + p.μh ^ α + u 0), 0, -p.β2 ^ α * sh xStar / Nh, p.φ ^ α,
          0, 0, 0, -p.β1 ^ α * sh xStar / Nh;
        φh, -k1 p α, p.β2 ^ α * sh xStar / Nh, 0,
          0, 0, 0, p.β1 ^ α * sh xStar / Nh;
        0, p.α1 ^ α, -k2 p α u, 0, 0, 0, 0, 0;
        0, p.α2 ^ α, u 2, -k3 p α, 0, 0, 0, 0;
        u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α, 0, 0, 0;
        0, 0, 0, 0, 0, -(φr + p.μr ^ α), 0, -p.β3 ^ α * sr xStar / Nr;
        0, 0, 0, 0, 0, φr, -k4 p α, p.β3 ^ α * sr xStar / Nr;
        0, 0, 0, 0, 0, 0, p.α3 ^ α, -k5 p α]) i j := by rfl

/-- Top-left $4 \times 4$ core of `jacobianEndemicLiteral` over $(S_h, E_h, I_h, Q_h)$. -/
noncomputable def humanCoreEndemicLiteral (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Nh := totalHuman xStar
  let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
  !![-(φh + p.μh ^ α + u 0), 0, -p.β2 ^ α * sh xStar / Nh, p.φ ^ α;
    φh, -k1 p α, p.β2 ^ α * sh xStar / Nh, 0;
    0, p.α1 ^ α, -k2 p α u, 0;
    0, p.α2 ^ α, u 2, -k3 p α]

/-- Pointwise evaluation of `humanCoreEndemicLiteral`. -/
@[simp] theorem humanCoreEndemicLiteral_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) (i j : Fin 4) :
    humanCoreEndemicLiteral p α u xStar i j =
      (let Nh := totalHuman xStar
      let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
      !![-(φh + p.μh ^ α + u 0), 0, -p.β2 ^ α * sh xStar / Nh, p.φ ^ α;
        φh, -k1 p α, p.β2 ^ α * sh xStar / Nh, 0;
        0, p.α1 ^ α, -k2 p α u, 0;
        0, p.α2 ^ α, u 2, -k3 p α]) i j := by rfl

/-- Bottom-right $3 \times 3$ rodent block of `jacobianEndemicLiteral` over $(S_r, E_r, I_r)$. -/
noncomputable def rodentBlockEndemicLiteral (p : MonkeypoxRates) (α : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Nr := totalRodent xStar
  let φr := p.β3 ^ α * ir xStar / Nr
  !![-(φr + p.μr ^ α), 0, -p.β3 ^ α * sr xStar / Nr;
    φr, -k4 p α, p.β3 ^ α * sr xStar / Nr;
    0, p.α3 ^ α, -k5 p α]

/-- Pointwise evaluation of `rodentBlockEndemicLiteral`. -/
@[simp] theorem rodentBlockEndemicLiteral_apply (p : MonkeypoxRates) (α : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) (i j : Fin 3) :
    rodentBlockEndemicLiteral p α xStar i j =
      (let Nr := totalRodent xStar
      let φr := p.β3 ^ α * ir xStar / Nr
      !![-(φr + p.μr ^ α), 0, -p.β3 ^ α * sr xStar / Nr;
        φr, -k4 p α, p.β3 ^ α * sr xStar / Nr;
        0, p.α3 ^ α, -k5 p α]) i j := by rfl

/-- Block-triangular characteristic polynomial factorization of `jacobianEndemic`. -/
theorem charpoly_jacobianEndemic (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) :
    (jacobianEndemic p α u xStar).charpoly =
      (humanBlockEndemic p α u xStar).charpoly * (rodentBlockEndemic p α xStar).charpoly := by
  let M : Matrix (Fin (5 + 3)) (Fin (5 + 3)) ℝ := jacobianEndemic p α u xStar
  have hrod : M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) =
      rodentBlockEndemic p α xStar := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [M, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv]
       simp [jacobianEndemic_apply, rodentBlockEndemic_apply])
  change M.charpoly = _
  rw [charpoly_of_bottomLeft_zero M (by
    intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [M, Fin.natAdd, Fin.castAdd]
       simp [jacobianEndemic_apply])), hrod]
  rfl

/-- Similarity factorization of `humanBlockEndemic` when $u_1 = 0$: extracts the exact linear
factor $X + C(\mu_h^\alpha)$ corresponding to the $S_h - R_h$ conservation direction. -/
theorem charpoly_humanBlockEndemic_of_u0_zero (p : MonkeypoxRates) (α : ℝ) {u : Fin 3 → ℝ}
    (hu0 : u 0 = 0) (xStar : EuclideanSpace ℝ (Fin 8)) :
    (humanBlockEndemic p α u xStar).charpoly =
      (X + C (p.μh ^ α)) * (humanReducedBlockEndemic p α u xStar).charpoly := by
  let s := sh xStar / totalHuman xStar
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    !![1, 0, 0, 0, 1;
      1 - s, 0, 0, 0, -s;
      0, 1, 0, 0, 0;
      0, 0, 1, 0, 0;
      0, 0, 0, 1, 0]
  let Q : Matrix (Fin 5) (Fin 5) ℝ :=
    !![s, 1, 0, 0, 0;
      0, 0, 1, 0, 0;
      0, 0, 0, 1, 0;
      0, 0, 0, 0, 1;
      1 - s, -1, 0, 0, 0]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_five]
  let M : Matrix (Fin (1 + 4)) (Fin (1 + 4)) ℝ := P * humanBlockEndemic p α u xStar * Q
  have hsim : (humanBlockEndemic p α u xStar).charpoly = M.charpoly :=
    (charpoly_mul_right_inv P (humanBlockEndemic p α u xStar) Q hQP).symm
  have hbl : ∀ (i : Fin 4) (j : Fin 1), M (Fin.natAdd 1 i) (Fin.castAdd 4 j) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, P, Q, humanBlockEndemic, jacobianEndemic_apply, Matrix.submatrix_apply,
        Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_five, hu0, s] <;>
      dsimp only [finSumFinEquiv, Fin.natAdd, Fin.castAdd] <;>
      simp [Matrix.of_apply] <;>
      ring
  have htl : (M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)).charpoly =
      X + C (p.μh ^ α) := by
    rw [charpoly_fin_one_eq]
    have h00 : M (finSumFinEquiv (Sum.inl 0)) (finSumFinEquiv (Sum.inl 0)) = -p.μh ^ α := by
      simp only [M, P, Q, humanBlockEndemic, jacobianEndemic_apply, Matrix.submatrix_apply,
        Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_five, hu0, s]
      dsimp only [finSumFinEquiv]
      simp [Matrix.of_apply]
      ring
    change X - C (M (finSumFinEquiv (Sum.inl 0)) (finSumFinEquiv (Sum.inl 0))) = _
    rw [h00, map_neg, sub_neg_eq_add]
  have hbr : M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) =
      humanReducedBlockEndemic p α u xStar := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, P, Q, humanBlockEndemic, humanReducedBlockEndemic_apply,
        jacobianEndemic_apply, Matrix.submatrix_apply, Function.comp_apply, Matrix.mul_apply,
        Fin.sum_univ_five, hu0, s] <;>
      dsimp only [finSumFinEquiv] <;>
      simp [Matrix.of_apply] <;>
      ring
  rw [hsim, charpoly_of_bottomLeft_zero M hbl, htl, hbr]

/-- Block-triangular characteristic polynomial factorization of `jacobianEndemicLiteral` when
$u_1 = 0$. -/
theorem charpoly_jacobianEndemicLiteral (p : MonkeypoxRates) (α : ℝ) {u : Fin 3 → ℝ}
    (hu0 : u 0 = 0) (xStar : EuclideanSpace ℝ (Fin 8)) :
    (jacobianEndemicLiteral p α u xStar).charpoly =
      (X + C (p.μh ^ α)) * (humanCoreEndemicLiteral p α u xStar).charpoly *
        (rodentBlockEndemicLiteral p α xStar).charpoly := by
  let M : Matrix (Fin (5 + 3)) (Fin (5 + 3)) ℝ := jacobianEndemicLiteral p α u xStar
  let H5 : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ :=
    M.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
  have hrod : M.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) =
      rodentBlockEndemicLiteral p α xStar := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [M, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv]
       simp [jacobianEndemicLiteral_apply, rodentBlockEndemicLiteral_apply])
  have hcore : H5.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl) =
      humanCoreEndemicLiteral p α u xStar := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [H5, M, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv]
       simp [jacobianEndemicLiteral_apply, humanCoreEndemicLiteral_apply])
  have h1 : (H5.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)).charpoly =
      X + C (p.μh ^ α) := by
    rw [charpoly_fin_one_eq]
    have h00 : H5 (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inr 0)) = -p.μh ^ α := by
      dsimp only [H5, M, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv]
      simp [jacobianEndemicLiteral_apply]
    change X - C (H5 (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inr 0))) = _
    rw [h00, map_neg, sub_neg_eq_add]
  change M.charpoly = _
  rw [charpoly_of_bottomLeft_zero M (by
    intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [M, Fin.natAdd, Fin.castAdd]
       simp [jacobianEndemicLiteral_apply]))]
  change H5.charpoly * _ = _
  rw [charpoly_of_topRight_zero H5 (by
    intro i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [H5, M, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv,
         Fin.natAdd, Fin.castAdd]
       simp [jacobianEndemicLiteral_apply, hu0])),
    hcore, h1, hrod]
  ring

/-- Unconditional Hurwitz stability of the $3 \times 3$ rodent Jacobian block `rodentBlockEndemic`
at any positive rodent equilibrium ($S_{r*}, E_{r*}, I_{r*} > 0$). -/
theorem isHurwitzStable_rodentBlockEndemic_of_equilibrium {p : MonkeypoxRates}
    (hp : p.IsPositive) (α : ℝ) (u : Fin 3 → ℝ) {xStar : EuclideanSpace ℝ (Fin 8)}
    (hsr : 0 < sr xStar) (her : 0 < er xStar) (hir : 0 < ir xStar)
    (her0 : er (controlledDrift p α u xStar) = 0)
    (hir0 : ir (controlledDrift p α u xStar) = 0) :
    (rodentBlockEndemic p α xStar).IsHurwitzStable := by
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hμr := hp.μr_rpow_pos α; have hα3 := hp.α3_rpow_pos α; have hβ3 := hp.β3_rpow_pos α
  have hNr_pos : 0 < totalRodent xStar := by rw [totalRodent_apply]; linarith
  let Nr := totalRodent xStar
  let φr := p.β3 ^ α * ir xStar / Nr
  let s := sr xStar / Nr
  have hφr : 0 < φr := div_pos (mul_pos hβ3 hir) hNr_pos
  have hs_pos : 0 < s := div_pos hsr hNr_pos
  have hs_lt_one : s < 1 := (div_lt_one hNr_pos).mpr (by rw [totalRodent_apply]; linarith)
  have h1s : 0 < 1 - s := sub_pos.mpr hs_lt_one
  rw [ir_controlledDrift, ← k5_apply] at hir0
  rw [er_controlledDrift, ← k4_apply] at her0
  have heq_ir : p.α3 ^ α * er xStar = k5 p α * ir xStar := sub_eq_zero.mp hir0
  have heq_er : φr * sr xStar = k4 p α * er xStar := by
    have h := sub_eq_zero.mp her0
    dsimp only [φr, Nr]; rw [← h]; ring
  have hrel1 : p.α3 ^ α * (p.β3 ^ α * s) = k4 p α * k5 p α := by
    have hprod : p.α3 ^ α * (p.β3 ^ α * s) * ir xStar = k4 p α * k5 p α * ir xStar := by
      calc p.α3 ^ α * (p.β3 ^ α * s) * ir xStar
          = p.α3 ^ α * (φr * sr xStar) := by dsimp only [φr, s, Nr]; ring
        _ = p.α3 ^ α * (k4 p α * er xStar) := by rw [heq_er]
        _ = k4 p α * (p.α3 ^ α * er xStar) := by ring
        _ = k4 p α * (k5 p α * ir xStar) := by rw [heq_ir]
        _ = k4 p α * k5 p α * ir xStar := by ring
    exact mul_right_cancel₀ hir.ne' hprod
  have hrel2 : φr * s * (k5 p α + p.α3 ^ α) = k4 p α * k5 p α * (1 - s) := by
    have h1s_eq : 1 - s = (er xStar + ir xStar) / Nr := by
      dsimp only [s, Nr]; rw [totalRodent_apply]; field_simp [hNr_pos.ne']; ring
    have hprod : φr * s * (k5 p α + p.α3 ^ α) * Nr = k4 p α * k5 p α * (1 - s) * Nr := by
      calc φr * s * (k5 p α + p.α3 ^ α) * Nr
          = (φr * sr xStar) * k5 p α + k4 p α * (p.α3 ^ α * er xStar) := by
            dsimp only [s, Nr]; field_simp [hNr_pos.ne']; rw [heq_er]; ring
        _ = k4 p α * er xStar * k5 p α + k4 p α * (k5 p α * ir xStar) := by rw [heq_er, heq_ir]
        _ = k4 p α * k5 p α * ((er xStar + ir xStar) / Nr) * Nr := by
          rw [mul_assoc (k4 p α * k5 p α), div_mul_cancel₀ _ hNr_pos.ne']; ring
        _ = k4 p α * k5 p α * (1 - s) * Nr := by rw [← h1s_eq]
    exact mul_right_cancel₀ hNr_pos.ne' hprod
  let m01 := p.μr ^ α * k4 p α + k4 p α * φr * (1 - s) + p.μr ^ α * φr * s
  let m02 := (φr * (1 - s) + p.μr ^ α) * k5 p α
  let m12 := φr * s * (k5 p α + p.α3 ^ α)
  let a1 := (p.μr ^ α + φr) + (k4 p α + k5 p α)
  let a2 := m01 + m02 + m12
  let a3 := (p.μr ^ α + φr) * m12
  have hm01 : 0 < m01 := by dsimp only [m01]; positivity
  have hm02 : 0 < m02 := by dsimp only [m02]; positivity
  have hm12 : 0 < m12 := by dsimp only [m12]; positivity
  have ha1 : 0 < a1 := by dsimp only [a1]; positivity
  have ha2 : 0 < a2 := by dsimp only [a2]; positivity
  have ha3 : 0 < a3 := by dsimp only [a3]; positivity
  have hrouth : a3 < a1 * a2 := by
    have hid : a1 * a2 - a3 = (p.μr ^ α + φr) * (m01 + m02) + (k4 p α + k5 p α) * a2 := by
      dsimp only [a1, a2, a3]; ring
    have hpos : 0 < a1 * a2 - a3 := by rw [hid]; positivity
    linarith
  have hchar : (rodentBlockEndemic p α xStar).charpoly =
      X ^ 3 + C a1 * X ^ 2 + C a2 * X + C a3 := by
    have htr : -(rodentBlockEndemic p α xStar).trace = a1 := by
      rw [Matrix.trace_fin_three]
      simp only [rodentBlockEndemic_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [a1, φr, s, Nr]; ring
    have hm2 : (rodentBlockEndemic p α xStar).principalMinorSum 2 = a2 := by
      rw [Matrix.principalMinorSum_two_fin_three]
      simp only [rodentBlockEndemic_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [a2, m01, m02, m12, φr, s, Nr]
      have hrel1' :
          p.α3 ^ α * (p.β3 ^ α * (sr xStar / totalRodent xStar)) = k4 p α * k5 p α := hrel1
      linear_combination -hrel1'
    have hdet : -(rodentBlockEndemic p α xStar).det = a3 := by
      rw [Matrix.det_fin_three]
      simp only [rodentBlockEndemic_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [a3, m12, φr, s, Nr]
      have hrel1' :
          p.α3 ^ α * (p.β3 ^ α * (sr xStar / totalRodent xStar)) = k4 p α * k5 p α := hrel1
      have hrel2' :
          p.β3 ^ α * ir xStar / totalRodent xStar * (sr xStar / totalRodent xStar) *
            (k5 p α + p.α3 ^ α) =
          k4 p α * k5 p α * (1 - sr xStar / totalRodent xStar) := hrel2
      linear_combination
        -p.μr ^ α * hrel1' - (p.β3 ^ α * ir xStar / totalRodent xStar) * hrel2'
    rw [Matrix.charpoly_fin_three, sub_eq_add_neg _ (C _ * X ^ 2), sub_eq_add_neg _ (C _),
      ← neg_mul, ← map_neg, ← map_neg, htr, hm2, hdet]
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz hchar ha1 ha2 ha3 hrouth

private lemma complex_abs_add_real_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 ≤ z.re) :
    (z + r).re = z.re + r ∧ (z + r).im = z.im ∧ 0 < (z + r).re ∧ z + r ≠ 0 := by
  have hre : (z + r).re = z.re + r := by simp
  have him : (z + r).im = z.im := by simp
  have hpos : 0 < (z + r).re := by linarith
  have hne : z + r ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact hpos.false
  exact ⟨hre, him, hpos, hne⟩

private lemma complex_div_re_eq (w₁ w₂ : ℂ) :
    (w₁ / w₂).re = (w₁ * starRingEnd ℂ w₂).re / Complex.normSq w₂ := by
  rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma real_part_B0_pos {m u0 : ℝ} {z : ℂ} (hm : 0 < m) (hu0 : 0 ≤ u0) (hz : 0 ≤ z.re) :
    0 < ((z + (m : ℂ)) / (z + ((m + u0 : ℝ) : ℂ))).re := by
  have h1 := complex_abs_add_real_pos (by linarith : 0 < m + u0) hz
  rw [complex_div_re_eq]
  have hns : 0 < Complex.normSq (z + ((m + u0 : ℝ) : ℂ)) := Complex.normSq_pos.mpr h1.2.2.2
  have hre_num : ((z + (m : ℂ)) * starRingEnd ℂ (z + ((m + u0 : ℝ) : ℂ))).re =
      (z.re + m) * (z.re + (m + u0)) + z.im ^ 2 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]; ring
  rw [hre_num]
  exact div_pos (by nlinarith [sq_nonneg z.im]) hns

private lemma complex_re_B2_num_eq (x0 x1 y d t p s : ℝ) :
    let x3 : ℝ := x0 + d + t + p
    let w0 : ℂ := ⟨x0, y⟩
    let w1 : ℂ := ⟨x1, y⟩
    let w3 : ℂ := ⟨x3, y⟩
    let wm : ℂ := ⟨x0 + d + t, y⟩
    ((w0 * wm - ((s * d : ℝ) : ℂ) * w1) * starRingEnd ℂ (w0 * w1 * w3)).re =
      (d * s + x1 + p) * (y ^ 2) ^ 2 +
        (d * ((x1 - s * x0) * (x3 - x0) + s * (x1 ^ 2 - x0 ^ 2) + x0 * (x1 - x0)) +
          (t + x0) * (x1 * x3 - x0 ^ 2) + x0 ^ 2 * (x1 + x3)) * (y ^ 2) +
        x0 * x1 * x3 * ((x0 - s * x1) * d + (x0 + t) * x0) := by
  dsimp only
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma real_part_B2_nonneg {m u0 d t p s : ℝ} {z : ℂ} (hm : 0 < m) (hu0 : 0 ≤ u0)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hp : 0 ≤ p) (hs0 : 0 ≤ s) (hs1 : s * (m + u0) ≤ m)
    (hz : 0 ≤ z.re) :
    0 ≤ ((z + ((m + d + t : ℝ) : ℂ)) /
          ((z + ((m + u0 : ℝ) : ℂ)) * (z + ((d + t + m + p : ℝ) : ℂ))) -
        ((s * d : ℝ) : ℂ) /
          ((z + (m : ℂ)) * (z + ((d + t + m + p : ℝ) : ℂ)))).re := by
  have h0 := complex_abs_add_real_pos hm hz
  have h1 := complex_abs_add_real_pos (by linarith : 0 < m + u0) hz
  have h3 := complex_abs_add_real_pos (by linarith : 0 < d + t + m + p) hz
  set z0 : ℂ := z + (m : ℂ)
  set z1 : ℂ := z + ((m + u0 : ℝ) : ℂ)
  set z3 : ℂ := z + ((d + t + m + p : ℝ) : ℂ)
  have hz0_ne : z0 ≠ 0 := h0.2.2.2
  have hz1_ne : z1 ≠ 0 := h1.2.2.2
  have hz3_ne : z3 ≠ 0 := h3.2.2.2
  have hz013 : z0 * z1 * z3 ≠ 0 := mul_ne_zero (mul_ne_zero hz0_ne hz1_ne) hz3_ne
  have hfrac : (z + ((m + d + t : ℝ) : ℂ)) / (z1 * z3) - ((s * d : ℝ) : ℂ) / (z0 * z3) =
      (z0 * (z + ((m + d + t : ℝ) : ℂ)) - ((s * d : ℝ) : ℂ) * z1) / (z0 * z1 * z3) := by
    field_simp [hz0_ne, hz1_ne, hz3_ne]
  rw [hfrac, complex_div_re_eq]
  have hns : 0 < Complex.normSq (z0 * z1 * z3) := Complex.normSq_pos.mpr hz013
  set x0 : ℝ := z.re + m
  set x1 : ℝ := z.re + (m + u0)
  set x3 : ℝ := z.re + (d + t + m + p)
  have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith
  have hx1_ge : x0 ≤ x1 := by dsimp only [x0, x1]; linarith
  have hx3_eq : x3 = x0 + d + t + p := by dsimp only [x0, x3]; ring
  have hs_le1 : s ≤ 1 := by nlinarith
  have hsx1_le : s * x1 ≤ x0 := by
    have hzx : s * z.re ≤ z.re := mul_le_of_le_one_left hz hs_le1
    dsimp only [x0, x1]; linarith
  have hzm : (z + ((m + d + t : ℝ) : ℂ)) = ⟨x0 + d + t, z.im⟩ := Complex.ext (by
    dsimp only [x0]; simp only [Complex.add_re, Complex.ofReal_re]; ring) (by simp)
  have hz0c : z0 = ⟨x0, z.im⟩ := Complex.ext h0.1 h0.2.1
  have hz1c : z1 = ⟨x1, z.im⟩ := Complex.ext h1.1 h1.2.1
  have hz3c : z3 = ⟨x0 + d + t + p, z.im⟩ := by
    rw [← hx3_eq]; exact Complex.ext h3.1 h3.2.1
  have hz013_c :
      ({ re := x0, im := z.im } : ℂ) * { re := x1, im := z.im } *
        { re := x0 + d + t + p, im := z.im } = z0 * z1 * z3 := by
    rw [← hz0c, ← hz1c, ← hz3c]
  have hns' : 0 < Complex.normSq
      (({ re := x0, im := z.im } : ℂ) * { re := x1, im := z.im } *
        { re := x0 + d + t + p, im := z.im }) := by
    rw [hz013_c]; exact hns
  rw [hz0c, hz1c, hz3c, hzm, complex_re_B2_num_eq]
  have hx1s : 0 ≤ x1 - s * x0 := by nlinarith
  have hx13_sq : 0 ≤ x1 * (x0 + d + t + p) - x0 ^ 2 := by nlinarith
  have hx01 : 0 ≤ x1 - x0 := sub_nonneg.mpr hx1_ge
  have hx0s1 : 0 ≤ x0 - s * x1 := sub_nonneg.mpr hsx1_le
  have hx10_sq : 0 ≤ x1 ^ 2 - x0 ^ 2 := by nlinarith
  have hx03 : 0 ≤ x0 + d + t + p - x0 := by linarith
  refine div_nonneg ?_ hns'.le
  have h1_pos : 0 < x1 := lt_of_lt_of_le hx0_pos hx1_ge
  have h3_pos : 0 < x0 + d + t + p := by linarith
  have hy4 : 0 ≤ (d * s + x1 + p) * (z.im ^ 2) ^ 2 := by positivity
  have hy2 : 0 ≤ (d * ((x1 - s * x0) * (x0 + d + t + p - x0) + s * (x1 ^ 2 - x0 ^ 2) +
      x0 * (x1 - x0)) + (t + x0) * (x1 * (x0 + d + t + p) - x0 ^ 2) +
      x0 ^ 2 * (x1 + (x0 + d + t + p))) * (z.im ^ 2) := by positivity
  have hy0 : 0 ≤ x0 * x1 * (x0 + d + t + p) * ((x0 - s * x1) * d + (x0 + t) * x0) := by
    positivity
  linarith

private lemma complex_re_B1_num_eq (x0 x1 x2 x3 y d p u2 s : ℝ) :
    let w0 : ℂ := ⟨x0, y⟩
    let w1 : ℂ := ⟨x1, y⟩
    let w2 : ℂ := ⟨x2, y⟩
    let w3 : ℂ := ⟨x3, y⟩
    let wm : ℂ := ⟨x3 + u2, y⟩
    ((w0 * (w2 * w3 - ((p * u2 : ℝ) : ℂ)) - ((s * d : ℝ) : ℂ) * w1 * wm) *
        starRingEnd ℂ (w0 * w1 * w2 * w3)).re =
      (d * s + x1) * (y ^ 2) ^ 3 +
        (d * s * u2 * x0 + d * s * u2 * x2 + d * s * u2 * x3 +
          x2 * (x1 * x2 - d * s * x0) + d * s * x1 ^ 2 + d * s * x3 ^ 2 +
          p * u2 * x1 + p * u2 * x2 + p * u2 * x3 + x0 ^ 2 * x1 + x1 * x3 ^ 2) * (y ^ 2) ^ 2 +
        (x2 * x3 * (x1 * x2 * x3 - p * u2 * x1 - d * s * x0 * x3 - d * s * u2 * x0) +
          x0 * x1 * x2 * (x0 * x2 - d * s * x1) +
          d * s * u2 * x0 * x1 ^ 2 + d * s * u2 * x1 ^ 2 * x2 +
          d * s * u2 * x1 ^ 2 * x3 + d * s * x1 ^ 2 * x3 ^ 2 +
          p * u2 * x0 ^ 2 * x1 + p * u2 * x0 ^ 2 * x2 + p * u2 * x0 ^ 2 * x3 +
          x0 ^ 2 * x1 * x3 ^ 2) * (y ^ 2) +
        x0 * x1 * x2 * x3 * (x0 * x2 * x3 - p * u2 * x0 - d * s * x1 * (x3 + u2)) := by
  dsimp only
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma real_part_B1_nonneg {m u0 d t p g u1 u2 s : ℝ} {z : ℂ} (hm : 0 < m)
    (hu0 : 0 ≤ u0) (hd : 0 ≤ d) (ht : 0 ≤ t) (hp : 0 ≤ p) (hg : 0 ≤ g) (hu1 : 0 ≤ u1)
    (hu2 : 0 ≤ u2) (hs0 : 0 ≤ s) (hs1 : s * (m + u0) ≤ m) (hz : 0 ≤ z.re) :
    0 ≤ ((1 - ((p * u2 : ℝ) : ℂ) /
            ((z + ((m + d + g + u1 + u2 : ℝ) : ℂ)) * (z + ((d + t + m + p : ℝ) : ℂ)))) /
          (z + ((m + u0 : ℝ) : ℂ)) -
        ((s * d : ℝ) : ℂ) * (z + ((d + t + m + p + u2 : ℝ) : ℂ)) /
          ((z + (m : ℂ)) * (z + ((m + d + g + u1 + u2 : ℝ) : ℂ)) *
            (z + ((d + t + m + p : ℝ) : ℂ)))).re := by
  have h0 := complex_abs_add_real_pos hm hz
  have h1 := complex_abs_add_real_pos (by linarith : 0 < m + u0) hz
  have h2 := complex_abs_add_real_pos (by linarith : 0 < m + d + g + u1 + u2) hz
  have h3 := complex_abs_add_real_pos (by linarith : 0 < d + t + m + p) hz
  set z0 : ℂ := z + (m : ℂ)
  set z1 : ℂ := z + ((m + u0 : ℝ) : ℂ)
  set z2 : ℂ := z + ((m + d + g + u1 + u2 : ℝ) : ℂ)
  set z3 : ℂ := z + ((d + t + m + p : ℝ) : ℂ)
  have hz0_ne : z0 ≠ 0 := h0.2.2.2
  have hz1_ne : z1 ≠ 0 := h1.2.2.2
  have hz2_ne : z2 ≠ 0 := h2.2.2.2
  have hz3_ne : z3 ≠ 0 := h3.2.2.2
  have hz0123 : z0 * z1 * z2 * z3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hz0_ne hz1_ne) hz2_ne) hz3_ne
  have hfrac : (1 - ((p * u2 : ℝ) : ℂ) / (z2 * z3)) / z1 -
        ((s * d : ℝ) : ℂ) * (z + ((d + t + m + p + u2 : ℝ) : ℂ)) / (z0 * z2 * z3) =
      (z0 * (z2 * z3 - ((p * u2 : ℝ) : ℂ)) -
          ((s * d : ℝ) : ℂ) * z1 * (z + ((d + t + m + p + u2 : ℝ) : ℂ))) /
        (z0 * z1 * z2 * z3) := by
    field_simp [hz0_ne, hz1_ne, hz2_ne, hz3_ne]
  rw [hfrac, complex_div_re_eq]
  have hns : 0 < Complex.normSq (z0 * z1 * z2 * z3) := Complex.normSq_pos.mpr hz0123
  set x0 : ℝ := z.re + m
  set x1 : ℝ := z.re + (m + u0)
  set x2 : ℝ := z.re + (m + d + g + u1 + u2)
  set x3 : ℝ := z.re + (d + t + m + p)
  have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith
  have hx1_ge : x0 ≤ x1 := by dsimp only [x0, x1]; linarith
  have hx1_pos : 0 < x1 := lt_of_lt_of_le hx0_pos hx1_ge
  have hx2_pos : 0 < x2 := by dsimp only [x2]; linarith
  have hx3_pos : 0 < x3 := by dsimp only [x3]; linarith
  have hx2_ge : d + u2 ≤ x2 := by dsimp only [x2]; linarith
  have hx3_ge : d + p ≤ x3 := by dsimp only [x3]; linarith
  have hs_le1 : s ≤ 1 := by nlinarith
  have hsx1_le : s * x1 ≤ x0 := by
    have hzx : s * z.re ≤ z.re := mul_le_of_le_one_left hz hs_le1
    dsimp only [x0, x1]; linarith
  have hsx0_le : s * x0 ≤ x1 := by
    have : s * x0 ≤ x0 := mul_le_of_le_one_left hx0_pos.le hs_le1
    linarith
  have hzm : (z + ((d + t + m + p + u2 : ℝ) : ℂ)) = ⟨x3 + u2, z.im⟩ := Complex.ext (by
    dsimp only [x3]; simp only [Complex.add_re, Complex.ofReal_re]; ring) (by simp)
  have hz0c : z0 = ⟨x0, z.im⟩ := Complex.ext h0.1 h0.2.1
  have hz1c : z1 = ⟨x1, z.im⟩ := Complex.ext h1.1 h1.2.1
  have hz2c : z2 = ⟨x2, z.im⟩ := Complex.ext h2.1 h2.2.1
  have hz3c : z3 = ⟨x3, z.im⟩ := Complex.ext h3.1 h3.2.1
  have hz0123_c :
      ({ re := x0, im := z.im } : ℂ) * { re := x1, im := z.im } *
        { re := x2, im := z.im } * { re := x3, im := z.im } = z0 * z1 * z2 * z3 := by
    rw [← hz0c, ← hz1c, ← hz2c, ← hz3c]
  have hns' : 0 < Complex.normSq
      (({ re := x0, im := z.im } : ℂ) * { re := x1, im := z.im } *
        { re := x2, im := z.im } * { re := x3, im := z.im }) := by
    rw [hz0123_c]; exact hns
  rw [hz0c, hz1c, hz2c, hz3c, hzm, complex_re_B1_num_eq]
  have h_p1 : 0 ≤ x1 * x2 - d * s * x0 := by
    have hds : d * (s * x0) ≤ x2 * x1 := mul_le_mul (by linarith) hsx0_le (by positivity) hx2_pos.le
    linarith
  have h_p2 : 0 ≤ x0 * x2 - d * s * x1 := by
    have hds : d * (s * x1) ≤ x2 * x0 := mul_le_mul (by linarith) hsx1_le (by positivity) hx2_pos.le
    linarith
  have h_core : 0 ≤ x2 * x3 - p * u2 - d * (x3 + u2) := by
    have ha : 0 ≤ x2 - (d + u2) := sub_nonneg.mpr hx2_ge
    have hb : 0 ≤ x3 - (d + p) := sub_nonneg.mpr hx3_ge
    have hmul : 0 ≤ (x2 - (d + u2)) * (x3 - (d + p)) := mul_nonneg ha hb
    have hdp : 0 ≤ (x2 - (d + u2)) * (d + p) := mul_nonneg ha (by positivity)
    have hu2b : 0 ≤ u2 * (x3 - (d + p)) := mul_nonneg hu2 hb
    have hid : x2 * x3 - p * u2 - d * (x3 + u2) =
        (x2 - (d + u2)) * (x3 - (d + p)) + (x2 - (d + u2)) * (d + p) +
          u2 * (x3 - (d + p)) := by ring
    rw [hid]; linarith
  have h_p3 : 0 ≤ x1 * x2 * x3 - p * u2 * x1 - d * s * x0 * x3 - d * s * u2 * x0 := by
    have hmul : d * (s * x0) * (x3 + u2) ≤ d * x1 * (x3 + u2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx0_le hd) (by positivity)
    have hxc : 0 ≤ x1 * (x2 * x3 - p * u2 - d * (x3 + u2)) := mul_nonneg hx1_pos.le h_core
    linarith
  have h_p4 : 0 ≤ x0 * x2 * x3 - p * u2 * x0 - d * s * x1 * (x3 + u2) := by
    have hmul : d * (s * x1) * (x3 + u2) ≤ d * x0 * (x3 + u2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx1_le hd) (by positivity)
    have hxc : 0 ≤ x0 * (x2 * x3 - p * u2 - d * (x3 + u2)) := mul_nonneg hx0_pos.le h_core
    linarith
  refine div_nonneg ?_ hns'.le
  have hc4 : 0 ≤ d * s * u2 * x0 + d * s * u2 * x2 + d * s * u2 * x3 +
      x2 * (x1 * x2 - d * s * x0) + d * s * x1 ^ 2 + d * s * x3 ^ 2 +
      p * u2 * x1 + p * u2 * x2 + p * u2 * x3 + x0 ^ 2 * x1 + x1 * x3 ^ 2 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
        (mul_nonneg hx2_pos.le h_p1)) (by positivity)) (by positivity)) (by positivity))
      (by positivity)) (by positivity)) (by positivity)) (by positivity)
  have hc2 : 0 ≤ x2 * x3 * (x1 * x2 * x3 - p * u2 * x1 - d * s * x0 * x3 - d * s * u2 * x0) +
      x0 * x1 * x2 * (x0 * x2 - d * s * x1) +
      d * s * u2 * x0 * x1 ^ 2 + d * s * u2 * x1 ^ 2 * x2 +
      d * s * u2 * x1 ^ 2 * x3 + d * s * x1 ^ 2 * x3 ^ 2 +
      p * u2 * x0 ^ 2 * x1 + p * u2 * x0 ^ 2 * x2 + p * u2 * x0 ^ 2 * x3 +
      x0 ^ 2 * x1 * x3 ^ 2 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hx2_pos.le hx3_pos.le) h_p3)
        (mul_nonneg (mul_nonneg (mul_nonneg hx0_pos.le hx1_pos.le) hx2_pos.le) h_p2))
        (by positivity)) (by positivity)) (by positivity)) (by positivity))
      (by positivity)) (by positivity)) (by positivity)) (by positivity)
  have ht6 : 0 ≤ (d * s + x1) * (z.im ^ 2) ^ 3 := by positivity
  have ht4 := mul_nonneg hc4 (sq_nonneg (z.im ^ 2))
  have ht2 := mul_nonneg hc2 (sq_nonneg z.im)
  have ht0 : 0 ≤ x0 * x1 * x2 * x3 * (x0 * x2 * x3 - p * u2 * x0 - d * s * x1 * (x3 + u2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx0_pos.le hx1_pos.le) hx2_pos.le)
      hx3_pos.le) h_p4
  exact add_nonneg (add_nonneg (add_nonneg ht6 ht4) ht2) ht0

private lemma real_part_Tinf_nonneg {k1 k2 b2a1 : ℝ} {z : ℂ} (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hb : b2a1 ≤ k1 * k2) (hz : 0 ≤ z.re) :
    0 ≤ (z + (k1 : ℂ) - (b2a1 : ℂ) / (z + (k2 : ℂ))).re := by
  have h2 := complex_abs_add_real_pos hk2 hz
  have hdiv : (z + (k1 : ℂ) - (b2a1 : ℂ) / (z + (k2 : ℂ))).re =
      (z.re + k1) - b2a1 * (z.re + k2) / Complex.normSq (z + (k2 : ℂ)) := by
    rw [Complex.sub_re, complex_div_re_eq]
    have hc : ((b2a1 : ℂ) * starRingEnd ℂ (z + (k2 : ℂ))).re = b2a1 * (z.re + k2) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, Complex.add_re, zero_mul, sub_zero]
    simp only [Complex.add_re, Complex.ofReal_re, hc]
  rw [hdiv]
  have hns : 0 < Complex.normSq (z + (k2 : ℂ)) := Complex.normSq_pos.mpr h2.2.2.2
  have hns_ge : (z.re + k2) ^ 2 ≤ Complex.normSq (z + (k2 : ℂ)) := by
    rw [Complex.normSq_apply, h2.1, h2.2.1]; nlinarith [sq_nonneg z.im]
  have hnum : b2a1 * (z.re + k2) ≤ (z.re + k1) * Complex.normSq (z + (k2 : ℂ)) := by
    have h1 : b2a1 * (z.re + k2) ≤ (k1 * k2) * (z.re + k2) :=
      mul_le_mul_of_nonneg_right hb h2.2.2.1.le
    have h2' : (k1 * k2) * (z.re + k2) ≤ (z.re + k1) * (z.re + k2) ^ 2 := by
      have hz2 := sq_nonneg (z.re + k2)
      nlinarith [mul_nonneg hz hk2.le, sq_nonneg z.re]
    have h3 : (z.re + k1) * (z.re + k2) ^ 2 ≤ (z.re + k1) * Complex.normSq (z + (k2 : ℂ)) :=
      mul_le_mul_of_nonneg_left hns_ge (by positivity)
    linarith
  exact sub_nonneg.mpr ((div_le_iff₀ hns).mpr hnum)

private lemma humanBlockEndemic_eq (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) :
    let Nh := totalHuman xStar
    let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
    let s := sh xStar / Nh
    humanBlockEndemic p α u xStar =
      !![-(φh * (1 - s) + p.μh ^ α + u 0), φh * s,
          -p.β2 ^ α * s + φh * s, p.φ ^ α + φh * s, φh * s;
        φh * (1 - s), -(φh * s + k1 p α), p.β2 ^ α * s - φh * s,
          -(φh * s), -(φh * s);
        0, p.α1 ^ α, -k2 p α u, 0, 0;
        0, p.α2 ^ α, u 2, -k3 p α, 0;
        u 0, 0, p.γ ^ α + u 1, p.τ ^ α, -p.μh ^ α] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [humanBlockEndemic, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv] <;>
    simp [jacobianEndemic_apply]

private lemma humanBlockEndemic_eval_rows {p : MonkeypoxRates} {α : ℝ} {u : Fin 3 → ℝ}
    {xStar : EuclideanSpace ℝ (Fin 8)} {z : ℂ} {v : Fin 5 → ℂ}
    (hv : ∀ i : Fin 5,
      z * v i - ∑ j : Fin 5, ((humanBlockEndemic p α u xStar i j : ℝ) : ℂ) * v j = 0) :
    let Nh := totalHuman xStar
    let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
    let s := sh xStar / Nh
    (z + ((k2 p α u : ℝ) : ℂ)) * v 2 = ((p.α1 ^ α : ℝ) : ℂ) * v 1 ∧
    (z + ((k3 p α : ℝ) : ℂ)) * v 3 = ((p.α2 ^ α : ℝ) : ℂ) * v 1 + ((u 2 : ℝ) : ℂ) * v 2 ∧
    (z + ((p.μh ^ α : ℝ) : ℂ)) * (v 0 + v 1 + v 2 + v 3 + v 4) =
      -(((p.δh ^ α : ℝ) : ℂ) * (v 2 + v 3)) ∧
    (z + ((p.μh ^ α + u 0 : ℝ) : ℂ)) * v 0 =
      ((p.φ ^ α : ℝ) : ℂ) * v 3 - (z + ((k1 p α : ℝ) : ℂ)) * v 1 ∧
    (z + ((k1 p α : ℝ) : ℂ)) * v 1 - ((p.β2 ^ α * s : ℝ) : ℂ) * v 2 +
      ((φh : ℝ) : ℂ) * (-v 0 + ((s : ℝ) : ℂ) * (v 0 + v 1 + v 2 + v 3 + v 4)) = 0 := by
  intro Nh φh s
  have h0e := hv 0; have h1e := hv 1; have h2e := hv 2; have h3e := hv 3; have h4e := hv 4
  rw [humanBlockEndemic_eq] at h0e h1e h2e h3e h4e
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at h0e h1e h2e h3e h4e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast at h2e ⊢; linear_combination h2e
  · push_cast at h3e ⊢; linear_combination h3e
  · rw [k1_apply] at h1e
    rw [k2_apply] at h2e
    rw [k3_apply] at h3e
    push_cast at h0e h1e h2e h3e h4e ⊢
    linear_combination h0e + h1e + h2e + h3e + h4e
  · push_cast at h0e h1e ⊢; linear_combination h0e + h1e
  · push_cast at h1e ⊢; dsimp only [φh, s, Nh]; push_cast; linear_combination h1e

private lemma humanBlock_eig_absurd
    {m α1 α2 φ τ γ δh β2 φh s u0 u1 u2 : ℝ}
    (hm : 0 < m) (hα1 : 0 < α1) (hα2 : 0 < α2) (hφ : 0 ≤ φ) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (hδh : 0 ≤ δh) (hφh : 0 < φh) (hs : 0 ≤ s) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hs_bound : s * (m + u0) ≤ m)
    (hb2sa1 : β2 * s * α1 ≤ (α1 + α2 + m) * (m + δh + γ + u1 + u2))
    {z : ℂ} (hre : 0 ≤ z.re) {v : Fin 5 → ℂ} (hv_ne : v ≠ 0)
    (hrow2 : (z + ((m + δh + γ + u1 + u2 : ℝ) : ℂ)) * v 2 = (α1 : ℂ) * v 1)
    (hrow3 : (z + ((φ + τ + m + δh : ℝ) : ℂ)) * v 3 = (α2 : ℂ) * v 1 + (u2 : ℂ) * v 2)
    (hrowSum : (z + (m : ℂ)) * (v 0 + v 1 + v 2 + v 3 + v 4) = -((δh : ℂ) * (v 2 + v 3)))
    (hrow01 : (z + ((m + u0 : ℝ) : ℂ)) * v 0 =
      (φ : ℂ) * v 3 - (z + ((α1 + α2 + m : ℝ) : ℂ)) * v 1)
    (hrow1 : (z + ((α1 + α2 + m : ℝ) : ℂ)) * v 1 - ((β2 * s : ℝ) : ℂ) * v 2 +
      (φh : ℂ) * (-v 0 + (s : ℂ) * (v 0 + v 1 + v 2 + v 3 + v 4)) = 0) : False := by
  let k1v : ℝ := α1 + α2 + m
  let k2v : ℝ := m + δh + γ + u1 + u2
  let k3v : ℝ := φ + τ + m + δh
  have hk1 : 0 < k1v := by dsimp [k1v]; linarith
  have hk2 : 0 < k2v := by dsimp [k2v]; linarith
  have hk3 : 0 < k3v := by dsimp [k3v]; linarith
  have h0ne := (complex_abs_add_real_pos hm hre).2.2.2
  have h1ne := (complex_abs_add_real_pos (by linarith : 0 < m + u0) hre).2.2.2
  have h2ne := (complex_abs_add_real_pos hk2 hre).2.2.2
  have h3ne := (complex_abs_add_real_pos hk3 hre).2.2.2
  set z0 : ℂ := z + (m : ℂ)
  set z1 : ℂ := z + ((m + u0 : ℝ) : ℂ)
  set z2 : ℂ := z + (k2v : ℂ)
  set z3 : ℂ := z + (k3v : ℂ)
  have hz0_ne : z0 ≠ 0 := by simpa only [z0] using h0ne
  have hz1_ne : z1 ≠ 0 := by simpa only [z1] using h1ne
  have hz2_ne : z2 ≠ 0 := by simpa only [z2, k2v] using h2ne
  have hz3_ne : z3 ≠ 0 := by simpa only [z3, k3v] using h3ne
  have hv1_ne : v 1 ≠ 0 := by
    intro hv1
    rw [hv1, mul_zero] at hrow2
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hrow2).resolve_left hz2_ne
    rw [hv1, hv2, mul_zero, mul_zero, add_zero] at hrow3
    have hv3 : v 3 = 0 := (mul_eq_zero.mp hrow3).resolve_left hz3_ne
    rw [hv1, hv3, mul_zero, mul_zero, sub_zero] at hrow01
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hrow01).resolve_left hz1_ne
    rw [hv0, hv1, hv2, hv3, zero_add, zero_add, zero_add, zero_add, mul_zero, neg_zero]
      at hrowSum
    have hv4 : v 4 = 0 := (mul_eq_zero.mp hrowSum).resolve_left hz0_ne
    apply hv_ne; ext i; fin_cases i <;> assumption
  have hv2_eq : v 2 = ((α1 : ℂ) / z2) * v 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff hz2_ne]; linear_combination hrow2
  have hv3_eq : v 3 = (((α2 : ℂ) * z2 + ((α1 * u2 : ℝ) : ℂ)) / (z2 * z3)) * v 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hz2_ne hz3_ne)]
    have hmul3 : z3 * (z2 * v 3) = z2 * ((α2 : ℂ) * v 1 + (u2 : ℂ) * v 2) := by
      rw [← mul_assoc, mul_comm z3 z2, mul_assoc]; linear_combination z2 * hrow3
    rw [hv2_eq] at hmul3
    calc v 3 * (z2 * z3) = z3 * (z2 * v 3) := by ring
      _ = z2 * ((α2 : ℂ) * v 1 + (u2 : ℂ) * (((α1 : ℂ) / z2) * v 1)) := hmul3
      _ = ((α2 : ℂ) * z2 + ((α1 * u2 : ℝ) : ℂ)) * v 1 := by
          field_simp [hz2_ne]; push_cast; ring
  have hNv_eq : v 0 + v 1 + v 2 + v 3 + v 4 =
      (-((δh : ℂ) / z0) *
        ((α1 : ℂ) / z2 + (((α2 : ℂ) * z2 + ((α1 * u2 : ℝ) : ℂ)) / (z2 * z3)))) * v 1 := by
    have hmul : z0 * (v 0 + v 1 + v 2 + v 3 + v 4) =
        z0 * ((-((δh : ℂ) / z0) *
          ((α1 : ℂ) / z2 + (((α2 : ℂ) * z2 + ((α1 * u2 : ℝ) : ℂ)) / (z2 * z3)))) * v 1) := by
      rw [hrowSum, hv2_eq, hv3_eq]
      field_simp [hz0_ne, hz2_ne, hz3_ne]
    exact mul_left_cancel₀ hz0_ne hmul
  have hv0_eq : v 0 =
      (((φ : ℂ) * (((α2 : ℂ) * z2 + ((α1 * u2 : ℝ) : ℂ)) / (z2 * z3)) -
        (z + (k1v : ℂ))) / z1) * v 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff hz1_ne]
    calc v 0 * z1 = z1 * v 0 := by ring
      _ = (φ : ℂ) * v 3 - (z + (k1v : ℂ)) * v 1 := hrow01
      _ = _ := by rw [hv3_eq]; ring
  let B0 : ℂ := z0 / z1
  let B2 : ℂ := (z + ((m + δh + τ : ℝ) : ℂ)) / (z1 * z3) - ((s * δh : ℝ) : ℂ) / (z0 * z3)
  let B1 : ℂ := (1 - ((φ * u2 : ℝ) : ℂ) / (z2 * z3)) / z1 -
      ((s * δh : ℝ) : ℂ) * (z + ((δh + τ + m + φ + u2 : ℝ) : ℂ)) / (z0 * z2 * z3)
  let Tinf : ℂ := z + (k1v : ℂ) - ((β2 * s * α1 : ℝ) : ℂ) / z2
  have hsum_zero :
      (Tinf + (φh : ℂ) * (B0 + (α2 : ℂ) * B2 + (α1 : ℂ) * B1)) * v 1 = 0 := by
    have hdecomp : -v 0 + (s : ℂ) * (v 0 + v 1 + v 2 + v 3 + v 4) =
        (B0 + (α2 : ℂ) * B2 + (α1 : ℂ) * B1) * v 1 := by
      rw [hNv_eq, hv0_eq]
      dsimp only [B0, B2, B1]
      have hz1' : z1 = z0 + (u0 : ℂ) := by dsimp only [z0, z1]; push_cast; ring
      have hz2' : z2 = z0 + ((δh + γ + u1 + u2 : ℝ) : ℂ) := by
        dsimp only [z0, z2, k2v]; push_cast; ring
      have hz3' : z3 = z0 + ((φ + δh + τ : ℝ) : ℂ) := by
        dsimp only [z0, z3, k3v]; push_cast; ring
      have hzm' : z + ((m + δh + τ : ℝ) : ℂ) = z0 + ((δh + τ : ℝ) : ℂ) := by
        dsimp only [z0]; push_cast; ring
      have hzu' : z + ((δh + τ + m + φ + u2 : ℝ) : ℂ) = z0 + ((δh + τ + φ + u2 : ℝ) : ℂ) := by
        dsimp only [z0]; push_cast; ring
      field_simp [hz0_ne, hz1_ne, hz2_ne, hz3_ne]
      rw [hzm', hzu', hz1', hz2', hz3']
      dsimp only [z0, k1v]
      push_cast
      ring
    have hlin : Tinf * v 1 = (z + (k1v : ℂ)) * v 1 - ((β2 * s : ℝ) : ℂ) * v 2 := by
      dsimp only [Tinf]; rw [hv2_eq]; field_simp [hz2_ne]; push_cast; ring
    rw [add_mul, hlin, mul_assoc (φh : ℂ), ← hdecomp]
    exact hrow1
  have hchar_eq : Tinf + (φh : ℂ) * (B0 + (α2 : ℂ) * B2 + (α1 : ℂ) * B1) = 0 :=
    (mul_eq_zero.mp hsum_zero).resolve_right hv1_ne
  have hTinf_re : 0 ≤ Tinf.re := real_part_Tinf_nonneg hk1 hk2 hb2sa1 hre
  have hB0_re : 0 < B0.re := by dsimp only [B0, z0, z1]; exact real_part_B0_pos hm hu0 hre
  have hB2_re : 0 ≤ B2.re := by
    have hz3' : z3 = z + ((δh + τ + m + φ : ℝ) : ℂ) := by
      dsimp only [z3, k3v]; push_cast; ring
    have hB2_eq : B2 = (z + ((m + δh + τ : ℝ) : ℂ)) /
          ((z + ((m + u0 : ℝ) : ℂ)) * (z + ((δh + τ + m + φ : ℝ) : ℂ))) -
        ((s * δh : ℝ) : ℂ) / ((z + (m : ℂ)) * (z + ((δh + τ + m + φ : ℝ) : ℂ))) := by
      dsimp only [B2, z0, z1]; rw [hz3']
    rw [hB2_eq]
    exact real_part_B2_nonneg hm hu0 hδh hτ hφ hs hs_bound hre
  have hB1_re : 0 ≤ B1.re := by
    have hz2' : z2 = z + ((m + δh + γ + u1 + u2 : ℝ) : ℂ) := by
      dsimp only [z2, k2v]
    have hz3' : z3 = z + ((δh + τ + m + φ : ℝ) : ℂ) := by
      dsimp only [z3, k3v]; push_cast; ring
    have hB1_eq : B1 = (1 - ((φ * u2 : ℝ) : ℂ) /
            ((z + ((m + δh + γ + u1 + u2 : ℝ) : ℂ)) * (z + ((δh + τ + m + φ : ℝ) : ℂ)))) /
          (z + ((m + u0 : ℝ) : ℂ)) -
        ((s * δh : ℝ) : ℂ) * (z + ((δh + τ + m + φ + u2 : ℝ) : ℂ)) /
          ((z + (m : ℂ)) * (z + ((m + δh + γ + u1 + u2 : ℝ) : ℂ)) *
            (z + ((δh + τ + m + φ : ℝ) : ℂ))) := by
      dsimp only [B1, z0, z1]; rw [hz2', hz3']
    rw [hB1_eq]
    exact real_part_B1_nonneg hm hu0 hδh hτ hφ hγ hu1 hu2 hs hs_bound hre
  have hsum_re_pos :
      0 < (Tinf + (φh : ℂ) * (B0 + (α2 : ℂ) * B2 + (α1 : ℂ) * B1)).re := by
    have hre1 : (Tinf + (φh : ℂ) * (B0 + (α2 : ℂ) * B2 + (α1 : ℂ) * B1)).re =
        Tinf.re + φh * (B0.re + α2 * B2.re + α1 * B1.re) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre1]
    have hbr : 0 < B0.re + α2 * B2.re + α1 * B1.re := by
      have h2 := mul_nonneg hα2.le hB2_re
      have h1 := mul_nonneg hα1.le hB1_re
      linarith
    have hmul : 0 < φh * (B0.re + α2 * B2.re + α1 * B1.re) := mul_pos hφh hbr
    linarith
  rw [hchar_eq, Complex.zero_re] at hsum_re_pos
  exact hsum_re_pos.false

/-- Unconditional Hurwitz stability of the full $5 \times 5$ human endemic Jacobian block
`humanBlockEndemic` for positive rates, arbitrary nonnegative controls $u_1, u_2, u_3 \ge 0$, and
any nonnegative equilibrium $x^* \in \Omega$ with $S_{h*} > 0$ and $E_{h*} > 0$. -/
theorem isHurwitzStable_humanBlockEndemic_of_equilibrium {p : MonkeypoxRates}
    (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    {xStar : EuclideanSpace ℝ (Fin 8)} (hx : xStar ∈ nonnegRegion)
    (hsh : 0 < sh xStar) (heh : 0 < eh xStar)
    (_hsh0 : sh (controlledDrift p α u xStar) = 0)
    (heh0 : eh (controlledDrift p α u xStar) = 0)
    (hih0 : ih (controlledDrift p α u xStar) = 0)
    (hqh0 : qh (controlledDrift p α u xStar) = 0)
    (hrh0 : rh (controlledDrift p α u xStar) = 0) :
    (humanBlockEndemic p α u xStar).IsHurwitzStable := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hμh := hp.μh_rpow_pos α
  have hα1 := hp.α1_rpow_pos α; have hα2 := hp.α2_rpow_pos α
  have hφ := hp.φ_rpow_pos α; have hτ := hp.τ_rpow_pos α
  have hγ := hp.γ_rpow_pos α; have hδh := hp.δh_rpow_pos α
  have hβ1 := hp.β1_rpow_pos α; have hβ2 := hp.β2_rpow_pos α
  rw [mem_nonnegRegion_iff, mem_humanNonnegRegion_iff, mem_rodentNonnegRegion_iff] at hx
  rcases hx with ⟨⟨_, _, hih_nn, hqh_nn, hrh_nn⟩, ⟨_, _, hir_nn⟩⟩
  have hNh_pos : 0 < totalHuman xStar := by rw [totalHuman_apply]; linarith
  let Nh := totalHuman xStar
  let φh := (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh
  let s := sh xStar / Nh
  have hs_pos : 0 < s := div_pos hsh hNh_pos
  have heq_eh : φh * sh xStar = k1 p α * eh xStar := by
    have h := eh_controlledDrift p α u xStar
    rw [heh0, ← k1_apply] at h
    have h0 := sub_eq_zero.mp h.symm
    dsimp only [φh, Nh]; linear_combination h0
  have hφh : 0 < φh := by
    have : 0 < φh * sh xStar := by rw [heq_eh]; positivity
    exact (mul_pos_iff_of_pos_right hsh).mp this
  have heq_ih : p.α1 ^ α * eh xStar = k2 p α u * ih xStar := by
    have h := ih_controlledDrift p α u xStar
    rw [hih0] at h
    have hsub := sub_eq_zero.mp h.symm
    rw [k2_apply]; linarith
  have heq_qh : p.α2 ^ α * eh xStar + u 2 * ih xStar = k3 p α * qh xStar := by
    have h := qh_controlledDrift p α u xStar
    rw [hqh0] at h; rw [k3_apply]; linarith
  have heq_rh : (p.γ ^ α + u 1) * ih xStar + p.τ ^ α * qh xStar + u 0 * sh xStar =
      p.μh ^ α * rh xStar := by
    have h := rh_controlledDrift p α u xStar
    rw [hrh0] at h; linarith
  have hs_bound : s * (p.μh ^ α + u 0) ≤ p.μh ^ α := by
    have h_sh_u0 : u 0 * sh xStar ≤ p.μh ^ α * rh xStar := by
      linarith [mul_nonneg (by positivity : 0 ≤ p.γ ^ α + u 1) hih_nn, mul_nonneg hτ.le hqh_nn]
    have h_mul : s * (p.μh ^ α + u 0) * Nh = p.μh ^ α * sh xStar + u 0 * sh xStar := by
      dsimp only [s, Nh]; field_simp [hNh_pos.ne']
    have h_rhs : p.μh ^ α * sh xStar + u 0 * sh xStar ≤ p.μh ^ α * Nh := by
      dsimp only [Nh]; rw [totalHuman_apply]
      have h1 : 0 ≤ p.μh ^ α * eh xStar := mul_nonneg hμh.le heh.le
      have h2 : 0 ≤ p.μh ^ α * ih xStar := mul_nonneg hμh.le hih_nn
      have h3 : 0 ≤ p.μh ^ α * qh xStar := mul_nonneg hμh.le hqh_nn
      linarith
    have h_le_div : s * (p.μh ^ α + u 0) ≤ (p.μh ^ α * Nh) / Nh :=
      (le_div_iff₀ hNh_pos).mpr (by linarith)
    exact h_le_div.trans_eq (mul_div_cancel_right₀ _ hNh_pos.ne')
  have hb2sa1 : p.β2 ^ α * s * p.α1 ^ α ≤ k1 p α * k2 p α u := by
    have h_b2 : p.β2 ^ α * ih xStar ≤ φh * Nh := by
      dsimp only [φh, Nh]
      rw [div_mul_cancel₀ _ hNh_pos.ne']
      linarith [mul_nonneg hβ1.le hir_nn]
    have h_mul : p.β2 ^ α * s * p.α1 ^ α * (eh xStar * Nh) =
        p.β2 ^ α * (p.α1 ^ α * eh xStar) * sh xStar := by
      dsimp only [s, Nh]; field_simp [hNh_pos.ne']
    have h_le1 : p.β2 ^ α * (p.α1 ^ α * eh xStar) * sh xStar =
        k2 p α u * (p.β2 ^ α * ih xStar) * sh xStar := by
      rw [heq_ih]; ring
    have h_le2 : k2 p α u * (p.β2 ^ α * ih xStar) * sh xStar ≤
        k2 p α u * (φh * Nh) * sh xStar := by gcongr
    have h_le3 : k2 p α u * (φh * Nh) * sh xStar =
        k1 p α * k2 p α u * (eh xStar * Nh) := by
      calc k2 p α u * (φh * Nh) * sh xStar
          = k2 p α u * (φh * sh xStar) * Nh := by ring
        _ = k2 p α u * (k1 p α * eh xStar) * Nh := by rw [heq_eh]
        _ = k1 p α * k2 p α u * (eh xStar * Nh) := by ring
    exact le_of_mul_le_mul_right (by linarith) (mul_pos heh hNh_pos)
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  by_contra hre
  push Not at hre
  have hdet : (Matrix.scalar (Fin 5) z -
      (humanBlockEndemic p α u xStar).map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map]
    simpa only [Polynomial.eval₂_at_apply, Polynomial.aeval_def] using hz
  obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hv_eval : ∀ i : Fin 5,
      z * v i - ∑ j : Fin 5, ((humanBlockEndemic p α u xStar i j : ℝ) : ℂ) * v j = 0 :=
    fun i ↦ by
      have h := congrFun hv_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.map_apply, Complex.coe_algebraMap, Pi.zero_apply, sub_mul,
        ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at h
      exact h
  obtain ⟨hrow2, hrow3, hrowSum, hrow01, hrow1⟩ := humanBlockEndemic_eval_rows hv_eval
  rw [k2_apply] at hrow2
  rw [k3_apply] at hrow3
  rw [k1_apply] at hrow01 hrow1
  have hb2sa1' : p.β2 ^ α * s * p.α1 ^ α ≤
      (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2) := by
    rw [← k1_apply, ← k2_apply]; exact hb2sa1
  exact humanBlock_eig_absurd hμh hα1 hα2 hφ.le hτ.le hγ.le hδh.le hφh hs_pos.le
    hu0 hu1 hu2 hs_bound hb2sa1' hre hv_ne hrow2 hrow3 hrowSum hrow01 hrow1

/-- Unconditional Hurwitz stability of `jacobianEndemic` for positive rates, arbitrary
nonnegative controls $u_1, u_2, u_3 \ge 0$, and any interior equilibrium $x^* \in \mathrm{interior}$
of `controlledDrift`. -/
theorem isHurwitzStable_jacobianEndemic_of_equilibrium {p : MonkeypoxRates}
    (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    {xStar : EuclideanSpace ℝ (Fin 8)} (hx : xStar ∈ positiveInteriorRegion)
    (heq : controlledDrift p α u xStar = 0) :
    (jacobianEndemic p α u xStar).IsHurwitzStable := by
  have hx_nn := positiveInteriorRegion_subset_nonnegRegion hx
  rcases mem_positiveInteriorRegion_iff.mp hx with ⟨hsh, heh, _, _, _, hsr, her, hir⟩
  have hhum := isHurwitzStable_humanBlockEndemic_of_equilibrium hp α hu0 hu1 hu2 hx_nn hsh heh
    (by rw [heq, sh_zero]) (by rw [heq, eh_zero]) (by rw [heq, ih_zero])
    (by rw [heq, qh_zero]) (by rw [heq, rh_zero])
  have hrod := isHurwitzStable_rodentBlockEndemic_of_equilibrium hp α u hsr her hir
    (by rw [heq, er_zero]) (by rw [heq, ir_zero])
  rw [isHurwitzStable_mul_iff _ _ _ (charpoly_jacobianEndemic p α u xStar)]
  exact ⟨Matrix.isHurwitzStable_iff.mp hhum, Matrix.isHurwitzStable_iff.mp hrod⟩

/-- Unconditional nonlinear local asymptotic stability of `controlledDrift` at any interior
endemic equilibrium $x^*$ for arbitrary nonnegative controls $u_1, u_2, u_3 \ge 0$. -/
theorem endemic_locallyAsymptoticallyStable_of_equilibrium {p : MonkeypoxRates}
    (hp : p.IsPositive) {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    {xStar : EuclideanSpace ℝ (Fin 8)} (hx : xStar ∈ positiveInteriorRegion)
    (heq : controlledDrift p α u xStar = 0) :
    IsLocallyAsymptoticallyStableABC α B (controlledDrift p α u) xStar := by
  have hNh : totalHuman xStar ≠ 0 := (totalHuman_pos_of_mem_positiveInteriorRegion hx).ne'
  have hNr : totalRodent xStar ≠ 0 := (totalRodent_pos_of_mem_positiveInteriorRegion hx).ne'
  have hhurw := isHurwitzStable_jacobianEndemic_of_equilibrium hp α hu0 hu1 hu2 hx heq
  exact isLocallyAsymptoticallyStableABC_of_AB
    (hhurw.isLocallyAsymptoticallyStableAB hα0 hα1 hB heq (contDiffAt_controlledDrift p α u hNh hNr)
      (hasFDerivAt_controlledDrift p α u hNh hNr).fderiv)

/-- Unconditional existence and nonlinear local asymptotic stability of a positive interior endemic
equilibrium whenever $p.\mathrm{IsPositive}$, $0 < \alpha < 1$, $B > 0$, $u_1, u_2, u_3 \ge 0$, and
$R_{0,r} > 1$. -/
theorem exists_endemic_locallyAsymptoticallyStable {p : MonkeypoxRates} (hp : p.IsPositive)
    {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0)
    (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) (hR0r : 1 < R0Rodent p α) :
    ∃ xStar ∈ positiveInteriorRegion,
      controlledDrift p α u xStar = 0 ∧
      (jacobianEndemic p α u xStar).IsHurwitzStable ∧
      IsLocallyAsymptoticallyStableABC α B (controlledDrift p α u) xStar := by
  obtain ⟨φh, _, φr, _, hx_mem, heq⟩ :=
    exists_positive_endemic_equilibrium hp α hu0 hu1 hu2 hR0r
  exact ⟨repairedEndemicPoint p α u φh φr, hx_mem, heq,
    isHurwitzStable_jacobianEndemic_of_equilibrium hp α hu0 hu1 hu2 hx_mem heq,
    endemic_locallyAsymptoticallyStable_of_equilibrium hp hα0 hα1 hB hu0 hu1 hu2 hx_mem heq⟩

end Papers.arxiv_2602_13208
