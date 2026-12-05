module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_29756.LambertW

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cost Optimization, Repaired Monotonicity Lemma, and Exact Stationarity (Appendix C.1–C.3)

This file formalizes the exact resource-cost optimization framework of Appendix C
(`main.tex:655-763`) of *Pathwise Random Hamiltonian Simulation* (`arXiv:2608.29756`):

1. **Constraint reduction (`eq:cost`, `eq:accEq`, `eq:omega`, `eq:NofM`)**: exact equivalence
   between the accuracy constraint `ε = (2 Λ T)^{M+1} / (Γ(M + 2) N^M) · e^{2 Λ T / N}` and
   `N = N(M) = 2 Λ T / (M W₀(ω(M)))`, plus monotonicity in `N` confirming that minimizing cost
   saturates the inequality `eq:accbound`.
2. **Counterexamples and sharp repair for Lemma 1 (`lem:monotone`, `main.tex:714-726`)**:
   - Unqualified "`N(M)` is strictly decreasing in `M`" fails both in the small-`N` regime
     (`Λ T = 1/1000`, `ε = 1/4` gives `N(1) < 1/2000 < N(2)`) and even with `N(1) > 1` when `ε`
     is unphysically large (`Λ T = 11/2`, `ε = 2 · 10⁶` gives `1 < N(1) < 11/10 < N(2)`).
   - Under the sharp physical threshold `0 < ε < 2 e²` (covering all `ε ∈ (0, 2]`) and
     `N(1) ≥ 1`, we prove `N'(M) < 0` wherever `N(M) ≥ 1`, existence and uniqueness of
     `M_max ≥ 1` solving `eq:Mmaxeq`, exact feasible set `{M ≥ 1 | N(M) ≥ 1} = [1, M_max]`, and
     strict antitonicity of `N` on `[1, M_max]`.
3. **Proposition 1 (`prop:exact`, `main.tex:745-756`)**: exact derivative of `log C(N(M), M)`,
   equivalence of stationarity with `eq:eqA`, and existence/characterization of global minimizers
   on `[1, M_max]`.

## Main definitions

- `Papers.arxiv_2608_29756.totalCost`: `C(N, M) = N M η^{N (M - 1)}` (`eq:cost`).
- `Papers.arxiv_2608_29756.runCost`: `C_run(N, M) = N M` (`main.tex:709`).
- `Papers.arxiv_2608_29756.accRHS`: accuracy RHS `(2 Λ T)^{M+1} / (Γ(M + 2) N^M) e^{2 Λ T / N}`.
- `Papers.arxiv_2608_29756.omegaParam`: `ω(M) = (1/M) (Γ(M + 2) ε / (2 Λ T))^{1/M}` (`eq:omega`).
- `Papers.arxiv_2608_29756.segmentsN`: `N(M) = 2 Λ T / (M W₀(ω(M)))` (`eq:NofM`).
- `Papers.arxiv_2608_29756.stationarityEq`: exact stationarity equation `eq:eqA`
  (`main.tex:736-738`).

## Main results

- `Papers.arxiv_2608_29756.accRHS_eq_iff_eq_segmentsN`: exact Lambert-`W₀` reduction.
- `Papers.arxiv_2608_29756.counterexample_lem_monotone_small_N`,
  `Papers.arxiv_2608_29756.counterexample_lem_monotone_large_eps`: counterexamples to
  unqualified Lemma 1.
- `Papers.arxiv_2608_29756.existsUnique_Mmax`, `Papers.arxiv_2608_29756.feasibleM_eq_Icc`,
  `Papers.arxiv_2608_29756.strictAntiOn_segmentsN_Icc`: repaired Lemma 1 (`lem:monotone`) for
  all `0 < ε < 2 e²` and `1 ≤ N(1)`.
- `Papers.arxiv_2608_29756.exact_optimum_exists_and_characterization`: Proposition 1
  (`prop:exact`).
-/

namespace Papers.arxiv_2608_29756

open Filter Real Set
open scoped Topology

public section

/-! ### Definitions (`main.tex:669-740`) -/

/-- Total resource cost `C(N, M) = N M η^{N (M - 1)}` (`main.tex:670`, Eq. `eq:cost`). -/
noncomputable def totalCost (η N M : ℝ) : ℝ :=
  N * M * η ^ (N * (M - 1))

/-- Runtime cost (number of elementary channels per shot) `C_run(N, M) = N M` (`main.tex:709`). -/
def runCost (N M : ℝ) : ℝ :=
  N * M

/-- Right-hand side of the accuracy constraint `eq:accEq` (`main.tex:684, 732`), using
`Γ(M + 2) = (M + 1)!` on real `M > 0`:
`(2 Λ T)^{M + 1} / (Γ(M + 2) N^M) · e^{2 Λ T / N}`. -/
noncomputable def accRHS (LT N M : ℝ) : ℝ :=
  (2 * LT) ^ (M + 1) / (Real.Gamma (M + 2) * N ^ M) * Real.exp (2 * LT / N)

/-- Lambert-`W₀` argument `ω(M) = (1 / M) (Γ(M + 2) ε / (2 Λ T))^{1 / M}` (`main.tex:699`,
Eq. `eq:omega`). -/
noncomputable def omegaParam (LT ε M : ℝ) : ℝ :=
  (1 / M) * ((Real.Gamma (M + 2) * ε) / (2 * LT)) ^ (1 / M)

/-- Closed-form number of segments `N(M) = 2 Λ T / (M W₀(ω(M)))` (`main.tex:704`,
Eq. `eq:NofM`). -/
noncomputable def segmentsN (LT ε M : ℝ) : ℝ :=
  (2 * LT) / (M * lambertW0 (omegaParam LT ε M))

/-- Exact interior stationarity relation `eq:eqA` (`main.tex:736-738`):
`(1/N + (M - 1) ln η)(ln(2 Λ T) - ψ(M + 2) - ln N) = (1/M + N ln η)(-(M N + 2 Λ T) / N²)`. -/
def stationarityEq (LT η N M : ℝ) : Prop :=
  (1 / N + (M - 1) * Real.log η) * (Real.log (2 * LT) - Real.digamma (M + 2) - Real.log N) =
    (1 / M + N * Real.log η) * (-(M * N + 2 * LT) / N ^ 2)

/-! ### Basic Properties and Constraint Reduction (`main.tex:680-712`) -/

/-- `ω(M) > 0` for `Λ T > 0`, `ε > 0`, `M > 0`. -/
theorem omegaParam_pos {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    0 < omegaParam LT ε M := by
  unfold omegaParam
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  exact mul_pos (div_pos one_pos hM) (Real.rpow_pos_of_pos (by positivity) _)

/-- `N(M) > 0` for `Λ T > 0`, `ε > 0`, `M > 0`. -/
theorem segmentsN_pos {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    0 < segmentsN LT ε M := by
  unfold segmentsN
  exact div_pos (by linarith) (mul_pos hM (lambertW0_pos (omegaParam_pos hLT hε hM)))

/-- `totalCost η N M > 0` for `η > 0`, `N > 0`, `M > 0`. -/
theorem totalCost_pos {η N M : ℝ} (hη : 0 < η) (hN : 0 < N) (hM : 0 < M) :
    0 < totalCost η N M := by
  unfold totalCost
  exact mul_pos (mul_pos hN hM) (Real.rpow_pos_of_pos hη _)

/-- Single-segment resource cost `C(1, M) = M · η^{M - 1}`. -/
theorem totalCost_one_left (η M : ℝ) : totalCost η 1 M = M * η ^ (M - 1) := by
  unfold totalCost; rw [one_mul, one_mul]

/-- Degenerate `η = 1` resource cost `C(N, M) = N · M`. -/
theorem totalCost_one_base (N M : ℝ) : totalCost 1 N M = N * M := by
  unfold totalCost; rw [Real.one_rpow, mul_one]

/-- Logarithm of single-segment cost `log C(1, M) = log M + (M - 1) log η`. -/
theorem log_totalCost_one_left {η M : ℝ} (hη : 0 < η) (hM : 0 < M) :
    Real.log (totalCost η 1 M) = Real.log M + (M - 1) * Real.log η := by
  rw [totalCost_one_left, Real.log_mul (ne_of_gt hM) (ne_of_gt (Real.rpow_pos_of_pos hη _)),
    Real.log_rpow hη]

/-- Total cost dominates both `N` and `η^{N (M - 1)}` when `η ≥ 1`, `N ≥ 1` or `0 < N`, `M ≥ 1`. -/
theorem le_totalCost_of_one_le {η N M : ℝ} (hη : 1 ≤ η) (hN : 0 < N) (hM : 1 ≤ M) :
    N ≤ totalCost η N M := by
  unfold totalCost
  have h1 : 1 ≤ η ^ (N * (M - 1)) := Real.one_le_rpow hη (mul_nonneg (le_of_lt hN) (by linarith))
  have h2 : N ≤ N * M := by nlinarith
  nlinarith

/-- Total cost dominates the shot-amplification factor `η^{N (M - 1)}` whenever `N · M ≥ 1`. -/
theorem rpow_le_totalCost {η N M : ℝ} (hη : 0 < η) (hNM : 1 ≤ N * M) :
    η ^ (N * (M - 1)) ≤ totalCost η N M := by
  unfold totalCost
  have hpos : 0 < η ^ (N * (M - 1)) := Real.rpow_pos_of_pos hη _
  nlinarith

/-- Positivity of `accRHS LT N M` for `Λ T, N, M > 0`. -/
theorem accRHS_pos {LT N M : ℝ} (hLT : 0 < LT) (hN : 0 < N) (hM : 0 < M) :
    0 < accRHS LT N M := by
  unfold accRHS
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Lower bound dropping `e^{2 Λ T / N} ≥ 1` from `accRHS LT N M`. -/
theorem div_le_accRHS {LT N M : ℝ} (hLT : 0 < LT) (hN : 0 < N) (hM : 0 < M) :
    (2 * LT) ^ (M + 1) / (Real.Gamma (M + 2) * N ^ M) ≤ accRHS LT N M := by
  unfold accRHS
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hexp : 1 ≤ Real.exp (2 * LT / N) := Real.one_le_exp (by positivity)
  have hpos : 0 ≤ (2 * LT) ^ (M + 1) / (Real.Gamma (M + 2) * N ^ M) := by positivity
  nlinarith

/-- Closed form of `accRHS` at `M = 2`: `(2 Λ T)³ / (6 N²) · e^{2 Λ T / N}`. -/
theorem accRHS_two {LT N : ℝ} :
    accRHS LT N 2 = (2 * LT) ^ 3 / (6 * N ^ 2) * Real.exp (2 * LT / N) := by
  unfold accRHS
  have hG4 : Real.Gamma (2 + 2 : ℝ) = 6 := by
    have h : (2 + 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [h, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rw [hG4, show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]

/-- Logarithm of `accRHS LT 1 M`: `(M + 1) log (2 Λ T) + 2 Λ T - log Γ(M + 2)`. -/
theorem log_accRHS_one {LT M : ℝ} (hLT : 0 < LT) (hM : 0 < M) :
    Real.log (accRHS LT 1 M) =
      (M + 1) * Real.log (2 * LT) + 2 * LT - Real.log (Real.Gamma (M + 2)) := by
  unfold accRHS
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.one_rpow, mul_one, div_one,
    Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
    Real.log_div (ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)) (ne_of_gt hG),
    Real.log_rpow (by linarith), Real.log_exp]
  ring

/-- Logarithm of `ω(M)`: `-log M + (log Γ(M + 2) - log (2 Λ T / ε)) / M`. -/
theorem log_omegaParam {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    Real.log (omegaParam LT ε M) =
      -Real.log M + (Real.log (Real.Gamma (M + 2)) - Real.log (2 * LT / ε)) / M := by
  unfold omegaParam
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)),
    Real.log_div one_ne_zero (ne_of_gt hM), Real.log_one, zero_sub,
    Real.log_rpow (by positivity),
    show Real.Gamma (M + 2) * ε / (2 * LT) = Real.Gamma (M + 2) / (2 * LT / ε) by
      have : ε ≠ 0 := ne_of_gt hε; field_simp,
    Real.log_div (ne_of_gt hG) (by positivity)]
  ring

/-- Scaling relation `ω(Λ T, ε, M) = ω(1, ε, M) / (Λ T)^{1 / M}`. -/
theorem omegaParam_eq_div_rpow {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    omegaParam LT ε M = omegaParam 1 ε M / LT ^ (1 / M) := by
  unfold omegaParam
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [show Real.Gamma (M + 2) * ε / (2 * LT) =
      (Real.Gamma (M + 2) * ε / (2 * 1)) / LT by ring,
    Real.div_rpow (by positivity) (le_of_lt hLT)]
  ring

/-- Exact reduction of `eq:accEq` to `eq:NofM` (`main.tex:694-706`): for `Λ T, ε, M, N > 0`,
`accRHS LT N M = ε ↔ N = segmentsN LT ε M`. -/
theorem accRHS_eq_iff_eq_segmentsN {LT ε M N : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hM : 0 < M) (hN : 0 < N) :
    accRHS LT N M = ε ↔ N = segmentsN LT ε M := by
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hω : 0 < omegaParam LT ε M := omegaParam_pos hLT hε hM
  set w : ℝ := 2 * LT / (M * N)
  have hw_pos : 0 < w := by positivity
  have hw_eq : N = segmentsN LT ε M ↔ w = lambertW0 (omegaParam LT ε M) := by
    unfold segmentsN
    have hWpos : 0 < lambertW0 (omegaParam LT ε M) := lambertW0_pos hω
    constructor
    · intro h
      simp only [w]
      rw [h]
      have h1 : M ≠ 0 := ne_of_gt hM
      have h2 : lambertW0 (omegaParam LT ε M) ≠ 0 := ne_of_gt hWpos
      have h3 : 2 * LT ≠ 0 := by linarith
      field_simp
    · intro h
      have h1 : M ≠ 0 := ne_of_gt hM
      have h2 : N ≠ 0 := ne_of_gt hN
      have h3 : lambertW0 (omegaParam LT ε M) ≠ 0 := ne_of_gt hWpos
      rw [← h]
      simp only [w]
      field_simp
  rw [hw_eq, eq_comm (a := w), lambertW0_eq_iff (le_of_lt hω) (le_of_lt hw_pos)]
  -- `w * exp w = ω(M) ↔ (w * exp w)^M = ω(M)^M ↔ accRHS LT N M = ε`
  have hpow_iff : w * Real.exp w = omegaParam LT ε M ↔
      (w * Real.exp w) ^ M = (omegaParam LT ε M) ^ M := by
    constructor
    · intro h; rw [h]
    · intro h
      exact (Real.rpow_left_inj (by positivity) (le_of_lt hω) (ne_of_gt hM)).mp h
  rw [hpow_iff]
  have hLHS : (w * Real.exp w) ^ M =
      (2 * LT) ^ M / (M ^ M * N ^ M) * Real.exp (2 * LT / N) := by
    rw [Real.mul_rpow (le_of_lt hw_pos) (le_of_lt (Real.exp_pos w)), ← Real.exp_mul,
      Real.div_rpow (by linarith) (by positivity), Real.mul_rpow (le_of_lt hM) (le_of_lt hN)]
    congr 2
    simp only [w]
    have hM0 : M ≠ 0 := ne_of_gt hM
    field_simp
  have hRHS : (omegaParam LT ε M) ^ M =
      (1 / M ^ M) * (Real.Gamma (M + 2) * ε / (2 * LT)) := by
    unfold omegaParam
    rw [Real.mul_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos (by positivity) _)),
      Real.div_rpow zero_le_one (le_of_lt hM), Real.one_rpow,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hM), Real.rpow_one]
  rw [hLHS, hRHS]
  unfold accRHS
  have hpow_add : (2 * LT) ^ (M + 1) = (2 * LT) ^ M * (2 * LT) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hpow_add]
  have hMpow : M ^ M ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hM M)
  have hNpow : N ^ M ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN M)
  have hG0 : Real.Gamma (M + 2) ≠ 0 := ne_of_gt hG
  have h2LT : 2 * LT ≠ 0 := by linarith
  have h2LTpow : (2 * LT) ^ M ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) M)
  constructor
  · intro h
    have h1 : (2 * LT) ^ M * (2 * LT) * Real.exp (2 * LT / N) =
        Real.Gamma (M + 2) * N ^ M * ε := by
      have h' := congrArg (fun x ↦ x * (Real.Gamma (M + 2) * N ^ M)) h
      field_simp at h'
      linarith
    field_simp
    linarith
  · intro h
    have h1 : (2 * LT) ^ M * Real.exp (2 * LT / N) * (2 * LT) =
        Real.Gamma (M + 2) * ε * N ^ M := by
      field_simp at h
      linarith
    field_simp
    linarith

/-- `N(M)` satisfies `accRHS LT (segmentsN LT ε M) M = ε`. -/
theorem accRHS_segmentsN {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    accRHS LT (segmentsN LT ε M) M = ε :=
  (accRHS_eq_iff_eq_segmentsN hLT hε hM (segmentsN_pos hLT hε hM)).mpr rfl

/-- Runtime cost along the accuracy curve (`main.tex:709`):
`C_run(N(M), M) = 2 Λ T / W₀(ω(M))`. -/
theorem runCost_segmentsN {LT ε M : ℝ} (hM : M ≠ 0) :
    runCost (segmentsN LT ε M) M = 2 * LT / lambertW0 (omegaParam LT ε M) := by
  unfold runCost segmentsN
  field_simp

/-- Total cost at `η = 1` along the accuracy curve: `C(1, N(M), M) = 2 Λ T / W₀(ω(M))`. -/
theorem totalCost_one_segmentsN {LT ε M : ℝ} (hM : M ≠ 0) :
    totalCost 1 (segmentsN LT ε M) M = 2 * LT / lambertW0 (omegaParam LT ε M) := by
  rw [totalCost_one_base]
  exact runCost_segmentsN hM

/-- Closed form at `M = 1` (`main.tex:755`): `N(1) = 2 Λ T / W₀(ε / Λ T)`. -/
theorem segmentsN_one {LT ε : ℝ} :
    segmentsN LT ε 1 = 2 * LT / lambertW0 (ε / LT) := by
  unfold segmentsN omegaParam
  have hG3 : Real.Gamma (1 + 2 : ℝ) = 2 := by
    have h : (1 + 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG3, one_mul]
  congr 2
  rw [div_one, Real.rpow_one, one_mul]
  ring

/-- Cost at `M = 1` (`main.tex:755`): `C(N(1), 1) = N(1) = 2 Λ T / W₀(ε / Λ T)`. -/
theorem totalCost_at_one {η LT ε : ℝ} :
    totalCost η (segmentsN LT ε 1) 1 = segmentsN LT ε 1 := by
  unfold totalCost
  simp

/-- At fixed `Λ T > 0, M > 0`, `N ↦ accRHS LT N M` is strictly decreasing on `(0, ∞)`
(`main.tex:680`). -/
theorem strictAntiOn_accRHS_N {LT M : ℝ} (hLT : 0 < LT) (hM : 0 < M) :
    StrictAntiOn (fun N ↦ accRHS LT N M) (Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hN₁' : 0 < N₁ := hN₁
  have hN₂' : 0 < N₂ := hN₂
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  unfold accRHS
  have hpow : N₁ ^ M < N₂ ^ M := Real.rpow_lt_rpow (le_of_lt hN₁') hlt hM
  have hexp : Real.exp (2 * LT / N₂) < Real.exp (2 * LT / N₁) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_left (by linarith) hN₁' hlt)
  have hfrac : (2 * LT) ^ (M + 1) / (Real.Gamma (M + 2) * N₂ ^ M) <
      (2 * LT) ^ (M + 1) / (Real.Gamma (M + 2) * N₁ ^ M) :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
      (mul_lt_mul_of_pos_left hpow hG)
  exact mul_lt_mul'' hfrac hexp (by positivity) (le_of_lt (Real.exp_pos _))

/-- At fixed `η ≥ 1, M ≥ 1`, `N ↦ totalCost η N M` is strictly increasing on `(0, ∞)`
(`main.tex:680-682`). -/
theorem strictMonoOn_totalCost_N {η M : ℝ} (hη : 1 ≤ η) (hM : 1 ≤ M) :
    StrictMonoOn (fun N ↦ totalCost η N M) (Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hN₁' : 0 < N₁ := hN₁
  have hN₂' : 0 < N₂ := hN₂
  unfold totalCost
  have h1 : N₁ * M < N₂ * M := mul_lt_mul_of_pos_right hlt (by linarith)
  have h2 : η ^ (N₁ * (M - 1)) ≤ η ^ (N₂ * (M - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hη (mul_le_mul_of_nonneg_right (le_of_lt hlt) (by linarith))
  have h3 : 0 < η ^ (N₁ * (M - 1)) := Real.rpow_pos_of_pos (by linarith) _
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 h3)
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Saturation of the accuracy constraint (`main.tex:680-686`): any feasible `(N, M)` with
`accRHS LT N M ≤ ε` has `segmentsN LT ε M ≤ N` and no smaller cost than `(segmentsN LT ε M, M)`. -/
theorem totalCost_ge_of_accBound {LT ε η M N : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 0 < N) (hacc : accRHS LT N M ≤ ε) :
    segmentsN LT ε M ≤ N ∧ totalCost η (segmentsN LT ε M) M ≤ totalCost η N M := by
  have hMpos : 0 < M := by linarith
  have hNM_pos : 0 < segmentsN LT ε M := segmentsN_pos hLT hε hMpos
  have hle : segmentsN LT ε M ≤ N := by
    by_contra hlt
    push Not at hlt
    have hgt := strictAntiOn_accRHS_N hLT hMpos hN hNM_pos hlt
    dsimp only at hgt
    rw [accRHS_segmentsN hLT hε hMpos] at hgt
    linarith
  exact ⟨hle, (strictMonoOn_totalCost_N hη hM).monotoneOn hNM_pos hN hle⟩

/-! ### Counterexamples to Unqualified Lemma 1 (`lem:monotone`, `main.tex:714-726`) -/

private lemma gamma_three : Real.Gamma (1 + 2 : ℝ) = 2 := by
  have h : (1 + 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
  rw [h, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]

private lemma gamma_four : Real.Gamma (2 + 2 : ℝ) = 6 := by
  have h : (2 + 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
  rw [h, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]

/-- **Counterexample 1 to unqualified Lemma 1 (`main.tex:714-726`)**: at `Λ T = 1/1000` and
`ε = 1/4 ∈ (0, 1)` (where `N(1) < 1`), `N(1) < N(2)`, so `N(M)` is not globally decreasing in `M`
without the feasibility restriction `N(M) ≥ 1`. -/
theorem counterexample_lem_monotone_small_N :
    segmentsN (1 / 1000) (1 / 4) 1 < 1 ∧
      segmentsN (1 / 1000) (1 / 4) 1 < segmentsN (1 / 1000) (1 / 4) 2 := by
  have hLT : (0 : ℝ) < 1 / 1000 := by norm_num
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hN0 : (0 : ℝ) < 1 / 2000 := by norm_num
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hacc1 : accRHS (1 / 1000) (1 / 2000) 1 < 1 / 4 := by
    unfold accRHS
    rw [gamma_three, Real.rpow_one, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 * (1 / 1000 : ℝ)) / (1 / 2000 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    have hpow : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have hacc2 : (1 / 4 : ℝ) < accRHS (1 / 1000) (1 / 2000) 2 := by
    unfold accRHS
    rw [gamma_four, show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two,
      show (2 * (1 / 1000 : ℝ)) / (1 / 2000 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    have hpow : (2.71 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have hN1_lt : segmentsN (1 / 1000) (1 / 4) 1 < 1 / 2000 := by
    by_contra hge; push Not at hge
    have h := (strictAntiOn_accRHS_N hLT zero_lt_one).antitoneOn hN0
      (segmentsN_pos hLT hε zero_lt_one) hge
    rw [accRHS_segmentsN hLT hε zero_lt_one] at h
    linarith
  have hN2_gt : 1 / 2000 < segmentsN (1 / 1000) (1 / 4) 2 := by
    by_contra hle; push Not at hle
    have h := (strictAntiOn_accRHS_N hLT (by norm_num : (0 : ℝ) < 2)).antitoneOn
      (segmentsN_pos hLT hε (by norm_num)) hN0 hle
    rw [accRHS_segmentsN hLT hε (by norm_num)] at h
    linarith
  exact ⟨by linarith, lt_trans hN1_lt hN2_gt⟩

/-- **Counterexample 2 to unqualified Lemma 1 (`main.tex:714-726`)**: at `Λ T = 11/2` and
`ε = 2 · 10⁶`, `1 < N(1) < 11/10 < N(2)`, demonstrating that an upper threshold on `ε` (such as
the physical regime `ε < 2 e²`) is also necessary for monotonicity on `{M ≥ 1 | N(M) ≥ 1}`. -/
theorem counterexample_lem_monotone_large_eps :
    1 < segmentsN (11 / 2) (2 * 10 ^ 6) 1 ∧
      segmentsN (11 / 2) (2 * 10 ^ 6) 1 < segmentsN (11 / 2) (2 * 10 ^ 6) 2 := by
  have hLT : (0 : ℝ) < 11 / 2 := by norm_num
  have hε : (0 : ℝ) < 2 * 10 ^ 6 := by norm_num
  have hN0 : (0 : ℝ) < 11 / 10 := by norm_num
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hacc_at1 : (2 * 10 ^ 6 : ℝ) < accRHS (11 / 2) 1 1 := by
    unfold accRHS
    rw [gamma_three, Real.rpow_one, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 * (11 / 2 : ℝ)) / 1 = (11 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hpow : (2.7 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have hacc1 : accRHS (11 / 2) (11 / 10) 1 < 2 * 10 ^ 6 := by
    unfold accRHS
    rw [gamma_three, Real.rpow_one, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 * (11 / 2 : ℝ)) / (11 / 10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hpow : (Real.exp 1) ^ 10 < (2.72 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have hacc2 : (2 * 10 ^ 6 : ℝ) < accRHS (11 / 2) (11 / 10) 2 := by
    unfold accRHS
    rw [gamma_four, show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two,
      show (2 * (11 / 2 : ℝ)) / (11 / 10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hpow : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have h1_lt_N1 : 1 < segmentsN (11 / 2) (2 * 10 ^ 6) 1 := by
    by_contra hle; push Not at hle
    have h := (strictAntiOn_accRHS_N hLT zero_lt_one).antitoneOn
      (segmentsN_pos hLT hε zero_lt_one) zero_lt_one hle
    rw [accRHS_segmentsN hLT hε zero_lt_one] at h
    linarith
  have hN1_lt : segmentsN (11 / 2) (2 * 10 ^ 6) 1 < 11 / 10 := by
    by_contra hge; push Not at hge
    have h := (strictAntiOn_accRHS_N hLT zero_lt_one).antitoneOn hN0
      (segmentsN_pos hLT hε zero_lt_one) hge
    rw [accRHS_segmentsN hLT hε zero_lt_one] at h
    linarith
  have hN2_gt : 11 / 10 < segmentsN (11 / 2) (2 * 10 ^ 6) 2 := by
    by_contra hle; push Not at hle
    have h := (strictAntiOn_accRHS_N hLT (by norm_num : (0 : ℝ) < 2)).antitoneOn
      (segmentsN_pos hLT hε (by norm_num)) hN0 hle
    rw [accRHS_segmentsN hLT hε (by norm_num)] at h
    linarith
  exact ⟨h1_lt_N1, lt_trans hN1_lt hN2_gt⟩

/-! ### Exact Derivative of `N(M)` and Sharp Repaired Lemma 1 (`lem:monotone`) -/

private lemma not_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Derivative of `M ↦ omegaParam LT ε M` on `(0, ∞)`. -/
private lemma hasDerivAt_omegaParam {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    HasDerivAt (omegaParam LT ε)
      (omegaParam LT ε M *
        ((Real.digamma (M + 2) - 1 - Real.log (omegaParam LT ε M) - Real.log M) / M)) M := by
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hω : 0 < omegaParam LT ε M := omegaParam_pos hLT hε hM
  -- Write `omegaParam LT ε t = exp (f t)` near `M`
  let f : ℝ → ℝ :=
    fun t ↦ -Real.log t + (Real.log (Real.Gamma (t + 2)) + Real.log (ε / (2 * LT))) / t
  have hf_eq : ∀ᶠ t in 𝓝 M, omegaParam LT ε t = Real.exp (f t) := by
    filter_upwards [Ioi_mem_nhds hM] with t ht
    have ht_pos : 0 < t := ht
    have hGt : 0 < Real.Gamma (t + 2) := Real.Gamma_pos_of_pos (by linarith)
    calc
      omegaParam LT ε t
        = Real.exp (Real.log (1 / t)) *
            Real.exp (Real.log (Real.Gamma (t + 2) * ε / (2 * LT)) * (1 / t)) := by
            unfold omegaParam
            rw [Real.exp_log (div_pos one_pos ht_pos), Real.rpow_def_of_pos (by positivity)]
      _ = Real.exp (Real.log (1 / t) +
            Real.log (Real.Gamma (t + 2) * ε / (2 * LT)) * (1 / t)) := (Real.exp_add _ _).symm
      _ = Real.exp (f t) := by
            congr 1
            simp only [f, Real.log_div one_ne_zero (ne_of_gt ht_pos), Real.log_one, zero_sub]
            rw [show Real.Gamma (t + 2) * ε / (2 * LT) = Real.Gamma (t + 2) * (ε / (2 * LT))
                  by ring,
              Real.log_mul (ne_of_gt hGt) (by positivity)]
            ring
  have hf_val : f M = Real.log (omegaParam LT ε M) := by
    have h := hf_eq.self_of_nhds
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    exact hlog.symm
  have hlogG : HasDerivAt (fun t ↦ Real.log (Real.Gamma (t + 2))) (Real.digamma (M + 2)) M := by
    have h1 := Real.hasDerivAt_log_Gamma (not_neg_nat_of_pos (show (0 : ℝ) < M + 2 by linarith))
    have h2 : HasDerivAt (fun t : ℝ ↦ t + 2) 1 M := (hasDerivAt_id M).add_const 2
    have h := h1.comp M h2
    rw [mul_one] at h
    exact h
  have hnum : HasDerivAt (fun t ↦ Real.log (Real.Gamma (t + 2)) + Real.log (ε / (2 * LT)))
      (Real.digamma (M + 2)) M := hlogG.add_const _
  have hdiv : HasDerivAt
      (fun t ↦ (Real.log (Real.Gamma (t + 2)) + Real.log (ε / (2 * LT))) / t)
      ((Real.digamma (M + 2) * M -
        (Real.log (Real.Gamma (M + 2)) + Real.log (ε / (2 * LT)))) / M ^ 2) M := by
    have h := hnum.div (hasDerivAt_id M) (ne_of_gt hM)
    simp only [id_eq, mul_one] at h
    exact h
  have hf_deriv : HasDerivAt f
      (-(1 / M) + (Real.digamma (M + 2) * M -
        (Real.log (Real.Gamma (M + 2)) + Real.log (ε / (2 * LT)))) / M ^ 2) M := by
    have hneg : HasDerivAt (fun t ↦ -Real.log t) (-(1 / M)) M := by
      have h := (Real.hasDerivAt_log (ne_of_gt hM)).neg
      rwa [← one_div] at h
    exact hneg.add hdiv
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (f t))
      (Real.exp (f M) * (-(1 / M) + (Real.digamma (M + 2) * M -
        (Real.log (Real.Gamma (M + 2)) + Real.log (ε / (2 * LT)))) / M ^ 2)) M :=
    hf_deriv.exp
  have hderiv := hexp_deriv.congr_of_eventuallyEq hf_eq
  have hval : Real.exp (f M) * (-(1 / M) + (Real.digamma (M + 2) * M -
        (Real.log (Real.Gamma (M + 2)) + Real.log (ε / (2 * LT)))) / M ^ 2) =
      omegaParam LT ε M *
        ((Real.digamma (M + 2) - 1 - Real.log (omegaParam LT ε M) - Real.log M) / M) := by
    rw [hf_val, Real.exp_log hω]
    congr 1
    have hfM : Real.log (Real.Gamma (M + 2)) + Real.log (ε / (2 * LT)) =
        M * (Real.log (omegaParam LT ε M) + Real.log M) := by
      have h1 : -Real.log M + (Real.log (Real.Gamma (M + 2)) + Real.log (ε / (2 * LT))) / M =
          Real.log (omegaParam LT ε M) := hf_val
      have hM0 : M ≠ 0 := ne_of_gt hM
      field_simp at h1
      linarith
    rw [hfM]
    have hM0 : M ≠ 0 := ne_of_gt hM
    field_simp
    ring
  rwa [hval] at hderiv

/-- Exact derivative of `M ↦ segmentsN LT ε M` on `(0, ∞)`:
`N'(M) = N(M) * (log (2 Λ T / N(M)) - ψ(M + 2)) / (M + 2 Λ T / N(M))`. -/
theorem hasDerivAt_segmentsN {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    HasDerivAt (segmentsN LT ε)
      (segmentsN LT ε M *
        (Real.log (2 * LT / segmentsN LT ε M) - Real.digamma (M + 2)) /
        (M + 2 * LT / segmentsN LT ε M)) M := by
  set N := segmentsN LT ε M
  set u := 2 * LT / N
  have hω : 0 < omegaParam LT ε M := omegaParam_pos hLT hε hM
  set w := lambertW0 (omegaParam LT ε M)
  have hw : 0 < w := lambertW0_pos hω
  have hN_pos : 0 < N := segmentsN_pos hLT hε hM
  have hu_eq : u = M * w := by
    simp only [u, N, segmentsN, w]
    have h1 : M ≠ 0 := ne_of_gt hM
    have h2 : w ≠ 0 := ne_of_gt hw
    have h3 : 2 * LT ≠ 0 := by linarith
    field_simp
  have hlog_u : Real.log u = Real.log (omegaParam LT ε M) + Real.log M - w := by
    rw [hu_eq, Real.log_mul (ne_of_gt hM) (ne_of_gt hw)]
    linarith [lambertW0_add_log hω]
  have hW_comp : HasDerivAt (fun t ↦ lambertW0 (omegaParam LT ε t))
      (w / (1 + w) *
        ((Real.digamma (M + 2) - 1 - Real.log (omegaParam LT ε M) - Real.log M) / M)) M := by
    have h1 := (hasDerivAt_lambertW0 hω).comp M (hasDerivAt_omegaParam hLT hε hM)
    refine h1.congr_deriv ?_
    have hω0 : omegaParam LT ε M ≠ 0 := ne_of_gt hω
    have h1w : 1 + w ≠ 0 := by positivity
    have hM0 : M ≠ 0 := ne_of_gt hM
    dsimp only [w]
    field_simp
  have hden : HasDerivAt (fun t ↦ t * lambertW0 (omegaParam LT ε t))
      (w + M * (w / (1 + w) *
        ((Real.digamma (M + 2) - 1 - Real.log (omegaParam LT ε M) - Real.log M) / M))) M := by
    have h := (hasDerivAt_id M).mul hW_comp
    simp only [id_eq, one_mul] at h
    exact h
  have hquot : HasDerivAt (segmentsN LT ε)
      ((0 * (M * lambertW0 (omegaParam LT ε M)) -
        2 * LT * (w + M * (w / (1 + w) *
          ((Real.digamma (M + 2) - 1 - Real.log (omegaParam LT ε M) - Real.log M) / M)))) /
        (M * lambertW0 (omegaParam LT ε M)) ^ 2) M :=
    (hasDerivAt_const M (2 * LT)).div hden (ne_of_gt (mul_pos hM hw))
  refine hquot.congr_deriv ?_
  rw [hlog_u, hu_eq]
  simp only [N, segmentsN, w]
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hw0 : lambertW0 (omegaParam LT ε M) ≠ 0 := ne_of_gt hw
  have h1w : 1 + lambertW0 (omegaParam LT ε M) ≠ 0 := by positivity
  have hMu : M + M * lambertW0 (omegaParam LT ε M) ≠ 0 := by positivity
  field_simp
  ring

/-- `segmentsN LT ε` is continuous on `(0, ∞)`. -/
theorem continuousOn_segmentsN {LT ε : ℝ} (hLT : 0 < LT) (hε : 0 < ε) :
    ContinuousOn (segmentsN LT ε) (Ioi 0) :=
  fun _ hM ↦ (hasDerivAt_segmentsN hLT hε hM).continuousAt.continuousWithinAt

/-- Sharp lower bound `2 e² ≤ (M + 1)^{M + 1} e^{M + 1} / Γ(M + 2)` for every `M ≥ 1`, which
determines the sharp error threshold `ε < 2 e²` in the repaired Lemma 1. -/
theorem two_mul_exp_sq_le_pow_mul_exp_div_Gamma {M : ℝ} (hM : 1 ≤ M) :
    2 * Real.exp 2 ≤ (M + 1) ^ (M + 1) * Real.exp (M + 1) / Real.Gamma (M + 2) := by
  let g : ℝ → ℝ := fun t ↦ (t + 1) * Real.log (t + 1) + (t + 1) - Real.log (Real.Gamma (t + 2))
  have hg_deriv :
      ∀ t ∈ Ici (1 : ℝ), HasDerivAt g (2 + Real.log (t + 1) - Real.digamma (t + 2)) t := by
    intro t ht
    have ht1 : 0 < t + 1 := by linarith [mem_Ici.mp ht]
    have ht2 : 0 < t + 2 := by linarith [mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hlog1 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (t + 1)) t := by
      have h := (Real.hasDerivAt_log (ne_of_gt ht1)).comp t h1
      rw [mul_one, ← one_div] at h
      exact h
    have hmul : HasDerivAt (fun s : ℝ ↦ (s + 1) * Real.log (s + 1))
        (1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1))) t := h1.mul hlog1
    have hlogG :
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (s + 2))) (Real.digamma (t + 2)) t := by
      have hG := Real.hasDerivAt_log_Gamma (not_neg_nat_of_pos ht2)
      have h2 : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
      have h := hG.comp t h2
      rw [mul_one] at h
      exact h
    refine ((hmul.add h1).sub hlogG).congr_deriv ?_
    have ht1_ne : t + 1 ≠ 0 := ne_of_gt ht1
    field_simp
    ring
  have hg_pos : ∀ t ∈ Ici (1 : ℝ), 0 ≤ 2 + Real.log (t + 1) - Real.digamma (t + 2) := by
    intro t ht
    have ht1 : 0 < t + 1 := by linarith [mem_Ici.mp ht]
    have ht2 : 0 < t + 2 := by linarith [mem_Ici.mp ht]
    have hdig_le : Real.digamma (t + 2) ≤ Real.log (t + 2) := (Real.digamma_le_log_le ht2).1
    have hlog_diff : Real.log (t + 2) - Real.log (t + 1) ≤ 1 := by
      rw [← Real.log_div (ne_of_gt ht2) (ne_of_gt ht1)]
      calc
        Real.log ((t + 2) / (t + 1)) ≤ (t + 2) / (t + 1) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (t + 1) := by field_simp; ring
        _ ≤ 1 := div_le_one_of_le₀ (by linarith [mem_Ici.mp ht]) (le_of_lt ht1)
    linarith
  have hg_mono : MonotoneOn g (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        exact hg_pos t (interior_subset ht))
  have hg_ge : g 1 ≤ g M := hg_mono (le_rfl : (1 : ℝ) ∈ Ici 1) hM hM
  have hg1 : g 1 = Real.log (2 * Real.exp 2) := by
    simp only [g]
    rw [gamma_three, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 2)), Real.log_exp]
    norm_num
    ring
  have hgM : g M = Real.log ((M + 1) ^ (M + 1) * Real.exp (M + 1) / Real.Gamma (M + 2)) := by
    have hM1 : 0 < M + 1 := by linarith
    have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
    simp only [g]
    rw [Real.log_div (by positivity) (ne_of_gt hG),
      Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hM1 _)) (ne_of_gt (Real.exp_pos _)),
      Real.log_rpow hM1, Real.log_exp]
  rw [hg1, hgM] at hg_ge
  have hexp := Real.exp_le_exp.mpr hg_ge
  rwa [Real.exp_log (by positivity),
    Real.exp_log (div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _))
      (Real.Gamma_pos_of_pos (by linarith)))] at hexp

/-- Core derivative sign for the repaired Lemma 1: whenever `0 < ε < 2 e²`, `M ≥ 1`, and
`N(M) ≥ 1`, we have `2 Λ T / N(M) < M + 1` and `deriv (segmentsN LT ε) M < 0`. -/
theorem deriv_segmentsN_neg_of_one_le {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hε_ub : ε < 2 * Real.exp 2) (hM : 1 ≤ M) (hN1 : 1 ≤ segmentsN LT ε M) :
    2 * LT / segmentsN LT ε M < M + 1 ∧ deriv (segmentsN LT ε) M < 0 := by
  set N := segmentsN LT ε M
  set u := 2 * LT / N
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hu_pos : 0 < u := by positivity
  have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hacc : accRHS LT N M = ε := accRHS_segmentsN hLT hε hMpos
  have hu_eq : u ^ (M + 1) * Real.exp u / Real.Gamma (M + 2) = ε / N := by
    rw [← hacc]
    unfold accRHS
    have h2LT : (2 * LT) ^ (M + 1) = u ^ (M + 1) * N ^ (M + 1) := by
      rw [← Real.mul_rpow (le_of_lt hu_pos) (le_of_lt hNpos)]
      congr 1; simp only [u]; field_simp
    have hNpow : N ^ (M + 1) = N ^ M * N := by rw [Real.rpow_add hNpos, Real.rpow_one]
    rw [h2LT, hNpow]
    have hN0 : N ≠ 0 := ne_of_gt hNpos
    have hNM0 : N ^ M ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos M)
    have hG0 : Real.Gamma (M + 2) ≠ 0 := ne_of_gt hG
    simp only [u]
    field_simp
  have hle_eps : ε / N ≤ ε := div_le_self (le_of_lt hε) hN1
  have hlt_bound : u ^ (M + 1) * Real.exp u / Real.Gamma (M + 2) <
      (M + 1) ^ (M + 1) * Real.exp (M + 1) / Real.Gamma (M + 2) :=
    lt_of_le_of_lt (hu_eq.trans_le hle_eps)
      (lt_of_lt_of_le hε_ub (two_mul_exp_sq_le_pow_mul_exp_div_Gamma hM))
  have hlt_num : u ^ (M + 1) * Real.exp u < (M + 1) ^ (M + 1) * Real.exp (M + 1) :=
    (div_lt_div_iff_of_pos_right hG).mp hlt_bound
  have hu_lt : u < M + 1 := by
    by_contra hge; push Not at hge
    have h1 : (M + 1) ^ (M + 1) ≤ u ^ (M + 1) :=
      Real.rpow_le_rpow (by linarith) hge (by linarith)
    have h2 : Real.exp (M + 1) ≤ Real.exp u := Real.exp_le_exp.mpr hge
    have h3 : (M + 1) ^ (M + 1) * Real.exp (M + 1) ≤ u ^ (M + 1) * Real.exp u :=
      mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith
  have hlog_lt : Real.log u < Real.digamma (M + 2) := by
    calc
      Real.log u < Real.log (M + 1) := Real.log_lt_log hu_pos hu_lt
      _ ≤ Real.digamma ((M + 1) + 1) := (Real.digamma_le_log_le (by linarith)).2
      _ = Real.digamma (M + 2) := by ring_nf
  have hderiv := (hasDerivAt_segmentsN hLT hε hMpos).deriv
  rw [hderiv]
  refine ⟨hu_lt, div_neg_of_neg_of_pos ?_ (by positivity)⟩
  exact mul_neg_of_pos_of_neg hNpos (sub_neg.mpr hlog_lt)

/-- Limit `ω(M) → e⁻¹` as `M → ∞` (fixed `Λ T > 0, ε > 0`), from TauCeti's Stirling bound. -/
theorem tendsto_omegaParam_atTop {LT ε : ℝ} (hLT : 0 < LT) (hε : 0 < ε) :
    Tendsto (omegaParam LT ε) atTop (𝓝 (Real.exp (-1))) := by
  have hlog_lim : Tendsto (fun M : ℝ ↦ Real.log (omegaParam LT ε M)) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun M : ℝ ↦
        (Real.log (Real.Gamma (M + 2)) -
          ((M + 3 / 2) * Real.log (M + 2) - (M + 2) + Real.log (2 * Real.pi) / 2)) / M)
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun M : ℝ ↦ (2 : ℝ) / M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ hsq
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hM]
      have hst := abs_log_Gamma_sub_stirling_le_real (show (0 : ℝ) < M + 2 by linarith)
      rw [show M + 2 - 1 / 2 = M + 3 / 2 by ring] at hst
      calc
        |Real.log (Real.Gamma (M + 2)) -
            ((M + 3 / 2) * Real.log (M + 2) - (M + 2) + Real.log (2 * Real.pi) / 2)| / M
          ≤ (2 / (M + 2)) / M := div_le_div_of_nonneg_right hst (le_of_lt hM)
        _ ≤ 2 / M := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hM)
            exact div_le_self (by norm_num) (by linarith)
    have h2 : Tendsto (fun M : ℝ ↦ Real.log ((M + 2) / M)) atTop (𝓝 0) := by
      have hr : Tendsto (fun M : ℝ ↦ (M + 2) / M) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id)
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        simp only [id_eq]
        have hM0 : M ≠ 0 := ne_of_gt hM
        field_simp
      have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
      rw [Real.log_one] at hl
      exact hl
    have h3 : Tendsto (fun M : ℝ ↦ (3 / 2 : ℝ) * (Real.log (M + 2) / M)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun M : ℝ ↦ Real.log (M + 2) / (M + 2)) atTop (𝓝 0) := by
        have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        exact h0.congr fun M ↦ by simp
      have hfac : Tendsto (fun M : ℝ ↦ (M + 2) / M) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id)
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        simp only [id_eq]
        have hM0 : M ≠ 0 := ne_of_gt hM
        field_simp
      have hmul := (hlog.mul hfac).const_mul (3 / 2 : ℝ)
      rw [mul_one, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hM2 : M + 2 ≠ 0 := by linarith
      field_simp
    have h4 : Tendsto (fun M : ℝ ↦
        (-2 + Real.log (2 * Real.pi) / 2 + Real.log (ε / (2 * LT))) / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum := (((h1.add h2).add h3).add h4).add (tendsto_const_nhds (x := (-1 : ℝ)))
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hG : 0 < Real.Gamma (M + 2) := Real.Gamma_pos_of_pos (by linarith)
    unfold omegaParam
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)),
      Real.log_div one_ne_zero (ne_of_gt hM), Real.log_one, zero_sub,
      Real.log_rpow (by positivity),
      show Real.Gamma (M + 2) * ε / (2 * LT) = Real.Gamma (M + 2) * (ε / (2 * LT)) by ring,
      Real.log_mul (ne_of_gt hG) (by positivity),
      Real.log_div (by linarith) (ne_of_gt hM)]
    have hM0 : M ≠ 0 := ne_of_gt hM
    field_simp
    ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact Real.exp_log (omegaParam_pos hLT hε hM)

/-- Runtime cost limit `C_run(N(M), M) → 2 Λ T / W₀(1/e)` as `M → ∞` (`main.tex:770`). -/
theorem tendsto_runCost_segmentsN_atTop {LT ε : ℝ} (hLT : 0 < LT) (hε : 0 < ε) :
    Tendsto (fun M : ℝ ↦ runCost (segmentsN LT ε M) M) atTop
      (𝓝 (2 * LT / lambertW0 (Real.exp (-1)))) := by
  have hW := (continuousAt_lambertW0 (Real.exp_pos (-1))).tendsto.comp
    (tendsto_omegaParam_atTop hLT hε)
  have hdiv := (tendsto_const_nhds (x := 2 * LT)).div hW (ne_of_gt lambertW0_inv_exp_pos)
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact (runCost_segmentsN (ne_of_gt hM)).symm

/-- Segment count limit `N(M) → 0` as `M → ∞`. -/
theorem tendsto_segmentsN_atTop {LT ε : ℝ} (hLT : 0 < LT) (hε : 0 < ε) :
    Tendsto (segmentsN LT ε) atTop (𝓝 0) := by
  have hdiv := (tendsto_runCost_segmentsN_atTop hLT hε).div_atTop tendsto_id
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  unfold runCost
  simp only [id_eq]
  have hM0 : M ≠ 0 := ne_of_gt hM
  field_simp

/-- Helper: under `0 < ε < 2 e²`, if `1 ≤ M₁ ≤ M₂` and `segmentsN LT ε M₁ ≤ 1`, then
`segmentsN LT ε M₂ ≤ 1` (so `N(M)` cannot recross `1` upward). -/
private lemma segmentsN_le_one_of_le {LT ε M₁ M₂ : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hε_ub : ε < 2 * Real.exp 2) (hM₁ : 1 ≤ M₁) (h12 : M₁ ≤ M₂)
    (hN1 : segmentsN LT ε M₁ ≤ 1) :
    segmentsN LT ε M₂ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  -- Consider `a = sSup {x ∈ [M₁, M₂] | N(x) ≤ 1}`
  let S : Set ℝ := {x ∈ Icc M₁ M₂ | segmentsN LT ε x ≤ 1}
  have hS_ne : S.Nonempty := ⟨M₁, ⟨le_rfl, h12⟩, hN1⟩
  have hS_bdd : BddAbove S := ⟨M₂, fun _ hx ↦ hx.1.2⟩
  set a := sSup S
  have ha_ge : M₁ ≤ a := le_csSup hS_bdd ⟨⟨le_rfl, h12⟩, hN1⟩
  have ha_le : a ≤ M₂ := csSup_le hS_ne fun _ hx ↦ hx.1.2
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (segmentsN LT ε) (Icc M₁ M₂) :=
      (continuousOn_segmentsN hLT hε).mono fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ha_lt : a < M₂ := lt_of_le_of_ne ha_le fun heq ↦ by
    have := ha_mem.2; rw [heq] at this; linarith
  have hgt_on : ∀ x ∈ Ioc a M₂, 1 < segmentsN LT ε x := by
    intro x hx
    by_contra hle; push Not at hle
    have hxS : x ∈ S := ⟨⟨le_trans ha_ge (le_of_lt hx.1), hx.2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd hxS) hx.1
  -- By MVT on `[a, M₂]`, there is `ξ ∈ (a, M₂)` with `deriv N ξ > 0` and `N ξ > 1`, contradiction
  have hcont_a : ContinuousOn (segmentsN LT ε) (Icc a M₂) :=
    (continuousOn_segmentsN hLT hε).mono fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1]
  have hdiff_a : DifferentiableOn ℝ (segmentsN LT ε) (Ioo a M₂) := fun x hx ↦
    (hasDerivAt_segmentsN hLT hε (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (segmentsN LT ε) ha_lt hcont_a hdiff_a
  have hξ_pos : 0 < deriv (segmentsN LT ε) ξ := by
    rw [hslope]
    exact div_pos (by linarith [ha_mem.2]) (sub_pos.mpr ha_lt)
  have hξ_neg := (deriv_segmentsN_neg_of_one_le hLT hε hε_ub (by linarith [hξ.1])
    (le_of_lt (hgt_on ξ ⟨hξ.1, le_of_lt hξ.2⟩))).2
  linarith

/-- **Repaired Lemma 1 (Part A — Existence & Uniqueness of `M_max`, `main.tex:717-722`)**:
For `Λ T > 0`, `0 < ε < 2 e²`, and `1 ≤ N(1)`, there is a unique `M_max ≥ 1` with `N(M_max) = 1`,
equivalently solving `eq:Mmaxeq`: `ε = (2 Λ T)^{M_max + 1} e^{2 Λ T} / Γ(M_max + 2)`. -/
theorem existsUnique_Mmax {LT ε : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hε_ub : ε < 2 * Real.exp 2)
    (hN1 : 1 ≤ segmentsN LT ε 1) :
    ∃! Mmax : ℝ, 1 ≤ Mmax ∧ segmentsN LT ε Mmax = 1 := by
  -- Existence by IVT using `N(1) ≥ 1` and `N(M) → 0`
  have hlt1 : ∃ M₂ : ℝ, 1 ≤ M₂ ∧ segmentsN LT ε M₂ < 1 := by
    have hev := (tendsto_segmentsN_atTop hLT hε).eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨B, hB⟩ := hev
    exact ⟨max B 1, le_max_right B 1, hB (max B 1) (le_max_left B 1)⟩
  obtain ⟨M₂, hM₂_ge, hM₂_lt⟩ := hlt1
  have hcont : ContinuousOn (segmentsN LT ε) (Icc 1 M₂) :=
    (continuousOn_segmentsN hLT hε).mono fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1]
  have hmem : (1 : ℝ) ∈ Icc (segmentsN LT ε M₂) (segmentsN LT ε 1) :=
    ⟨le_of_lt hM₂_lt, hN1⟩
  obtain ⟨Mmax, hMmax_Icc, hMmax_eq⟩ := intermediate_value_Icc' hM₂_ge hcont hmem
  refine ⟨Mmax, ⟨hMmax_Icc.1, hMmax_eq⟩, ?_⟩
  -- Uniqueness: `N(M) = 1` forces `N'(M) < 0` and `N ≤ 1` to the right, so strictly `< 1` for `M' >
  -- M`
  rintro M' ⟨hM'_ge, hM'_eq⟩
  have hstrict_lt : ∀ {a b : ℝ}, 1 ≤ a → a < b → segmentsN LT ε a = 1 →
      segmentsN LT ε b < 1 := by
    intro a b ha hab ha1
    have hle : segmentsN LT ε b ≤ 1 := segmentsN_le_one_of_le hLT hε hε_ub ha (le_of_lt hab)
      (le_of_eq ha1)
    by_contra hnot
    have hb1 : segmentsN LT ε b = 1 := le_antisymm hle (not_lt.mp hnot)
    -- Every `x ∈ [a, b]` has `N(x) ≤ 1`, and by `deriv N a < 0` there is `c ∈ (a, b)` with `N(c) <
    -- 1`
    have hderiv_neg := (deriv_segmentsN_neg_of_one_le hLT hε hε_ub ha (le_of_eq ha1.symm)).2
    have hhas := hasDerivAt_segmentsN hLT hε (by linarith : 0 < a)
    rw [← hhas.deriv] at hhas
    have hslope := hasDerivAt_iff_tendsto_slope.mp hhas
    have hneg_ev := (hslope.mono_left
      (nhdsWithin_mono a (fun _ (hx : _ ∈ Ioi a) ↦ ne_of_gt hx))).eventually
      (gt_mem_nhds hderiv_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
    obtain ⟨δ, hδ, hδ_lt⟩ := hneg_ev
    let c := a + min (δ / 2) ((b - a) / 2)
    have hc_gt : a < c := by
      have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hc_lt : c < b := by
      have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
      linarith
    have hc_dist : dist c a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
      have : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hsc : slope (segmentsN LT ε) a c < 0 := hδ_lt hc_dist hc_gt
    rw [slope_def_field, ha1] at hsc
    have hNc_lt : segmentsN LT ε c < 1 := by
      have hpos : 0 < c - a := sub_pos.mpr hc_gt
      nlinarith [(div_neg_iff.mp hsc).resolve_left (by intro h; linarith)]
    -- `N(b) = 1` forces `N'(b) < 0` so there is `d ∈ (a, b)` with `N(d) > 1`, contradiction!
    have hderiv_b := (deriv_segmentsN_neg_of_one_le hLT hε hε_ub (by linarith)
      (le_of_eq hb1.symm)).2
    have hhas_b := hasDerivAt_segmentsN hLT hε (by linarith : 0 < b)
    rw [← hhas_b.deriv] at hhas_b
    have hslope_b := hasDerivAt_iff_tendsto_slope.mp hhas_b
    have hneg_ev_b := (hslope_b.mono_left
      (nhdsWithin_mono b (fun _ (hx : _ ∈ Iio b) ↦ ne_of_lt hx))).eventually
      (gt_mem_nhds hderiv_b)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev_b
    obtain ⟨δ', hδ', hδ'_lt⟩ := hneg_ev_b
    let d := b - min (δ' / 2) ((b - a) / 2)
    have hd_lt : d < b := by
      have : 0 < min (δ' / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hd_gt : a < d := by
      have : min (δ' / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
      linarith
    have hd_dist : dist d b < δ' := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hd_lt)]
      have : min (δ' / 2) ((b - a) / 2) ≤ δ' / 2 := min_le_left _ _
      linarith
    have hsd : slope (segmentsN LT ε) b d < 0 := hδ'_lt hd_dist hd_lt
    rw [slope_def_field, hb1] at hsd
    have hNd_gt : 1 < segmentsN LT ε d := by
      have hneg_db : d - b < 0 := sub_neg.mpr hd_lt
      rcases div_neg_iff.mp hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    have hNd_le := segmentsN_le_one_of_le hLT hε hε_ub ha (le_of_lt hd_gt) (le_of_eq ha1)
    linarith
  rcases lt_trichotomy M' Mmax with hlt | heq | hgt
  · exact absurd hMmax_eq (ne_of_lt (hstrict_lt hM'_ge hlt hM'_eq))
  · exact heq
  · exact absurd hM'_eq (ne_of_lt (hstrict_lt hMmax_Icc.1 hgt hMmax_eq))

/-- Equivalence of `segmentsN LT ε Mmax = 1` with `eq:Mmaxeq` (`main.tex:720`):
`ε = (2 Λ T)^{M_max + 1} e^{2 Λ T} / Γ(M_max + 2)`. -/
theorem segmentsN_eq_one_iff_Mmaxeq {LT ε Mmax : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hM : 0 < Mmax) :
    segmentsN LT ε Mmax = 1 ↔
      (2 * LT) ^ (Mmax + 1) * Real.exp (2 * LT) / Real.Gamma (Mmax + 2) = ε := by
  rw [eq_comm, ← accRHS_eq_iff_eq_segmentsN hLT hε hM zero_lt_one]
  unfold accRHS
  rw [Real.one_rpow, mul_one, div_one, div_mul_eq_mul_div]

/-- **Repaired Lemma 1 (Part B — Feasible Interval & Strict Monotonicity, `main.tex:723-725`)**:
For `Λ T > 0`, `0 < ε < 2 e²`, and `Mmax ≥ 1` with `N(Mmax) = 1`, we have:
1. `{M ≥ 1 | N(M) ≥ 1} = [1, Mmax]`, and
2. `N` is strictly decreasing on `[1, Mmax]`. -/
theorem feasibleM_eq_Icc_and_strictAntiOn {LT ε Mmax : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hε_ub : ε < 2 * Real.exp 2) (hMmax_ge : 1 ≤ Mmax) (hMmax_eq : segmentsN LT ε Mmax = 1) :
    (∀ M : ℝ, 1 ≤ M → (1 ≤ segmentsN LT ε M ↔ M ≤ Mmax)) ∧
      StrictAntiOn (segmentsN LT ε) (Icc 1 Mmax) := by
  have hge_on : ∀ M ∈ Icc 1 Mmax, 1 ≤ segmentsN LT ε M := by
    intro M hM
    by_contra hlt
    push Not at hlt
    have hM_lt : M < Mmax := lt_of_le_of_ne hM.2 fun heq ↦ by rw [heq, hMmax_eq] at hlt; linarith
    -- If `N(M) < 1`, then `N(x) ≤ 1` for all `x ≥ M`, yet `N(Mmax) = 1` gives `N'(Mmax) < 0`
    -- so `N(d) > 1` just to the left of `Mmax`, contradiction!
    have hderiv_b := (deriv_segmentsN_neg_of_one_le hLT hε hε_ub hMmax_ge
      (le_of_eq hMmax_eq.symm)).2
    have hhas_b := hasDerivAt_segmentsN hLT hε (by linarith : 0 < Mmax)
    rw [← hhas_b.deriv] at hhas_b
    have hslope_b := hasDerivAt_iff_tendsto_slope.mp hhas_b
    have hneg_ev_b := (hslope_b.mono_left
      (nhdsWithin_mono Mmax (fun _ (hx : _ ∈ Iio Mmax) ↦ ne_of_lt hx))).eventually
      (gt_mem_nhds hderiv_b)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev_b
    obtain ⟨δ', hδ', hδ'_lt⟩ := hneg_ev_b
    let d := Mmax - min (δ' / 2) ((Mmax - M) / 2)
    have hd_lt : d < Mmax := by
      have : 0 < min (δ' / 2) ((Mmax - M) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hd_gt : M < d := by
      have : min (δ' / 2) ((Mmax - M) / 2) ≤ (Mmax - M) / 2 := min_le_right _ _
      linarith
    have hd_dist : dist d Mmax < δ' := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hd_lt)]
      have : min (δ' / 2) ((Mmax - M) / 2) ≤ δ' / 2 := min_le_left _ _
      linarith
    have hsd : slope (segmentsN LT ε) Mmax d < 0 := hδ'_lt hd_dist hd_lt
    rw [slope_def_field, hMmax_eq] at hsd
    have hNd_gt : 1 < segmentsN LT ε d := by
      have hneg_db : d - Mmax < 0 := sub_neg.mpr hd_lt
      rcases div_neg_iff.mp hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hNd_le := segmentsN_le_one_of_le hLT hε hε_ub hM.1 (le_of_lt hd_gt) (le_of_lt hlt)
    linarith
  have hanti : StrictAntiOn (segmentsN LT ε) (Icc 1 Mmax) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 Mmax) ?_ ?_
    · exact (continuousOn_segmentsN hLT hε).mono fun x hx ↦ show (0 : ℝ) < x by linarith [hx.1]
    · intro x hx
      rw [interior_Icc] at hx
      exact (deriv_segmentsN_neg_of_one_le hLT hε hε_ub (le_of_lt hx.1)
        (hge_on x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).2
  refine ⟨fun M hM ↦ ⟨fun hNM ↦ ?_, fun hle ↦ hge_on M ⟨hM, hle⟩⟩, hanti⟩
  by_contra hgt
  push Not at hgt
  have hle1 := segmentsN_le_one_of_le hLT hε hε_ub hMmax_ge (le_of_lt hgt) (le_of_eq hMmax_eq)
  have hMeq : segmentsN LT ε M = 1 := le_antisymm hle1 hNM
  have huniq := (existsUnique_Mmax hLT hε hε_ub (hge_on 1 ⟨le_rfl, hMmax_ge⟩)).unique
    ⟨hM, hMeq⟩ ⟨hMmax_ge, hMmax_eq⟩
  linarith

/-! ### Proposition 1 (`prop:exact`, `main.tex:745-756`) -/

/-- Exact derivative of `M ↦ log (totalCost η (segmentsN LT ε M) M)` on `(0, ∞)`
(`main.tex:730-740`). -/
theorem hasDerivAt_log_totalCost_segmentsN {LT ε η M : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hη : 0 < η) (hM : 0 < M) :
    HasDerivAt (fun t ↦ Real.log (totalCost η (segmentsN LT ε t) t))
      (((1 / segmentsN LT ε M + (M - 1) * Real.log η) *
        (segmentsN LT ε M *
          (Real.log (2 * LT / segmentsN LT ε M) - Real.digamma (M + 2)) /
          (M + 2 * LT / segmentsN LT ε M))) +
        (1 / M + segmentsN LT ε M * Real.log η)) M := by
  set N := segmentsN LT ε M
  set u := 2 * LT / N
  have hN_pos : 0 < N := segmentsN_pos hLT hε hM
  have hN_deriv := hasDerivAt_segmentsN hLT hε hM
  have heq : ∀ᶠ t in 𝓝 M,
      Real.log (totalCost η (segmentsN LT ε t) t) =
      Real.log (segmentsN LT ε t) + Real.log t + segmentsN LT ε t * (t - 1) * Real.log η := by
    filter_upwards [Ioi_mem_nhds hM] with t ht
    have hNt : 0 < segmentsN LT ε t := segmentsN_pos hLT hε ht
    unfold totalCost
    rw [Real.log_mul (ne_of_gt (mul_pos hNt ht)) (ne_of_gt (Real.rpow_pos_of_pos hη _)),
      Real.log_mul (ne_of_gt hNt) (ne_of_gt ht), Real.log_rpow hη]
  have h1 : HasDerivAt (fun t ↦ Real.log (segmentsN LT ε t))
      ((N * (Real.log u - Real.digamma (M + 2)) / (M + u)) / N) M := by
    have h := (Real.hasDerivAt_log (ne_of_gt hN_pos)).comp M hN_deriv
    refine h.congr_deriv ?_
    dsimp only [N, u]
    ring
  have h2 : HasDerivAt Real.log (1 / M) M := by
    have h := Real.hasDerivAt_log (ne_of_gt hM)
    rwa [← one_div] at h
  have h3 : HasDerivAt (fun t ↦ segmentsN LT ε t * (t - 1) * Real.log η)
      (((N * (Real.log u - Real.digamma (M + 2)) / (M + u)) * (M - 1) + N * 1) * Real.log η) M := by
    have hmul := hN_deriv.mul ((hasDerivAt_id M).sub_const 1)
    exact hmul.mul_const (Real.log η)
  have hall := ((h1.add h2).add h3).congr_of_eventuallyEq heq
  refine hall.congr_deriv ?_
  have hN0 : N ≠ 0 := ne_of_gt hN_pos
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hMu0 : M + u ≠ 0 := by positivity
  field_simp
  ring

/-- Equivalence of `deriv (fun t ↦ log (totalCost η (segmentsN LT ε t) t)) M = 0` with the
exact stationarity equation `eq:eqA` (`main.tex:736-740`). -/
theorem deriv_log_totalCost_eq_zero_iff_stationarityEq {LT ε η M : ℝ} (hLT : 0 < LT)
    (hε : 0 < ε) (hη : 0 < η) (hM : 0 < M) :
    deriv (fun t ↦ Real.log (totalCost η (segmentsN LT ε t) t)) M = 0 ↔
      stationarityEq LT η (segmentsN LT ε M) M := by
  set N := segmentsN LT ε M
  set u := 2 * LT / N
  have hN_pos : 0 < N := segmentsN_pos hLT hε hM
  have hN0 : N ≠ 0 := ne_of_gt hN_pos
  have hMu : 0 < M + u := by positivity
  have hMu0 : M + u ≠ 0 := ne_of_gt hMu
  rw [(hasDerivAt_log_totalCost_segmentsN hLT hε hη hM).deriv]
  unfold stationarityEq
  have hlog_u : Real.log u = Real.log (2 * LT) - Real.log N :=
    Real.log_div (by linarith) hN0
  rw [hlog_u]
  have hrel : -(M * N + 2 * LT) / N ^ 2 = -((M + u) / N) := by
    simp only [u]; field_simp
  rw [hrel]
  constructor
  · intro h
    have h1 := congrArg (fun x ↦ x * ((M + u) / N)) h
    simp only [zero_mul] at h1
    have h2 : (1 / N + (M - 1) * Real.log η) *
          (N * (Real.log (2 * LT) - Real.log N - Real.digamma (M + 2)) / (M + u)) *
          ((M + u) / N) =
        (1 / N + (M - 1) * Real.log η) *
          (Real.log (2 * LT) - Real.digamma (M + 2) - Real.log N) := by
      field_simp; ring
    linarith [add_mul ((1 / N + (M - 1) * Real.log η) *
        (N * (Real.log (2 * LT) - Real.log N - Real.digamma (M + 2)) / (M + u)))
      (1 / M + N * Real.log η) ((M + u) / N)]
  · intro h
    have h1 : (1 / N + (M - 1) * Real.log η) *
        (Real.log (2 * LT) - Real.log N - Real.digamma (M + 2)) =
        -((1 / M + N * Real.log η) * ((M + u) / N)) := by linarith
    have h2 : (1 / N + (M - 1) * Real.log η) *
        (N * (Real.log (2 * LT) - Real.log N - Real.digamma (M + 2)) / (M + u)) =
        -(1 / M + N * Real.log η) := by
      calc
        (1 / N + (M - 1) * Real.log η) *
            (N * (Real.log (2 * LT) - Real.log N - Real.digamma (M + 2)) / (M + u))
          = ((1 / N + (M - 1) * Real.log η) *
              (Real.log (2 * LT) - Real.log N - Real.digamma (M + 2))) * (N / (M + u)) := by ring
        _ = (-((1 / M + N * Real.log η) * ((M + u) / N))) * (N / (M + u)) := by rw [h1]
        _ = -(1 / M + N * Real.log η) := by field_simp
    linarith

/-- **Proposition 1 (`prop:exact`, `main.tex:745-756`)**: On `[1, Mmax]`, the continuous resource
cost `M ↦ C(N(M), M)` attains a global minimum, and every global minimizer `M* ∈ [1, Mmax]` is
either `1`, `Mmax`, or an interior root `M* ∈ (1, Mmax)` of the exact stationarity equation
`eq:eqA`. -/
theorem exact_optimum_exists_and_characterization {LT ε η Mmax : ℝ} (hLT : 0 < LT)
    (hε : 0 < ε) (hη : 0 < η) (hMmax_ge : 1 ≤ Mmax) :
    (∃ Mstar ∈ Icc 1 Mmax,
      IsMinOn (fun M ↦ totalCost η (segmentsN LT ε M) M) (Icc 1 Mmax) Mstar) ∧
    (∀ Mstar ∈ Icc 1 Mmax,
      IsMinOn (fun M ↦ totalCost η (segmentsN LT ε M) M) (Icc 1 Mmax) Mstar →
        Mstar = 1 ∨ Mstar = Mmax ∨
          (Mstar ∈ Ioo 1 Mmax ∧ stationarityEq LT η (segmentsN LT ε Mstar) Mstar)) := by
  have hcont : ContinuousOn (fun M ↦ totalCost η (segmentsN LT ε M) M) (Icc 1 Mmax) := by
    have hN := (continuousOn_segmentsN hLT hε).mono
      fun x (hx : x ∈ Icc 1 Mmax) ↦ show (0 : ℝ) < x by linarith [hx.1]
    unfold totalCost
    exact ((hN.mul continuousOn_id).mul
      (continuousOn_const.rpow (hN.mul (continuousOn_id.sub continuousOn_const))
        fun _ _ ↦ Or.inl (ne_of_gt hη)))
  refine ⟨isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hMmax_ge) hcont, ?_⟩
  intro Mstar hmem hmin
  by_cases h1 : Mstar = 1
  · exact Or.inl h1
  · by_cases h2 : Mstar = Mmax
    · exact Or.inr (Or.inl h2)
    · right; right
      have hIoo : Mstar ∈ Ioo 1 Mmax :=
        ⟨lt_of_le_of_ne hmem.1 (Ne.symm h1), lt_of_le_of_ne hmem.2 h2⟩
      refine ⟨hIoo, ?_⟩
      -- `Mstar` is a local minimum of `M ↦ log (totalCost η (segmentsN LT ε M) M)`
      have hlog_min : IsLocalMin (fun M ↦ Real.log (totalCost η (segmentsN LT ε M) M)) Mstar := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [Ioo_mem_nhds hIoo.1 hIoo.2] with M hM
        have hM_pos : 0 < M := by linarith [hM.1]
        have hMstar_pos : 0 < Mstar := by linarith [hIoo.1]
        exact Real.log_le_log (totalCost_pos hη (segmentsN_pos hLT hε hMstar_pos) hMstar_pos)
          (hmin ⟨le_of_lt hM.1, le_of_lt hM.2⟩)
      exact (deriv_log_totalCost_eq_zero_iff_stationarityEq hLT hε hη (by linarith [hIoo.1])).mp
        hlog_min.deriv_eq_zero

end

end Papers.arxiv_2608_29756
