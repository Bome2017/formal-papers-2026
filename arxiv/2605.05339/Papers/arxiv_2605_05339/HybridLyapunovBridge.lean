module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hajieghrary, Paul Schmitt, "Passive
   Fault Tolerance through Tension-to-Thrust Feed-Forward: Hybrid Input-to-State Stability for
   Decentralized Multi-UAV Slung-Load Transport under Abrupt Cable Severance", arXiv:2605.05339
   (v1), https://arxiv.org/abs/2605.05339. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.Stability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Lyapunov Equivalence, Multi-Fault Induction, and Segment Partition

Core algebraic, quadratic-equivalence, class-$\mathcal{KL}$, and fault-schedule segment helpers
for the hybrid practical-ISS stability proof in `arXiv:2605.05339v1` (Hajieghrary and Schmitt,
2026), proved under standard Lean axioms.

## Main declarations

* `multiFaultLyapunovBound`, `multiFaultLyapunovBound_eq`, `multiFaultLyapunovBound_le_of_lt_one`,
  `multiFault_lyapunov_induction`, `multiFault_lyapunov_uniform_bound`: multi-fault geometric
  contraction sequence and explicit inductive bounds.
* `symmMatrix2MinEig`, `symmMatrix2MaxEig`, `dotProduct_symmMatrix2_eq`,
  `symmMatrix2_quadratic_ge_minEig`, `symmMatrix2_quadratic_le_maxEig`, `stackedErrorNormSq`,
  `stackedErrorNorm`, `generalTrackingLyapunov`, `modalTrackingLyapunov`,
  `generalCompositeLyapunov_quadratic_equiv`, `compositeLyapunov_quadratic_equiv`,
  `modalCompositeLyapunov_quadratic_equiv`: $2 \times 2$ quadratic norm-equivalence bounds.
* `expClassKL`, `isClassKL_expClassKL`, `isRelaxedClassKL_expClassKL`: exponential comparison
  functions in `ODE.IsClassKL` and `Dynamics.IsRelaxedClassKL`.
* `lastFaultTime`, `segLeft`, `segRight`, `missionSchedule`, `segSurvivorSet`,
  `trajectoryErrorNorm`, `segLeft_zero`, `segLeft_succ`, `segRight_castSucc`,
  `missionSchedule_eq_segLeft`, `missionSchedule_succ_eq_segRight`, `segSurvivorSet_succ_subset`,
  `segLeft_le_segRight`, `exists_active_segment`: fault-schedule segment partition and active
  survivor-set correspondence.

## Source correspondence

* `Section_IV_Stability_Analysis.tex`
  (`\label{thm:hybrid-stability}`, lines 259--320).
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

/-! ### 1. Multi-Fault Geometric Induction -/

section MultiFaultInduction

/-- Discrete geometric bound sequence `V_0, ρ V_0 + c, ρ (ρ V_0 + c) + c, ...` across
sequential cable-severance cycles. -/
def multiFaultLyapunovBound (rho c V0 : ℝ) : ℕ → ℝ
  | 0 => V0
  | k + 1 => rho * multiFaultLyapunovBound rho c V0 k + c

@[simp, grind =]
theorem multiFaultLyapunovBound_zero (rho c V0 : ℝ) :
    multiFaultLyapunovBound rho c V0 0 = V0 := rfl

@[simp, grind =]
theorem multiFaultLyapunovBound_succ (rho c V0 : ℝ) (k : ℕ) :
    multiFaultLyapunovBound rho c V0 (k + 1) = rho * multiFaultLyapunovBound rho c V0 k + c := rfl

/-- Closed-form geometric series identity for `multiFaultLyapunovBound` whenever `rho ≠ 1`. -/
theorem multiFaultLyapunovBound_eq {rho : ℝ} (hrho : rho ≠ 1) (c V0 : ℝ) (k : ℕ) :
    multiFaultLyapunovBound rho c V0 k = rho ^ k * V0 + c * (1 - rho ^ k) / (1 - rho) := by
  have h1m : 1 - rho ≠ 0 := sub_ne_zero.mpr hrho.symm
  induction k with
  | zero => simp
  | succ n ih =>
    rw [multiFaultLyapunovBound_succ, ih]
    field_simp
    ring

/-- Uniform upper bounds on `multiFaultLyapunovBound` in the contractive regime `0 ≤ rho < 1`
for nonnegative `V0` and `c`. -/
theorem multiFaultLyapunovBound_le_of_lt_one {rho c V0 : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hV0 : 0 ≤ V0) (hc : 0 ≤ c) (k : ℕ) :
    multiFaultLyapunovBound rho c V0 k ≤ rho ^ k * V0 + c / (1 - rho) ∧
      multiFaultLyapunovBound rho c V0 k ≤ V0 + c / (1 - rho) := by
  rw [multiFaultLyapunovBound_eq hrho1.ne]
  have hPowNonneg : 0 ≤ rho ^ k := pow_nonneg hrho0 k
  have hPowLeOne : rho ^ k ≤ 1 := pow_le_one₀ hrho0 hrho1.le
  have hOneSubPos : 0 < 1 - rho := sub_pos.mpr hrho1
  have hGeomLe : c * (1 - rho ^ k) / (1 - rho) ≤ c / (1 - rho) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hc (by linarith)) hOneSubPos.le
  have hInitLe : rho ^ k * V0 ≤ V0 := mul_le_of_le_one_left hV0 hPowLeOne
  exact ⟨by linarith, by linarith⟩

/-- Multi-fault geometric induction: any sequence `Vpre` satisfying
`Vpre (k + 1) ≤ rho * Vpre k + c` with `0 ≤ rho < 1` obeys the closed-form geometric envelope for
every `k < F`. -/
theorem multiFault_lyapunov_induction (F : ℕ) (Vpre : ℕ → ℝ) {rho c : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hStep : ∀ k, k + 1 < F → Vpre (k + 1) ≤ rho * Vpre k + c) :
    ∀ k, k < F → Vpre k ≤ rho ^ k * Vpre 0 + c * (1 - rho ^ k) / (1 - rho) := by
  have hBound : ∀ k, k < F → Vpre k ≤ multiFaultLyapunovBound rho c (Vpre 0) k := by
    intro k hk
    induction k with
    | zero => simp
    | succ n ih =>
      have hn : n < F := Nat.lt_of_succ_lt hk
      have hMul : rho * Vpre n ≤ rho * multiFaultLyapunovBound rho c (Vpre 0) n :=
        mul_le_mul_of_nonneg_left (ih hn) hrho0
      rw [multiFaultLyapunovBound_succ]
      linarith [hStep n hk]
  intro k hk
  rw [← multiFaultLyapunovBound_eq hrho1.ne]
  exact hBound k hk

/-- Uniform geometric bound on pre-fault Lyapunov values across all `k < F` in the contractive
regime `0 ≤ rho < 1`. -/
theorem multiFault_lyapunov_uniform_bound (F : ℕ) (Vpre : ℕ → ℝ) {rho c : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hV0 : 0 ≤ Vpre 0) (hc : 0 ≤ c)
    (hStep : ∀ k, k + 1 < F → Vpre (k + 1) ≤ rho * Vpre k + c) :
    ∀ k, k < F →
      Vpre k ≤ rho ^ k * Vpre 0 + c / (1 - rho) ∧ Vpre k ≤ Vpre 0 + c / (1 - rho) := by
  intro k hk
  have hInd := multiFault_lyapunov_induction F Vpre hrho0 hrho1 hStep k hk
  rw [← multiFaultLyapunovBound_eq hrho1.ne] at hInd
  obtain ⟨h1, h2⟩ := multiFaultLyapunovBound_le_of_lt_one hrho0 hrho1 hV0 hc k
  exact ⟨hInd.trans h1, hInd.trans h2⟩

end MultiFaultInduction

/-! ### 2. Quadratic Lyapunov Equivalence and Exponential Class-$\mathcal{KL}$ -/

section QuadraticEquivalence

/-- Minimum eigenvalue $\lambda_{\min}$ of a $2 \times 2$ real symmetric matrix `[[a, b], [b, d]]`.
-/
noncomputable def symmMatrix2MinEig (a b d : ℝ) : ℝ :=
  ((a + d) - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2

/-- Maximum eigenvalue $\lambda_{\max}$ of a $2 \times 2$ real symmetric matrix `[[a, b], [b, d]]`.
-/
noncomputable def symmMatrix2MaxEig (a b d : ℝ) : ℝ :=
  ((a + d) + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2

@[simp, grind =]
lemma symmMatrix2MinEig_def (a b d : ℝ) :
    symmMatrix2MinEig a b d = ((a + d) - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 := rfl

@[simp, grind =]
lemma symmMatrix2MaxEig_def (a b d : ℝ) :
    symmMatrix2MaxEig a b d = ((a + d) + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 := rfl

/-- Strict positivity of `symmMatrix2MinEig a b d` whenever `0 < a` and `0 < a * d - b ^ 2`. -/
theorem symmMatrix2MinEig_pos {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    0 < symmMatrix2MinEig a b d := by
  have had : 0 < a * d := by linarith [sq_nonneg b]
  have hd : 0 < d := pos_of_mul_pos_right had ha.le
  have hSum : 0 < a + d := add_pos ha hd
  have hSqLt : (a - d) ^ 2 + 4 * b ^ 2 < (a + d) ^ 2 := by linarith
  have hSqrtLt : Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) < a + d :=
    (Real.sqrt_lt' hSum).mpr hSqLt
  rw [symmMatrix2MinEig_def]
  linarith

/-- Ordering `symmMatrix2MinEig a b d ≤ symmMatrix2MaxEig a b d` for all real entries. -/
theorem symmMatrix2MinEig_le_maxEig (a b d : ℝ) :
    symmMatrix2MinEig a b d ≤ symmMatrix2MaxEig a b d := by
  rw [symmMatrix2MinEig_def, symmMatrix2MaxEig_def]
  linarith [Real.sqrt_nonneg ((a - d) ^ 2 + 4 * b ^ 2)]

/-- Explicit quadratic form formula for `symmMatrix2 a b d`. -/
theorem dotProduct_symmMatrix2_eq (a b d : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (symmMatrix2 a b d *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Quadratic lower bound `symmMatrix2MinEig a b d * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (M *ᵥ x)` for any
$2 \times 2$ real symmetric matrix `M = symmMatrix2 a b d`. -/
theorem symmMatrix2_quadratic_ge_minEig (a b d : ℝ) (x : Fin 2 → ℝ) :
    symmMatrix2MinEig a b d * (x 0 ^ 2 + x 1 ^ 2) ≤ dotProduct x (symmMatrix2 a b d *ᵥ x) := by
  rw [symmMatrix2MinEig_def, dotProduct_symmMatrix2_eq]
  set s := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hsSq : s ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |a - d| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hu : 0 ≤ s + (a - d) := by linarith [neg_le_abs (a - d), habs]
  have hv : 0 ≤ s - (a - d) := sub_nonneg.mpr ((le_abs_self (a - d)).trans habs)
  have huv : (s + (a - d)) * (s - (a - d)) = 4 * b ^ 2 := by linarith [hsSq]
  have hForm : 0 ≤ (s + (a - d)) * x 0 ^ 2 + 4 * b * x 0 * x 1 + (s - (a - d)) * x 1 ^ 2 := by
    by_cases hu0 : s + (a - d) = 0
    · have hb0 : b = 0 := by nlinarith [huv]
      have hZero : (0 : ℝ) * x 0 ^ 2 + 4 * 0 * x 0 * x 1 + (s - (a - d)) * x 1 ^ 2 =
          (s - (a - d)) * x 1 ^ 2 := by ring
      rw [hu0, hb0, hZero]
      exact mul_nonneg hv (sq_nonneg (x 1))
    · have huPos : 0 < s + (a - d) := lt_of_le_of_ne hu (Ne.symm hu0)
      have hMul : 0 ≤ (s + (a - d)) *
          ((s + (a - d)) * x 0 ^ 2 + 4 * b * x 0 * x 1 + (s - (a - d)) * x 1 ^ 2) := by
        have hEq : (s + (a - d)) *
            ((s + (a - d)) * x 0 ^ 2 + 4 * b * x 0 * x 1 + (s - (a - d)) * x 1 ^ 2) =
            ((s + (a - d)) * x 0 + 2 * b * x 1) ^ 2 +
              ((s + (a - d)) * (s - (a - d)) - 4 * b ^ 2) * x 1 ^ 2 := by ring
        rw [hEq, huv, sub_self, zero_mul, add_zero]
        exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hMul huPos
  linarith

/-- Quadratic upper bound `x ⬝ᵥ (M *ᵥ x) ≤ symmMatrix2MaxEig a b d * (x 0 ^ 2 + x 1 ^ 2)` for any
$2 \times 2$ real symmetric matrix `M = symmMatrix2 a b d`. -/
theorem symmMatrix2_quadratic_le_maxEig (a b d : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (symmMatrix2 a b d *ᵥ x) ≤ symmMatrix2MaxEig a b d * (x 0 ^ 2 + x 1 ^ 2) := by
  have hNeg := symmMatrix2_quadratic_ge_minEig (-a) (-b) (-d) x
  rw [symmMatrix2MinEig_def, dotProduct_symmMatrix2_eq] at hNeg
  rw [symmMatrix2MaxEig_def, dotProduct_symmMatrix2_eq]
  have hSq : (-a - -d) ^ 2 + 4 * (-b) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := by ring
  rw [hSq] at hNeg
  linarith

/-- Stacked tracking-and-tension squared Euclidean norm `∑ i, (‖ep i‖^2 + ‖ev i‖^2 + (epsT i)^2)`
over a finite survivor index type `S`. -/
noncomputable def stackedErrorNormSq {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) : ℝ :=
  ∑ i : S, (‖ep i‖ ^ 2 + ‖ev i‖ ^ 2 + (epsT i) ^ 2)

/-- Stacked tracking-and-tension Euclidean norm `‖ξ‖` over a finite survivor index type `S`. -/
noncomputable def stackedErrorNorm {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) : ℝ :=
  Real.sqrt (stackedErrorNormSq ep ev epsT)

@[simp, grind =]
lemma stackedErrorNormSq_def {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) :
    stackedErrorNormSq ep ev epsT = ∑ i : S, (‖ep i‖ ^ 2 + ‖ev i‖ ^ 2 + (epsT i) ^ 2) := rfl

@[simp, grind =]
lemma stackedErrorNorm_def {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) :
    stackedErrorNorm ep ev epsT = Real.sqrt (stackedErrorNormSq ep ev epsT) := rfl

theorem stackedErrorNormSq_nonneg {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) :
    0 ≤ stackedErrorNormSq ep ev epsT :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem stackedErrorNorm_nonneg {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) :
    0 ≤ stackedErrorNorm ep ev epsT :=
  Real.sqrt_nonneg _

theorem stackedErrorNorm_sq {S : Type*} [Fintype S]
    (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ) :
    stackedErrorNorm ep ev epsT ^ 2 = stackedErrorNormSq ep ev epsT :=
  Real.sq_sqrt (stackedErrorNormSq_nonneg ep ev epsT)

/-- General 3D multi-UAV tracking Lyapunov function parameterized by $2 \times 2$ altitude and
horizontal Lyapunov matrices `PZ` and `PXY`. -/
noncomputable def generalTrackingLyapunov {S : Type*} [Fintype S]
    (PZ PXY : Matrix (Fin 2) (Fin 2) ℝ) (wZ wXY : ℝ) (ep ev : S → Fin 3 → ℝ) : ℝ :=
  ∑ i : S, (wZ * droneChannelLyapunov PZ (ep i 2) (ev i 2) +
    wXY * (droneChannelLyapunov PXY (ep i 0) (ev i 0) +
      droneChannelLyapunov PXY (ep i 1) (ev i 1)))

@[simp, grind =]
theorem generalTrackingLyapunov_def {S : Type*} [Fintype S]
    (PZ PXY : Matrix (Fin 2) (Fin 2) ℝ) (wZ wXY : ℝ) (ep ev : S → Fin 3 → ℝ) :
    generalTrackingLyapunov PZ PXY wZ wXY ep ev =
      ∑ i : S, (wZ * droneChannelLyapunov PZ (ep i 2) (ev i 2) +
        wXY * (droneChannelLyapunov PXY (ep i 0) (ev i 0) +
          droneChannelLyapunov PXY (ep i 1) (ev i 1))) := rfl

/-- Modal 3D multi-UAV tracking Lyapunov function built from `modalLyapunovP 100 24` and
`modalLyapunovP 30 15`. -/
noncomputable def modalTrackingLyapunov {S : Type*} [Fintype S]
    (wZ wXY : ℝ) (ep ev : S → Fin 3 → ℝ) : ℝ :=
  generalTrackingLyapunov (modalLyapunovP 100 24) (modalLyapunovP 30 15) wZ wXY ep ev

@[simp, grind =]
theorem modalTrackingLyapunov_def {S : Type*} [Fintype S]
    (wZ wXY : ℝ) (ep ev : S → Fin 3 → ℝ) :
    modalTrackingLyapunov wZ wXY ep ev =
      generalTrackingLyapunov (modalLyapunovP 100 24) (modalLyapunovP 30 15) wZ wXY ep ev := rfl

private lemma norm_sq_fin3_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma channel_quadratic_sandwich {a b d w cLo cHi u v : ℝ}
    (hw : 0 ≤ w) (hLo : cLo ≤ w * symmMatrix2MinEig a b d / 2)
    (hHi : w * symmMatrix2MaxEig a b d / 2 ≤ cHi) :
    cLo * (u ^ 2 + v ^ 2) ≤ w * droneChannelLyapunov (symmMatrix2 a b d) u v ∧
      w * droneChannelLyapunov (symmMatrix2 a b d) u v ≤ cHi * (u ^ 2 + v ^ 2) := by
  have hGe := symmMatrix2_quadratic_ge_minEig a b d ![u, v]
  have hLe := symmMatrix2_quadratic_le_maxEig a b d ![u, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hGe hLe
  rw [droneChannelLyapunov_def]
  have hSq : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  set q := dotProduct ![u, v] (symmMatrix2 a b d *ᵥ ![u, v])
  change cLo * (u ^ 2 + v ^ 2) ≤ w * ((1 / 2 : ℝ) * q) ∧
    w * ((1 / 2 : ℝ) * q) ≤ cHi * (u ^ 2 + v ^ 2)
  have h1 : w * ((1 / 2 : ℝ) * q) = (w * symmMatrix2MinEig a b d / 2) * (u ^ 2 + v ^ 2) +
      (w / 2) * (q - symmMatrix2MinEig a b d * (u ^ 2 + v ^ 2)) := by ring
  have h2 : (w * symmMatrix2MaxEig a b d / 2) * (u ^ 2 + v ^ 2) - w * ((1 / 2 : ℝ) * q) =
      (w / 2) * (symmMatrix2MaxEig a b d * (u ^ 2 + v ^ 2) - q) := by ring
  have hp1 : 0 ≤ (w / 2) * (q - symmMatrix2MinEig a b d * (u ^ 2 + v ^ 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hGe)
  have hp2 : 0 ≤ (w / 2) * (symmMatrix2MaxEig a b d * (u ^ 2 + v ^ 2) - q) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hLe)
  have hcLoMul : cLo * (u ^ 2 + v ^ 2) ≤ (w * symmMatrix2MinEig a b d / 2) * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right hLo hSq
  have hcHiMul : (w * symmMatrix2MaxEig a b d / 2) * (u ^ 2 + v ^ 2) ≤ cHi * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right hHi hSq
  exact ⟨by linarith, by linarith⟩

/-- General quadratic equivalence sandwiching `compositeLyapunov` built from arbitrary symmetric
positive-definite $2 \times 2$ channel matrices against `stackedErrorNormSq`. -/
theorem generalCompositeLyapunov_quadratic_equiv
    {aZ bZ dZ aXY bXY dXY wZ wXY kappaV : ℝ}
    (haZ : 0 < aZ) (hdetZ : 0 < aZ * dZ - bZ ^ 2)
    (haXY : 0 < aXY) (hdetXY : 0 < aXY * dXY - bXY ^ 2)
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV) :
    let PZ := symmMatrix2 aZ bZ dZ
    let PXY := symmMatrix2 aXY bXY dXY
    let cLow := min (min (wZ * symmMatrix2MinEig aZ bZ dZ / 2)
      (wXY * symmMatrix2MinEig aXY bXY dXY / 2)) (kappaV / 2)
    let cHigh := max (max (wZ * symmMatrix2MaxEig aZ bZ dZ / 2)
      (wXY * symmMatrix2MaxEig aXY bXY dXY / 2)) (kappaV / 2)
    0 < cLow ∧ cLow ≤ cHigh ∧
      ∀ {S : Type*} [Fintype S] (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ),
        cLow * stackedErrorNormSq ep ev epsT ≤
          compositeLyapunov
            (generalTrackingLyapunov PZ PXY wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j))
            kappaV epsT ∧
        compositeLyapunov
            (generalTrackingLyapunov PZ PXY wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j))
            kappaV epsT ≤
          cHigh * stackedErrorNormSq ep ev epsT := by
  intro PZ PXY cLow cHigh
  have hMinZ : 0 < symmMatrix2MinEig aZ bZ dZ := symmMatrix2MinEig_pos haZ hdetZ
  have hMinXY : 0 < symmMatrix2MinEig aXY bXY dXY := symmMatrix2MinEig_pos haXY hdetXY
  have hcLowPos : 0 < cLow := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hZLe : wZ * symmMatrix2MinEig aZ bZ dZ / 2 ≤ wZ * symmMatrix2MaxEig aZ bZ dZ / 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (symmMatrix2MinEig_le_maxEig aZ bZ dZ) hwZ.le) zero_le_two
  have hcLowLeHigh : cLow ≤ cHigh :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (hZLe.trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨hcLowPos, hcLowLeHigh, fun {S} _ ep ev epsT ↦ ?_⟩
  set cLo := cLow
  set cHi := cHigh
  have hc1 : cLo ≤ wZ * symmMatrix2MinEig aZ bZ dZ / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : cLo ≤ wXY * symmMatrix2MinEig aXY bXY dXY / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : cLo ≤ kappaV / 2 := min_le_right _ _
  have hd1 : wZ * symmMatrix2MaxEig aZ bZ dZ / 2 ≤ cHi :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hd2 : wXY * symmMatrix2MaxEig aXY bXY dXY / 2 ≤ cHi :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hd3 : kappaV / 2 ≤ cHi := le_max_right _ _
  have hAgent : ∀ i : S,
      cLo * (‖ep i‖ ^ 2 + ‖ev i‖ ^ 2 + (epsT i) ^ 2) ≤
        (wZ * droneChannelLyapunov PZ (ep i 2) (ev i 2) +
          wXY * (droneChannelLyapunov PXY (ep i 0) (ev i 0) +
            droneChannelLyapunov PXY (ep i 1) (ev i 1))) + (kappaV / 2) * (epsT i) ^ 2 ∧
      (wZ * droneChannelLyapunov PZ (ep i 2) (ev i 2) +
        wXY * (droneChannelLyapunov PXY (ep i 0) (ev i 0) +
          droneChannelLyapunov PXY (ep i 1) (ev i 1))) + (kappaV / 2) * (epsT i) ^ 2 ≤
        cHi * (‖ep i‖ ^ 2 + ‖ev i‖ ^ 2 + (epsT i) ^ 2) := by
    intro i
    obtain ⟨hZL, hZH⟩ := channel_quadratic_sandwich hwZ.le hc1 hd1 (u := ep i 2) (v := ev i 2)
    obtain ⟨hXL, hXH⟩ := channel_quadratic_sandwich hwXY.le hc2 hd2 (u := ep i 0) (v := ev i 0)
    obtain ⟨hYL, hYH⟩ := channel_quadratic_sandwich hwXY.le hc2 hd2 (u := ep i 1) (v := ev i 1)
    have hTL : cLo * (epsT i) ^ 2 ≤ (kappaV / 2) * (epsT i) ^ 2 :=
      mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
    have hTH : (kappaV / 2) * (epsT i) ^ 2 ≤ cHi * (epsT i) ^ 2 :=
      mul_le_mul_of_nonneg_right hd3 (sq_nonneg _)
    rw [norm_sq_fin3_eq (ep i), norm_sq_fin3_eq (ev i)]
    exact ⟨by linarith, by linarith⟩
  have hSumEq :
      compositeLyapunov
        (generalTrackingLyapunov PZ PXY wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j))
        kappaV epsT =
      ∑ i : S,
        ((wZ * droneChannelLyapunov PZ (ep i 2) (ev i 2) +
          wXY * (droneChannelLyapunov PXY (ep i 0) (ev i 0) +
            droneChannelLyapunov PXY (ep i 1) (ev i 1))) + (kappaV / 2) * (epsT i) ^ 2) := by
    simp only [compositeLyapunov_def, generalTrackingLyapunov_def, tensionLyapunov_def,
      Finset.mul_sum, Finset.sum_add_distrib]
  rw [hSumEq, stackedErrorNormSq_def, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hAgent i).1, Finset.sum_le_sum fun i _ ↦ (hAgent i).2⟩

/-- Explicit quadratic norm equivalence for `compositeLyapunov` built from `trackingLyapunov`
(`altitudeLyapunovP` and `horizontalLyapunovP`). -/
theorem compositeLyapunov_quadratic_equiv {wZ wXY kappaV : ℝ}
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV) :
    ∃ cLow cHigh : ℝ, 0 < cLow ∧ cLow ≤ cHigh ∧
      ∀ {S : Type*} [Fintype S] (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ),
        cLow * stackedErrorNormSq ep ev epsT ≤
          compositeLyapunov
            (trackingLyapunov wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j)) kappaV epsT ∧
        compositeLyapunov
            (trackingLyapunov wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j)) kappaV epsT ≤
          cHigh * stackedErrorNormSq ep ev epsT := by
  obtain ⟨hPos, hLe, hEquiv⟩ := generalCompositeLyapunov_quadratic_equiv
    (aZ := (24 ^ 2 + 100 * (100 + 1)) / (2 * 100 * 24)) (bZ := 1 / (2 * 100))
    (dZ := (100 + 1) / (2 * 100 * 24))
    (aXY := (15 ^ 2 + 30 * (30 + 1)) / (2 * 30 * 15)) (bXY := 1 / (2 * 30))
    (dXY := (30 + 1) / (2 * 30 * 15))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwZ hwXY hKappa
  refine ⟨_, _, hPos, hLe, fun {S} _ ep ev epsT ↦ ?_⟩
  rw [trackingLyapunov_def]
  simp only [altitudeLyapunovP_def, horizontalLyapunovP_def, lyapunovMatrix2_def]
  simpa [generalTrackingLyapunov_def] using hEquiv ep ev epsT

/-- Explicit quadratic norm equivalence for `compositeLyapunov` built from
`modalTrackingLyapunov` (`modalLyapunovP 100 24` and `modalLyapunovP 30 15`). -/
theorem modalCompositeLyapunov_quadratic_equiv {wZ wXY kappaV : ℝ}
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV) :
    ∃ cLow cHigh : ℝ, 0 < cLow ∧ cLow ≤ cHigh ∧
      ∀ {S : Type*} [Fintype S] (ep ev : S → EuclideanSpace ℝ (Fin 3)) (epsT : S → ℝ),
        cLow * stackedErrorNormSq ep ev epsT ≤
          compositeLyapunov
            (modalTrackingLyapunov wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j)) kappaV epsT ∧
        compositeLyapunov
            (modalTrackingLyapunov wZ wXY (fun i j ↦ ep i j) (fun i j ↦ ev i j)) kappaV epsT ≤
          cHigh * stackedErrorNormSq ep ev epsT := by
  obtain ⟨hPos, hLe, hEquiv⟩ := generalCompositeLyapunov_quadratic_equiv
    (aZ := 24 ^ 2 - 2 * 100) (bZ := 24) (dZ := 2)
    (aXY := 15 ^ 2 - 2 * 30) (bXY := 15) (dXY := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwZ hwXY hKappa
  refine ⟨_, _, hPos, hLe, fun {S} _ ep ev epsT ↦ ?_⟩
  rw [modalTrackingLyapunov_def]
  simp only [modalLyapunovP_def]
  simpa [generalTrackingLyapunov_def] using hEquiv ep ev epsT

/-- Exponential class-$\mathcal{KL}$ comparison function `(r, s) ↦ gain * r * exp (-rate * s)`. -/
noncomputable def expClassKL (gain rate : ℝ) (r s : ℝ) : ℝ :=
  gain * r * Real.exp (-rate * s)

@[simp, grind =]
lemma expClassKL_def (gain rate r s : ℝ) :
    expClassKL gain rate r s = gain * r * Real.exp (-rate * s) := rfl

/-- For positive `gain` and positive decay `rate`, `expClassKL gain rate` is an `ODE.IsClassKL`
comparison function. -/
theorem isClassKL_expClassKL {gain rate : ℝ} (hGain : 0 < gain) (hRate : 0 < rate) :
    ODE.IsClassKL (expClassKL gain rate) :=
  ODE.isClassKL_mul_exp hGain hRate

/-- For positive `gain` and positive decay `rate`, `expClassKL gain rate` is a relaxed
Goebel--Sanfelice--Teel class-$\mathcal{KL}$ function (`Dynamics.IsRelaxedClassKL`). -/
theorem isRelaxedClassKL_expClassKL {gain rate : ℝ} (hGain : 0 < gain) (hRate : 0 < rate) :
    Dynamics.IsRelaxedClassKL (expClassKL gain rate) :=
  (isClassKL_expClassKL hGain hRate).isRelaxedClassKL

end QuadraticEquivalence

/-! ### 3. Mission Segment Partition and Active Survivor Sets -/

section SegmentPartition

/-- Most recent fault occurrence time `σ.tStar j ≤ t`, defaulting to `t0` prior to the first
fault or when `F = 0`. -/
noncomputable def lastFaultTime (t0 : ℝ) : ∀ {F : ℕ}, (Fin F → ℝ) → ℝ → ℝ
  | 0, _, _ => t0
  | F + 1, tStar, t =>
    if tStar ⟨F, Nat.lt_succ_self F⟩ ≤ t then tStar ⟨F, Nat.lt_succ_self F⟩
    else lastFaultTime t0 (fun j : Fin F ↦ tStar j.castSucc) t

@[simp]
lemma lastFaultTime_zero (t0 : ℝ) (tStar : Fin 0 → ℝ) (t : ℝ) :
    lastFaultTime t0 tStar t = t0 := rfl

/-- Left endpoint of segment `k : Fin (F + 1)` partitioning `[tPickup, T]` at fault times. -/
def segLeft (tPickup : ℝ) {F : ℕ} (tStar : Fin F → ℝ) (k : Fin (F + 1)) : ℝ :=
  if h : k.1 = 0 then tPickup else tStar ⟨k.1 - 1, by omega⟩

theorem segLeft_def (tPickup : ℝ) {F : ℕ} (tStar : Fin F → ℝ) (k : Fin (F + 1)) :
    segLeft tPickup tStar k = if h : k.1 = 0 then tPickup else tStar ⟨k.1 - 1, by omega⟩ := rfl

/-- Right endpoint of segment `k : Fin (F + 1)` partitioning `[tPickup, T]` at fault times. -/
def segRight (T : ℝ) {F : ℕ} (tStar : Fin F → ℝ) (k : Fin (F + 1)) : ℝ :=
  if h : k.1 < F then tStar ⟨k.1, h⟩ else T

theorem segRight_def (T : ℝ) {F : ℕ} (tStar : Fin F → ℝ) (k : Fin (F + 1)) :
    segRight T tStar k = if h : k.1 < F then tStar ⟨k.1, h⟩ else T := rfl

/-- Extended mission event schedule `tPickup, t_0⋆, ..., t_{F-1}⋆, T, T, ...` on `ℕ`. -/
def missionSchedule (tPickup T : ℝ) {F : ℕ} (tStar : Fin F → ℝ) : ℕ → ℝ
  | 0 => tPickup
  | k + 1 => if h : k < F then tStar ⟨k, h⟩ else T

/-- Active surviving cable index set on segment `k : Fin (F + 1)`. -/
noncomputable def segSurvivorSet (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (k : Fin (F + 1)) : Finset (Fin N) :=
  if h : k.1 = 0 then Finset.univ else survivorSetAt N F tStar iStar (tStar ⟨k.1 - 1, by omega⟩)

theorem segSurvivorSet_def (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (k : Fin (F + 1)) :
    segSurvivorSet N F tStar iStar k =
      if h : k.1 = 0 then Finset.univ
      else survivorSetAt N F tStar iStar (tStar ⟨k.1 - 1, by omega⟩) := rfl

@[simp]
theorem segSurvivorSet_zero {N F : ℕ} {tStar : Fin F → ℝ} {iStar : Fin F → Fin N} :
    segSurvivorSet N F tStar iStar 0 = Finset.univ := by
  simp [segSurvivorSet_def]

theorem segSurvivorSet_of_pos {N F : ℕ} {tStar : Fin F → ℝ} {iStar : Fin F → Fin N}
    {k : Fin (F + 1)} (hk : 0 < k.1) :
    segSurvivorSet N F tStar iStar k =
      survivorSetAt N F tStar iStar (tStar ⟨k.1 - 1, by omega⟩) := by
  simp [segSurvivorSet_def, hk.ne']

/-- Stacked tracking-and-tension error norm `‖ξ(t)‖` over the active survivor set
`survivorSetAt N F tStar iStar t`. -/
noncomputable def trajectoryErrorNorm (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (ep ev : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (epsT : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  stackedErrorNorm
    (fun i : survivorSetAt N F tStar iStar t ↦ ep i.1 t)
    (fun i : survivorSetAt N F tStar iStar t ↦ ev i.1 t)
    (fun i : survivorSetAt N F tStar iStar t ↦ epsT i.1 t)

@[simp, grind =]
theorem trajectoryErrorNorm_def (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (ep ev : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)) (epsT : Fin N → ℝ → ℝ) (t : ℝ) :
    trajectoryErrorNorm N F tStar iStar ep ev epsT t =
      stackedErrorNorm
        (fun i : survivorSetAt N F tStar iStar t ↦ ep i.1 t)
        (fun i : survivorSetAt N F tStar iStar t ↦ ev i.1 t)
        (fun i : survivorSetAt N F tStar iStar t ↦ epsT i.1 t) := rfl

/-- Pre-fault composite Lyapunov evaluation `V(t_k⋆⁻)` at fault index `k < F` (and `0` for
`k ≥ F`). -/
noncomputable def preFaultCompositeLyapunov (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (PZ PXY : Matrix (Fin 2) (Fin 2) ℝ) (wZ wXY kappaV : ℝ)
    (ep ev : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (epsT_seg : Fin (F + 1) → Fin N → ℝ → ℝ) (k : ℕ) : ℝ :=
  if h : k < F then
    let S := segSurvivorSet N F tStar iStar ⟨k, Nat.lt_succ_of_lt h⟩
    compositeLyapunov
      (generalTrackingLyapunov PZ PXY wZ wXY
        (fun i : S ↦ fun j ↦ ep i.1 (tStar ⟨k, h⟩) j)
        (fun i : S ↦ fun j ↦ ev i.1 (tStar ⟨k, h⟩) j))
      kappaV (fun i : S ↦ epsT_seg ⟨k, Nat.lt_succ_of_lt h⟩ i.1 (tStar ⟨k, h⟩))
  else 0

@[simp, grind =]
theorem preFaultCompositeLyapunov_def (N F : ℕ) (tStar : Fin F → ℝ) (iStar : Fin F → Fin N)
    (PZ PXY : Matrix (Fin 2) (Fin 2) ℝ) (wZ wXY kappaV : ℝ)
    (ep ev : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (epsT_seg : Fin (F + 1) → Fin N → ℝ → ℝ) (k : ℕ) :
    preFaultCompositeLyapunov N F tStar iStar PZ PXY wZ wXY kappaV ep ev epsT_seg k =
      if h : k < F then
        let S := segSurvivorSet N F tStar iStar ⟨k, Nat.lt_succ_of_lt h⟩
        compositeLyapunov
          (generalTrackingLyapunov PZ PXY wZ wXY
            (fun i : S ↦ fun j ↦ ep i.1 (tStar ⟨k, h⟩) j)
            (fun i : S ↦ fun j ↦ ev i.1 (tStar ⟨k, h⟩) j))
          kappaV (fun i : S ↦ epsT_seg ⟨k, Nat.lt_succ_of_lt h⟩ i.1 (tStar ⟨k, h⟩))
      else 0 := rfl

@[simp]
theorem segLeft_zero {tPickup : ℝ} {F : ℕ} {tStar : Fin F → ℝ} :
    segLeft tPickup tStar 0 = tPickup := rfl

theorem segLeft_of_pos {tPickup : ℝ} {F : ℕ} {tStar : Fin F → ℝ}
    {k : Fin (F + 1)} (hk : 0 < k.1) :
    segLeft tPickup tStar k = tStar ⟨k.1 - 1, by omega⟩ := by
  simp [segLeft_def, hk.ne']

@[simp]
theorem segLeft_succ {tPickup : ℝ} {F : ℕ} {tStar : Fin F → ℝ} (k : Fin F) :
    segLeft tPickup tStar k.succ = tStar k := by
  simp [segLeft_def]

@[simp]
theorem segRight_castSucc {T : ℝ} {F : ℕ} {tStar : Fin F → ℝ} (k : Fin F) :
    segRight T tStar k.castSucc = tStar k := by
  simp [segRight_def, k.isLt]

theorem segRight_of_lt {T : ℝ} {F : ℕ} {tStar : Fin F → ℝ}
    {k : Fin (F + 1)} (hk : k.1 < F) :
    segRight T tStar k = tStar ⟨k.1, hk⟩ := by
  simp [segRight_def, hk]

theorem segRight_of_not_lt {T : ℝ} {F : ℕ} {tStar : Fin F → ℝ}
    {k : Fin (F + 1)} (hk : ¬ k.1 < F) :
    segRight T tStar k = T := by
  simp [segRight_def, hk]

theorem missionSchedule_eq_segLeft (tPickup T : ℝ) {F : ℕ} (tStar : Fin F → ℝ)
    (k : Fin (F + 1)) : missionSchedule tPickup T tStar k.1 = segLeft tPickup tStar k := by
  cases h : k.1 with
  | zero => simp [missionSchedule, segLeft, h]
  | succ m => simp [missionSchedule, segLeft, h, show m < F by omega]

theorem missionSchedule_succ_eq_segRight (tPickup T : ℝ) {F : ℕ} (tStar : Fin F → ℝ)
    (k : Fin (F + 1)) : missionSchedule tPickup T tStar (k.1 + 1) = segRight T tStar k := by
  by_cases h : k.1 < F
  · simp [missionSchedule, segRight, h]
  · simp [missionSchedule, segRight, h]

theorem segSurvivorSet_succ_subset {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (k : Fin F) :
    segSurvivorSet N F σ.tStar σ.iStar k.succ ⊆ segSurvivorSet N F σ.tStar σ.iStar k.castSucc := by
  by_cases hk0 : k.1 = 0
  · simp [segSurvivorSet, hk0]
  · simp only [segSurvivorSet, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, Fin.val_castSucc, hk0]
    intro i hi
    rw [mem_survivorSetAt_iff] at hi ⊢
    intro j hj
    exact hi j (hj.trans (σ.htMono.monotone (Fin.mk_le_mk.mpr (by omega))))

theorem segLeft_le_segRight {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {tPickup T : ℝ} (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (k : Fin (F + 1)) : segLeft tPickup σ.tStar k ≤ segRight T σ.tStar k := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · simp [segLeft, segRight, hHoriz0 rfl]
  · obtain ⟨hStart, hEnd⟩ := hHorizPos hF
    by_cases hk0 : k.1 = 0
    · simp only [segLeft, segRight, hk0, ↓reduceDIte, hF]
      exact hStart.le
    · by_cases hkF : k.1 < F
      · simp only [segLeft, segRight, hk0, hkF, ↓reduceDIte]
        exact (σ.htMono (Fin.mk_lt_mk.mpr (by omega))).le
      · have hkEq : k.1 = F := by omega
        simp only [segLeft, segRight, hk0, hkF, ↓reduceDIte]
        have hIdx : (⟨k.1 - 1, by omega⟩ : Fin F) = ⟨F - 1, Nat.sub_lt hF Nat.one_pos⟩ := by
          simp [hkEq]
        rw [hIdx]
        exact hEnd

private lemma lastFaultTime_of_lt {t0 : ℝ} :
    ∀ {F : ℕ} (tStar : Fin F → ℝ) {t : ℝ},
      (∀ j : Fin F, t < tStar j) → lastFaultTime t0 tStar t = t0
  | 0, _, _, _ => rfl
  | F + 1, tStar, t, hlt => by
    have hnot : ¬ (tStar ⟨F, Nat.lt_succ_self F⟩ ≤ t) := not_le.mpr (hlt ⟨F, Nat.lt_succ_self F⟩)
    simp only [lastFaultTime, hnot, ↓reduceIte]
    exact lastFaultTime_of_lt (fun j : Fin F ↦ tStar j.castSucc) fun j ↦ hlt j.castSucc

private lemma lastFaultTime_of_ge_last {t0 : ℝ} {F : ℕ} (tStar : Fin (F + 1) → ℝ) {t : ℝ}
    (hle : tStar ⟨F, Nat.lt_succ_self F⟩ ≤ t) :
    lastFaultTime t0 tStar t = tStar ⟨F, Nat.lt_succ_self F⟩ := by
  simp [lastFaultTime, hle]

private lemma lastFaultTime_eq_on_segment {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    (tPickup : ℝ) :
    ∀ {m : ℕ} (hm : m ≤ F) {t : ℝ},
      (m = 0 → t < segRight (t + 1) σ.tStar ⟨0, Nat.succ_pos F⟩) →
      (∀ h : 0 < m, σ.tStar ⟨m - 1, by omega⟩ ≤ t ∧
        (m < F → t < segRight (t + 1) σ.tStar ⟨m, by omega⟩)) →
      lastFaultTime tPickup σ.tStar t = segLeft tPickup σ.tStar ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction F with
  | zero =>
    intro m hm t _ _
    have hm0 : m = 0 := by omega
    subst hm0
    simp [segLeft]
  | succ F' ih =>
    intro m hm t hm0 hmPos
    rcases eq_or_lt_of_le hm with rfl | hmLt
    · obtain ⟨hGe, _⟩ := hmPos (Nat.succ_pos F')
      simp only [segLeft, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      exact lastFaultTime_of_ge_last σ.tStar hGe
    · have hmLe : m ≤ F' := Nat.lt_succ_iff.mp hmLt
      have hTopLt : t < σ.tStar ⟨F', Nat.lt_succ_self F'⟩ := by
        rcases Nat.eq_zero_or_pos m with rfl | hmP
        · have h0 := hm0 rfl
          simp only [segRight, Nat.succ_pos F', ↓reduceDIte] at h0
          exact h0.trans_le (σ.htMono.monotone (Fin.mk_le_mk.mpr (by omega)))
        · obtain ⟨_, hLt⟩ := hmPos hmP
          have hLt' := hLt hmLt
          simp only [segRight, hmLt, ↓reduceDIte] at hLt'
          exact hLt'.trans_le (σ.htMono.monotone (Fin.mk_le_mk.mpr (by omega)))
      have hNotTop : ¬ (σ.tStar ⟨F', Nat.lt_succ_self F'⟩ ≤ t) := not_le.mpr hTopLt
      simp only [lastFaultTime, hNotTop, ↓reduceIte]
      let σ' : FaultSchedule N F' L g :=
        { tStar := fun j : Fin F' ↦ σ.tStar j.castSucc
          iStar := fun j : Fin F' ↦ σ.iStar j.castSucc
          hF := by have := σ.hF; omega
          ht0 := fun j ↦ σ.ht0 j.castSucc
          htMono := fun a b hab ↦ σ.htMono (Fin.castSucc_lt_castSucc_iff.mpr hab)
          hDwell := fun k ↦ by
            have hd := σ.hDwell ⟨k.1, by omega⟩
            simpa using hd
          hInSurv := fun k hmem ↦ by
            apply σ.hInSurv k.castSucc
            rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
            exact Finset.mem_image.mpr ⟨⟨j.1.castSucc, Fin.castSucc_lt_castSucc_iff.mpr j.2⟩,
              Finset.mem_univ _, hj⟩ }
      have hRec := ih σ' hmLe (t := t)
        (fun h0 ↦ by
          have h0' := hm0 h0
          rcases Nat.eq_zero_or_pos F' with rfl | hF'
          · simp [segRight]
          · simp only [segRight, Nat.succ_pos, ↓reduceDIte] at h0'
            simp only [segRight, hF', ↓reduceDIte]
            simpa [σ'] using h0')
        (fun hmP ↦ by
          obtain ⟨hGe, hLt⟩ := hmPos hmP
          refine ⟨hGe, fun hmF' ↦ ?_⟩
          have hLt' := hLt (by omega)
          simp only [segRight, hmF', show m < F' + 1 by omega, ↓reduceDIte] at hLt' ⊢
          simpa [σ'] using hLt')
      convert hRec using 1
      rcases Nat.eq_zero_or_pos m with rfl | hmP <;> simp [segLeft, σ']

/-- Active inter-fault segment decomposition for any instant `t ∈ [tPickup, T]`. -/
theorem exists_active_segment {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {tPickup T : ℝ} (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc tPickup T) :
    ∃ k : Fin (F + 1),
      t ∈ Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) ∧
      (k.1 < F → t < segRight T σ.tStar k) ∧
      survivorSetAt N F σ.tStar σ.iStar t = segSurvivorSet N F σ.tStar σ.iStar k ∧
      lastFaultTime tPickup σ.tStar t = segLeft tPickup σ.tStar k := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, fun h ↦ absurd h (Nat.not_lt_zero 0), ?_, rfl⟩
    · simpa [segLeft, segRight] using ht
    · ext i; simp [segSurvivorSet]
  · by_cases ht0 : t < σ.tStar ⟨0, hF⟩
    · refine ⟨⟨0, Nat.succ_pos F⟩, ⟨ht.1, by simp [segRight, hF, ht0.le]⟩,
        fun _ ↦ by simp [segRight, hF, ht0], ?_, ?_⟩
      · ext i
        simp only [mem_survivorSetAt_iff, segSurvivorSet, ↓reduceDIte, Finset.mem_univ, iff_true]
        intro j hj
        have h0j : σ.tStar ⟨0, hF⟩ ≤ σ.tStar j :=
          σ.htMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
        linarith
      · exact lastFaultTime_of_lt σ.tStar fun j ↦
          lt_of_lt_of_le ht0 (σ.htMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
    · push Not at ht0
      let S : Finset (Fin F) := Finset.univ.filter fun j : Fin F ↦ σ.tStar j ≤ t
      have hSne : S.Nonempty := ⟨⟨0, hF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩⟩
      let m : Fin F := S.max' hSne
      have hmMem := Finset.mem_filter.mp (S.max'_mem hSne)
      have hmLe : σ.tStar m ≤ t := hmMem.2
      have hmMax : ∀ j : Fin F, σ.tStar j ≤ t ↔ j ≤ m := by
        intro j
        refine ⟨fun hj ↦ S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
          fun hj ↦ (σ.htMono.monotone hj).trans hmLe⟩
      have hLtRight : m.1 + 1 < F → t < segRight T σ.tStar m.succ := by
        intro hm1
        simp only [segRight, Fin.val_succ, hm1, ↓reduceDIte]
        by_contra hnot
        push Not at hnot
        have hle : m.1 + 1 ≤ m.1 := Fin.le_iff_val_le_val.mp ((hmMax ⟨m.1 + 1, hm1⟩).mp hnot)
        omega
      have hInIcc : t ∈ Set.Icc (segLeft tPickup σ.tStar m.succ) (segRight T σ.tStar m.succ) := by
        refine ⟨by simpa [segLeft] using hmLe, ?_⟩
        by_cases hm1 : m.1 + 1 < F
        · exact (hLtRight hm1).le
        · simp only [segRight, Fin.val_succ, hm1, ↓reduceDIte]
          exact ht.2
      have hSurv :
          survivorSetAt N F σ.tStar σ.iStar t = segSurvivorSet N F σ.tStar σ.iStar m.succ := by
        ext i
        simp only [mem_survivorSetAt_iff, segSurvivorSet, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        constructor
        · intro h j hj
          exact h j ((hmMax j).mpr (σ.htMono.le_iff_le.mp hj))
        · intro h j hj
          exact h j (σ.htMono.monotone ((hmMax j).mp hj))
      have hLast : lastFaultTime tPickup σ.tStar t = segLeft tPickup σ.tStar m.succ := by
        have hRec := lastFaultTime_eq_on_segment σ tPickup (m := m.1 + 1) (by omega) (t := t)
          (fun h ↦ absurd h (Nat.succ_ne_zero m.1))
          (fun _ ↦ ⟨by simpa using hmLe, fun hm1 ↦ by
            have h1 := hLtRight hm1
            simp only [segRight, Fin.val_succ, hm1, ↓reduceDIte] at h1 ⊢
            exact h1⟩)
        refine hRec.trans ?_
        congr 1
      exact ⟨m.succ, hInIcc, hLtRight, hSurv, hLast⟩

end SegmentPartition

end Papers.arxiv_2605_05339
