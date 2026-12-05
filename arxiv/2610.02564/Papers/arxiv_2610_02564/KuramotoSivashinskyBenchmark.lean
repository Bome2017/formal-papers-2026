module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2610_02564.ClosureErrorTheory

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Kuramoto–Sivashinsky PDE Benchmark, Fourier Closure, and ETDRK4 Discretization

This module formalizes Section "Kuramoto--Sivashinsky benchmark: A PDE example" and Appendix
"Quantitative results for the Kuramoto-Sivashinsky example" of Evan Habbershaw, John Harlim, and
Senwei Liang, *Learning Closure of Dynamical Systems with Kernel Ridge Regression*
(`arXiv:2610.02564`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_02564.ksDomainLength`, `ksWaveNumber`, `ksLinearEigenval`,
  `ksConjExtend`, `ksConvNonlin`, `ksResolvedNonlin`, `ksUnresolvedClosure`,
  `ksComplexToRealEquiv`, `ksLinearMatrix`, `ksETDRK4Step`, `ksHyperparamGrid`:
  Kuramoto–Sivashinsky Fourier coordinates ($1 \le |k| \le 3$ unstable vs $|k| \ge 4$ dissipative at
  $L = 2\pi / \sqrt{0.085}$), conjugate-symmetric extension, exact resolved/closure decomposition,
  complex-to-real isometric equivalence, Cox–Matthews ETDRK4 discretization via
  `NumericalAnalysis.etdrk4Update`, and the $13 \times 13$ logarithmic hyperparameter grid.
* `Papers.arxiv_2610_02564.witness_ks_modes_and_closure`: concrete non-vacuity witness for
  Kuramoto–Sivashinsky unstable/dissipative modes and resolved dynamics.

## Source correspondence

* `02_sections.tex` (Section "Kuramoto--Sivashinsky benchmark:
  A PDE example", `eq:KSResolvedDynamics`, ETDRK4 discretization, real-imaginary vectorization,
  $13 \times 13$ logarithmic hyperparameter grid).
* `03_appendix.tex` (Appendix "Quantitative results for the
  Kuramoto-Sivashinsky example", resolved mode dimension $d_x = 6$, memory depth parameters
  $m \in \{0, 1\}$, and experimental rollout constants).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02564

open Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### Part 1: Kuramoto–Sivashinsky PDE, Fourier Closure, ETDRK4, and Hyperparameter Grid -/

section KuramotoSivashinsky

/-- Kuramoto–Sivashinsky periodic spatial domain length $L = 2\pi / \sqrt{0.085}$. -/
def ksDomainLength : ℝ := 2 * Real.pi / Real.sqrt 0.085

/-- Resolved Fourier mode dimension $d_x = 6$. -/
def ksResolvedDim : ℕ := 6

/-- Pseudospectral truncation cutoff $N_{\max} = 48$ ($1 \le |k| \le 48$). -/
def ksTruncationMode : ℕ := 48

/-- Fine ETDRK4 integration time step $\delta t = 0.005$. -/
def ksMicroDeltaT : ℝ := 0.005

/-- Coarse subsampled closure time step $\Delta t = 0.05$ (`10` ETDRK4 substeps). -/
def ksMacroDeltaT : ℝ := 0.05

/-- Leading Kuramoto–Sivashinsky Lyapunov exponent $\Lambda_1 = 0.04$. -/
def ksLyapunovExp : ℝ := 0.04

/-- Kuramoto–Sivashinsky Valid Prediction Time threshold $\gamma = 0.5$. -/
def ksVPTThreshold : ℝ := 0.5

/-- Positivity of `ksDomainLength`. -/
lemma ksDomainLength_pos : 0 < ksDomainLength := by
  unfold ksDomainLength
  exact div_pos (mul_pos zero_lt_two Real.pi_pos) (Real.sqrt_pos.2 (by norm_num))

/-- Fourier wave number $q_k = 2 \pi k / L$. -/
def ksWaveNumber (L : ℝ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / L

/-- Unfolding formula for `ksWaveNumber`. -/
theorem ksWaveNumber_def (L : ℝ) (k : ℤ) :
    ksWaveNumber L k = 2 * Real.pi * (k : ℝ) / L := by rfl

/-- Linear Kuramoto–Sivashinsky Fourier eigenvalue $q_k^2 - q_k^4$. -/
def ksLinearEigenval (L : ℝ) (k : ℤ) : ℝ := (ksWaveNumber L k) ^ 2 - (ksWaveNumber L k) ^ 4

/-- Unfolding formula for `ksLinearEigenval`. -/
theorem ksLinearEigenval_def (L : ℝ) (k : ℤ) :
    ksLinearEigenval L k = (ksWaveNumber L k) ^ 2 - (ksWaveNumber L k) ^ 4 := by rfl

/-- Zero-mode wave number vanishes. -/
@[simp]
theorem ksWaveNumber_zero (L : ℝ) : ksWaveNumber L 0 = 0 := by simp [ksWaveNumber]

/-- Odd symmetry `ksWaveNumber L (-k) = -ksWaveNumber L k`. -/
theorem ksWaveNumber_neg (L : ℝ) (k : ℤ) : ksWaveNumber L (-k) = -ksWaveNumber L k := by
  simp [ksWaveNumber]; ring

/-- Zero-mode linear eigenvalue vanishes. -/
@[simp]
theorem ksLinearEigenval_zero (L : ℝ) : ksLinearEigenval L 0 = 0 := by simp [ksLinearEigenval]

/-- Even symmetry `ksLinearEigenval L (-k) = ksLinearEigenval L k`. -/
theorem ksLinearEigenval_neg (L : ℝ) (k : ℤ) :
    ksLinearEigenval L (-k) = ksLinearEigenval L k := by
  rw [ksLinearEigenval, ksLinearEigenval, ksWaveNumber_neg]
  ring

/-- Linear KS instability characterization: `0 < ksLinearEigenval L k` iff `0 < |q_k| < 1`. -/
theorem ksLinearEigenval_pos_iff (L : ℝ) (k : ℤ) :
    0 < ksLinearEigenval L k ↔ 0 < |ksWaveNumber L k| ∧ |ksWaveNumber L k| < 1 := by
  rw [ksLinearEigenval, show ksWaveNumber L k ^ 4 = (ksWaveNumber L k ^ 2) ^ 2 by ring,
    ← sq_abs (ksWaveNumber L k)]
  set r : ℝ := |ksWaveNumber L k|
  have hr : 0 ≤ r := abs_nonneg _
  rw [show r ^ 2 - (r ^ 2) ^ 2 = r ^ 2 * (1 - r ^ 2) by ring]
  constructor
  · intro hpos
    have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    have h1 : 0 < 1 - r ^ 2 := pos_of_mul_pos_right hpos (sq_nonneg r)
    refine ⟨lt_of_le_of_ne hr hr0.symm, ?_⟩
    by_contra hle; push Not at hle; nlinarith
  · rintro ⟨hr_pos, hr_lt⟩
    exact mul_pos (sq_pos_of_pos hr_pos) (sub_pos.2 (by nlinarith))

/-- Linear KS dissipation characterization: `ksLinearEigenval L k < 0` iff `1 < |q_k|`. -/
theorem ksLinearEigenval_neg_iff (L : ℝ) (k : ℤ) :
    ksLinearEigenval L k < 0 ↔ 1 < |ksWaveNumber L k| := by
  rw [ksLinearEigenval, show ksWaveNumber L k ^ 4 = (ksWaveNumber L k ^ 2) ^ 2 by ring,
    ← sq_abs (ksWaveNumber L k)]
  set r : ℝ := |ksWaveNumber L k|
  have hr : 0 ≤ r := abs_nonneg _
  rw [show r ^ 2 - (r ^ 2) ^ 2 = r ^ 2 * (1 - r ^ 2) by ring]
  constructor
  · intro hneg; by_contra hle; push Not at hle
    have hnn : 0 ≤ r ^ 2 * (1 - r ^ 2) := mul_nonneg (sq_nonneg r) (by nlinarith)
    linarith
  · intro hgt
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith)) (by nlinarith)

/-- Exact squared wavenumber identity at $L = 2\pi / \sqrt{0.085}$: $q_k^2 = 0.085 k^2$. -/
theorem ksWaveNumber_ksDomainLength_sq (k : ℤ) :
    (ksWaveNumber ksDomainLength k) ^ 2 = (0.085 : ℝ) * (k : ℝ) ^ 2 := by
  have hsq : Real.sqrt 0.085 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [ksWaveNumber, ksDomainLength]
  have hq : 2 * Real.pi * (k : ℝ) / (2 * Real.pi / Real.sqrt 0.085) =
      (k : ℝ) * Real.sqrt 0.085 := by field_simp
  rw [hq, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Exact linear eigenvalue formula at $L = 2\pi / \sqrt{0.085}$. -/
theorem ksLinearEigenval_ksDomainLength_eq (k : ℤ) :
    ksLinearEigenval ksDomainLength k =
      (0.085 : ℝ) * (k : ℝ) ^ 2 * (1 - (0.085 : ℝ) * (k : ℝ) ^ 2) := by
  rw [ksLinearEigenval, show (ksWaveNumber ksDomainLength k) ^ 4 =
    ((ksWaveNumber ksDomainLength k) ^ 2) ^ 2 by ring, ksWaveNumber_ksDomainLength_sq]
  ring

/-- Modes $1 \le |k| \le 3$ are linearly unstable (`0 < ksLinearEigenval ksDomainLength k`). -/
theorem ksLinearEigenval_ksDomainLength_pos_of_abs_le_three {k : ℤ}
    (hk1 : 1 ≤ |k|) (hk3 : |k| ≤ 3) :
    0 < ksLinearEigenval ksDomainLength k := by
  rw [ksLinearEigenval_ksDomainLength_eq]
  have hk_real1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk1
  have hk_real3 : |(k : ℝ)| ≤ 3 := by exact_mod_cast hk3
  have hsq_pos : 0 < (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  have hsq_le : (k : ℝ) ^ 2 ≤ 9 := by nlinarith [sq_abs (k : ℝ)]
  nlinarith

/-- Modes $|k| \ge 4$ are linearly dissipative (`ksLinearEigenval ksDomainLength k < 0`). -/
theorem ksLinearEigenval_ksDomainLength_neg_of_four_le_abs {k : ℤ} (hk4 : 4 ≤ |k|) :
    ksLinearEigenval ksDomainLength k < 0 := by
  rw [ksLinearEigenval_ksDomainLength_eq]
  have hk_real4 : (4 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk4
  have hsq_ge : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  nlinarith

/-- Conjugate-symmetric extension of positive Fourier modes `v : Fin d → ℂ` to `ℤ`. -/
def ksConjExtend {d : ℕ} (v : Fin d → ℂ) (k : ℤ) : ℂ :=
  if hk_pos : 1 ≤ k ∧ k ≤ (d : ℤ) then v ⟨(k - 1).toNat, by omega⟩
  else if hk_neg : -(d : ℤ) ≤ k ∧ k ≤ -1 then star (v ⟨(-k - 1).toNat, by omega⟩)
  else 0

/-- Unfolding formula for `ksConjExtend`. -/
theorem ksConjExtend_def {d : ℕ} (v : Fin d → ℂ) (k : ℤ) :
    ksConjExtend v k =
      if hk_pos : 1 ≤ k ∧ k ≤ (d : ℤ) then v ⟨(k - 1).toNat, by omega⟩
      else if hk_neg : -(d : ℤ) ≤ k ∧ k ≤ -1 then star (v ⟨(-k - 1).toNat, by omega⟩)
      else 0 := by rfl

/-- Zero mode `ksConjExtend v 0 = 0`. -/
@[simp]
theorem ksConjExtend_zero {d : ℕ} (v : Fin d → ℂ) : ksConjExtend v 0 = 0 := by
  simp [ksConjExtend]

/-- Positive-mode evaluation `ksConjExtend v (j + 1) = v j`. -/
@[simp]
theorem ksConjExtend_pos {d : ℕ} (v : Fin d → ℂ) (j : Fin d) :
    ksConjExtend v ((j.1 : ℤ) + 1) = v j := by
  have hj := j.2
  unfold ksConjExtend
  split_ifs with h1 h2
  · exact congrArg v (Fin.ext (by dsimp; omega))
  · exfalso; omega
  · exfalso; exact h1 ⟨by omega, by omega⟩

/-- Negative-mode evaluation `ksConjExtend v (-(j + 1)) = star (v j)`. -/
theorem ksConjExtend_neg_idx {d : ℕ} (v : Fin d → ℂ) (j : Fin d) :
    ksConjExtend v (-((j.1 : ℤ) + 1)) = star (v j) := by
  have hj := j.2
  unfold ksConjExtend
  split_ifs with h1 h2
  · exfalso; omega
  · exact congrArg star (congrArg v (Fin.ext (by dsimp; omega)))
  · exfalso; exact h2 ⟨by omega, by omega⟩

/-- Conjugate symmetry `ksConjExtend v (-k) = star (ksConjExtend v k)` for all `k : ℤ`. -/
theorem ksConjExtend_neg {d : ℕ} (v : Fin d → ℂ) (k : ℤ) :
    ksConjExtend v (-k) = star (ksConjExtend v k) := by
  by_cases hpos : 1 ≤ k ∧ k ≤ (d : ℤ)
  · rw [ksConjExtend, dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩),
      ksConjExtend, dite_eq_left_of_eq_true (eq_true hpos)]
    exact congrArg star (congrArg v (Fin.ext (by dsimp; omega)))
  · by_cases hneg : -(d : ℤ) ≤ k ∧ k ≤ -1
    · rw [ksConjExtend, dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩),
        ksConjExtend, dite_eq_right_of_eq_false (eq_false hpos),
        dite_eq_left_of_eq_true (eq_true hneg), star_star]
    · rw [ksConjExtend, dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)),
        ksConjExtend, dite_eq_right_of_eq_false (eq_false hpos),
        dite_eq_right_of_eq_false (eq_false hneg), star_zero]

/-- Vanishing of `ksConjExtend` above the cutoff `|k| > d`. -/
theorem ksConjExtend_eq_zero_of_gt {d : ℕ} (v : Fin d → ℂ) {k : ℤ} (hk : (d : ℤ) < |k|) :
    ksConjExtend v k = 0 := by
  unfold ksConjExtend
  split_ifs with h1 h2
  · exfalso; rcases le_or_gt 0 k with hk0 | hk0 <;>
      [rw [abs_of_nonneg hk0] at hk; rw [abs_of_neg hk0] at hk] <;> omega
  · exfalso; rcases le_or_gt 0 k with hk0 | hk0 <;>
      [rw [abs_of_nonneg hk0] at hk; rw [abs_of_neg hk0] at hk] <;> omega
  · rfl

/-- Truncated Kuramoto–Sivashinsky quadratic convolution nonlinearity at mode `k`:
$-(i q_k / 2) \sum_{\ell = -M}^{M} v_\ell v_{k - \ell}$. -/
def ksConvNonlin (L : ℝ) (M : ℕ) (v : ℤ → ℂ) (k : ℤ) : ℂ :=
  -(Complex.I * (ksWaveNumber L k : ℂ) / 2) *
    ∑ l ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), v l * v (k - l)

/-- Unfolding formula for `ksConvNonlin`. -/
theorem ksConvNonlin_def (L : ℝ) (M : ℕ) (v : ℤ → ℂ) (k : ℤ) :
    ksConvNonlin L M v k =
      -(Complex.I * (ksWaveNumber L k : ℂ) / 2) *
        ∑ l ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), v l * v (k - l) := by rfl

/-- Resolved quadratic interaction $B_k(\mathbf{x})$ restricted to $1 \le |\ell| \le d_x$ and
$1 \le |k - \ell| \le d_x$. -/
def ksResolvedNonlin (L : ℝ) (d_x : ℕ) (x : Fin d_x → ℂ) (k : ℤ) : ℂ := by
  classical
  exact -(Complex.I * (ksWaveNumber L k : ℂ) / 2) *
    ∑ l ∈ (Finset.Icc (-(d_x : ℤ)) (d_x : ℤ)).filter
        (fun l ↦ 1 ≤ |l| ∧ 1 ≤ |k - l| ∧ |k - l| ≤ (d_x : ℤ)),
      ksConjExtend x l * ksConjExtend x (k - l)

/-- Unfolding formula for `ksResolvedNonlin`. -/
theorem ksResolvedNonlin_def (L : ℝ) (d_x : ℕ) (x : Fin d_x → ℂ) (k : ℤ) :
    let _ := Classical.propDecidable
    ksResolvedNonlin L d_x x k =
      -(Complex.I * (ksWaveNumber L k : ℂ) / 2) *
        ∑ l ∈ (Finset.Icc (-(d_x : ℤ)) (d_x : ℤ)).filter
            (fun l ↦ 1 ≤ |l| ∧ 1 ≤ |k - l| ∧ |k - l| ≤ (d_x : ℤ)),
          ksConjExtend x l * ksConjExtend x (k - l) := by
  classical
  rw [ksResolvedNonlin]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l; simp

/-- Unresolved Kuramoto–Sivashinsky closure term $\theta_k$ capturing all nonlinear mode
interactions outside the resolved range $1 \le |\cdot| \le d_x$. -/
def ksUnresolvedClosure (L : ℝ) (d_x N_max : ℕ) (v : ℤ → ℂ) (k : ℤ) : ℂ :=
  ksConvNonlin L N_max v k - ksResolvedNonlin L d_x (fun j : Fin d_x ↦ v ((j.1 : ℤ) + 1)) k

/-- Unfolding formula for `ksUnresolvedClosure`. -/
theorem ksUnresolvedClosure_def (L : ℝ) (d_x N_max : ℕ) (v : ℤ → ℂ) (k : ℤ) :
    ksUnresolvedClosure L d_x N_max v k =
      ksConvNonlin L N_max v k -
        ksResolvedNonlin L d_x (fun j : Fin d_x ↦ v ((j.1 : ℤ) + 1)) k := by rfl

/-- Conjugate symmetry of `ksConvNonlin` for any conjugate-symmetric mode sequence `v`. -/
theorem ksConvNonlin_conj_symm (L : ℝ) (M : ℕ) {v : ℤ → ℂ} (hv : ∀ m : ℤ, v (-m) = star (v m))
    (k : ℤ) : ksConvNonlin L M v (-k) = star (ksConvNonlin L M v k) := by
  rw [ksConvNonlin, ksConvNonlin, star_mul, mul_comm (star _), star_neg, star_div₀, star_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat, ksWaveNumber_neg]
  congr 1
  · push_cast; ring
  · rw [map_sum]
    refine (Finset.sum_bij' (fun l _ ↦ -l) (fun l _ ↦ -l)
      (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
      (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _)
      (fun l _ ↦ by
        rw [← Complex.star_def, star_mul, ← hv l, ← hv (k - l), mul_comm]
        congr 1; congr 1; ring)).symm

/-- `ksResolvedNonlin` equals `ksConvNonlin` evaluated on `ksConjExtend x`. -/
theorem ksResolvedNonlin_eq_ksConvNonlin (L : ℝ) (d_x : ℕ) (x : Fin d_x → ℂ) (k : ℤ) :
    ksResolvedNonlin L d_x x k = ksConvNonlin L d_x (ksConjExtend x) k := by
  classical
  rw [ksResolvedNonlin, ksConvNonlin]; congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
  rw [Finset.mem_filter] at hnot; push Not at hnot
  by_cases hl0 : l = 0
  · subst hl0; simp
  · rcases lt_or_ge |k - l| 1 with hkl0 | hkl1
    · have hkle : k - l = 0 := by have := abs_lt.1 hkl0; omega
      rw [hkle, ksConjExtend_zero, mul_zero]
    · rw [ksConjExtend_eq_zero_of_gt x (hnot hl (Int.one_le_abs hl0) hkl1), mul_zero]

/-- Exact `(eq:KSResolvedDynamics)` decomposition for resolved modes $k = 1, \ldots, d_x$. -/
theorem ksResolvedDynamics_decomp (L : ℝ) (d_x N_max : ℕ) (vFull : ℤ → ℂ) (j : Fin d_x) :
    let k : ℤ := (j.1 : ℤ) + 1
    let vRes : Fin d_x → ℂ := fun i ↦ vFull ((i.1 : ℤ) + 1)
    ksLinearEigenval L k * vFull k + ksConvNonlin L N_max vFull k =
      ksLinearEigenval L k * vRes j + ksResolvedNonlin L d_x vRes k +
        ksUnresolvedClosure L d_x N_max vFull k := by
  dsimp only [ksUnresolvedClosure]; ring

private lemma int_abs_le_iff (a b : ℤ) : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le

/-- Filtered-interaction characterization of `ksUnresolvedClosure` showing it equals the sum over
all interactions where at least one participating mode lies outside `1 ≤ |·| ≤ d_x`. -/
theorem ksUnresolvedClosure_eq_filtered_sum (L : ℝ) {d_x N_max : ℕ} (hdN : d_x ≤ N_max)
    {v : ℤ → ℂ} (hv0 : v 0 = 0) (hvsym : ∀ m : ℤ, v (-m) = star (v m)) (k : ℤ) :
    let _ : DecidablePred
        (fun l : ℤ ↦ ¬ (1 ≤ |l| ∧ |l| ≤ (d_x : ℤ) ∧ 1 ≤ |k - l| ∧ |k - l| ≤ (d_x : ℤ))) :=
      Classical.decPred _
    ksUnresolvedClosure L d_x N_max v k =
      -(Complex.I * (ksWaveNumber L k : ℂ) / 2) *
        ∑ l ∈ (Finset.Icc (-(N_max : ℤ)) (N_max : ℤ)).filter
            (fun l ↦ ¬ (1 ≤ |l| ∧ |l| ≤ (d_x : ℤ) ∧ 1 ≤ |k - l| ∧ |k - l| ≤ (d_x : ℤ))),
          v l * v (k - l) := by
  classical
  let P : ℤ → Prop := fun l ↦ 1 ≤ |l| ∧ |l| ≤ (d_x : ℤ) ∧ 1 ≤ |k - l| ∧ |k - l| ≤ (d_x : ℤ)
  have hres_eq : ksResolvedNonlin L d_x (fun j : Fin d_x ↦ v ((j.1 : ℤ) + 1)) k =
      -(Complex.I * (ksWaveNumber L k : ℂ) / 2) *
        ∑ l ∈ (Finset.Icc (-(N_max : ℤ)) (N_max : ℤ)).filter P, v l * v (k - l) := by
    rw [ksResolvedNonlin]; congr 1
    refine Finset.sum_bij' (fun l _ ↦ l) (fun l _ ↦ l) (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun l hl ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
      refine ⟨⟨by omega, by omega⟩, hl.2.1, (int_abs_le_iff _ _).2 ⟨by omega, by omega⟩,
        hl.2.2.1, hl.2.2.2⟩
    · dsimp only [P] at hl
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
      have hle := (int_abs_le_iff _ _).1 hl.2.2.1
      exact ⟨⟨by omega, by omega⟩, hl.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, int_abs_le_iff] at hl
      have hconj : ∀ m : ℤ, -(d_x : ℤ) ≤ m ∧ m ≤ (d_x : ℤ) →
          ksConjExtend (fun j : Fin d_x ↦ v ((j.1 : ℤ) + 1)) m = v m := fun m hm ↦ by
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have heq : m = -(((⟨(-m - 1).toNat, by omega⟩ : Fin d_x).1 : ℤ) + 1) := by
            dsimp only; omega
          conv_lhs => rw [heq]
          rw [ksConjExtend_neg_idx]; dsimp only; rw [← hvsym]
          exact congrArg v (by omega)
        · simp [hv0]
        · have heq : m = ((⟨(m - 1).toNat, by omega⟩ : Fin d_x).1 : ℤ) + 1 := by
            dsimp only; omega
          conv_lhs => rw [heq]
          rw [ksConjExtend_pos]; dsimp only
          exact congrArg v (by omega)
      exact congrArg₂ (· * ·) (hconj l hl.1) (hconj (k - l) hl.2.2.2)
  rw [ksUnresolvedClosure, ksConvNonlin, hres_eq, ← mul_sub]
  congr 1
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(N_max : ℤ)) (N_max : ℤ)) P
    (fun l ↦ v l * v (k - l))
  have hsub :
      (∑ l ∈ Finset.Icc (-(N_max : ℤ)) (N_max : ℤ), v l * v (k - l)) -
        ∑ l ∈ (Finset.Icc (-(N_max : ℤ)) (N_max : ℤ)).filter P, v l * v (k - l) =
      ∑ l ∈ (Finset.Icc (-(N_max : ℤ)) (N_max : ℤ)).filter (fun l ↦ ¬ P l),
        v l * v (k - l) := by
    rw [← hpart]; ring
  rw [hsub]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp [P]

/-- Real-imaginary isometric linear equivalence
`EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d))`. -/
def ksComplexToRealEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) where
  toFun x := WithLp.toLp 2 fun i : Fin (2 * d) ↦
    if h : i.1 < d then (x ⟨i.1, h⟩).re else (x ⟨i.1 - d, by omega⟩).im
  invFun u := WithLp.toLp 2 fun j : Fin d ↦ ⟨u ⟨j.1, by omega⟩, u ⟨d + j.1, by omega⟩⟩
  left_inv x := by
    ext j
    have hnot : ¬ d + j.1 < d := by omega
    apply Complex.ext <;> simp [j.2, hnot]
  right_inv u := by
    ext i
    have hi2 := i.2
    dsimp only
    by_cases hi : i.1 < d
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      exact congrArg u (Fin.ext (by dsimp; omega))
  map_add' x y := by ext i; dsimp only; by_cases hi : i.1 < d <;> simp [hi]
  map_smul' c x := by ext i; dsimp only; by_cases hi : i.1 < d <;> simp [hi]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin (2 * d) ↦
        if h : i.1 < d then (x ⟨i.1, h⟩).re else (x ⟨i.1 - d, by omega⟩).im)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      let f1 : Fin (d + d) → ℝ := fun i ↦
        (if h : i.1 < d then (x ⟨i.1, h⟩).re else (x ⟨i.1 - d, by omega⟩).im) ^ 2
      let f2 : Fin (2 * d) → ℝ := fun i ↦
        (if h : i.1 < d then (x ⟨i.1, h⟩).re else (x ⟨i.1 - d, by omega⟩).im) ^ 2
      have heq : ∑ i : Fin (d + d), f1 i = ∑ i : Fin (2 * d), f2 i :=
        Fintype.sum_equiv (finCongr (two_mul d).symm) f1 f2 fun i ↦ by
          dsimp [f1, f2, finCongr]
      rw [← heq, Fin.sum_univ_add]
      have hre : (∑ j : Fin d, f1 (Fin.castAdd d j)) = ∑ j : Fin d, (x j).re ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [f1, Fin.castAdd]
      have him : (∑ j : Fin d, f1 (Fin.natAdd d j)) = ∑ j : Fin d, (x j).im ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hnot : ¬ d + j.1 < d := by omega
          simp [f1, Fin.natAdd, hnot]
      rw [hre, him, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Coordinatewise evaluation of `ksComplexToRealEquiv`. -/
theorem ksComplexToRealEquiv_apply (d : ℕ) (x : EuclideanSpace ℂ (Fin d)) (i : Fin (2 * d)) :
    ksComplexToRealEquiv d x i =
      if h : i.1 < d then (x ⟨i.1, h⟩).re else (x ⟨i.1 - d, by omega⟩).im := by rfl

/-- Coordinatewise evaluation of `(ksComplexToRealEquiv d).symm`. -/
theorem ksComplexToRealEquiv_symm_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin (2 * d)))
    (j : Fin d) :
    (ksComplexToRealEquiv d).symm u j = ⟨u ⟨j.1, by omega⟩, u ⟨d + j.1, by omega⟩⟩ := by rfl

/-- Real `2 d_x × 2 d_x` diagonal linear operator matrix for the Kuramoto–Sivashinsky linear
modes on concatenated `(Re x, Im x)` coordinates. -/
def ksLinearMatrix (L : ℝ) (d_x : ℕ) : Matrix (Fin (2 * d_x)) (Fin (2 * d_x)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * d_x) ↦
    if i.1 < d_x then ksLinearEigenval L ((i.1 : ℤ) + 1)
    else ksLinearEigenval L (((i.1 - d_x : ℕ) : ℤ) + 1)

/-- Unfolding formula for `ksLinearMatrix`. -/
theorem ksLinearMatrix_def (L : ℝ) (d_x : ℕ) :
    ksLinearMatrix L d_x = Matrix.diagonal fun i : Fin (2 * d_x) ↦
      if i.1 < d_x then ksLinearEigenval L ((i.1 : ℤ) + 1)
      else ksLinearEigenval L (((i.1 - d_x : ℕ) : ℤ) + 1) := by rfl

/-- Zero-domain-length vanishing `ksLinearMatrix 0 d_x = 0`. -/
@[simp]
theorem ksLinearMatrix_zero (d_x : ℕ) : ksLinearMatrix 0 d_x = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [ksLinearMatrix, hij, ksLinearEigenval, ksWaveNumber]

/-- Multiplication by `ksLinearMatrix L d_x` matches complex modal multiplication by
`ksLinearEigenval L (j + 1)` via `ksComplexToRealEquiv d_x`. -/
theorem ksLinearMatrix_mulVec_complexToReal (L : ℝ) (d_x : ℕ) (x : EuclideanSpace ℂ (Fin d_x)) :
    ksLinearMatrix L d_x *ᵥ (ksComplexToRealEquiv d_x x).ofLp =
      (ksComplexToRealEquiv d_x
        (WithLp.toLp 2 fun j : Fin d_x ↦ (ksLinearEigenval L ((j.1 : ℤ) + 1) : ℂ) * x j)).ofLp := by
  ext i
  rw [ksLinearMatrix, Matrix.mulVec_diagonal]
  by_cases hi : i.1 < d_x <;> simp [ksComplexToRealEquiv, hi]

/-- Nonlinear forcing `B(x) + θ(t)` transferred to real `Fin (2 * d_x) → ℝ` coordinates. -/
def ksResolvedForcingReal (L : ℝ) (d_x : ℕ)
    (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x)) (t : ℝ) (u : Fin (2 * d_x) → ℝ) :
    Fin (2 * d_x) → ℝ :=
  (ksComplexToRealEquiv d_x
    (WithLp.toLp 2 fun j : Fin d_x ↦
      ksResolvedNonlin L d_x ((ksComplexToRealEquiv d_x).symm (WithLp.toLp 2 u)) ((j.1 : ℤ) + 1) +
        y_curve t j)).ofLp

/-- Unfolding formula for `ksResolvedForcingReal`. -/
theorem ksResolvedForcingReal_def (L : ℝ) (d_x : ℕ)
    (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x)) (t : ℝ) (u : Fin (2 * d_x) → ℝ) :
    ksResolvedForcingReal L d_x y_curve t u =
      (ksComplexToRealEquiv d_x
        (WithLp.toLp 2 fun j : Fin d_x ↦
          ksResolvedNonlin L d_x ((ksComplexToRealEquiv d_x).symm (WithLp.toLp 2 u))
            ((j.1 : ℤ) + 1) + y_curve t j)).ofLp := by rfl

/-- Cox–Matthews ETDRK4 step of size `δt` for the resolved Kuramoto–Sivashinsky dynamics via
`NumericalAnalysis.etdrk4Update`. -/
def ksETDRK4Step (L : ℝ) (d_x : ℕ) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (t δt : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) : EuclideanSpace ℂ (Fin d_x) :=
  (ksComplexToRealEquiv d_x).symm (WithLp.toLp 2
    (NumericalAnalysis.etdrk4Update (ksLinearMatrix L d_x) (ksResolvedForcingReal L d_x y_curve)
      t δt (ksComplexToRealEquiv d_x x).ofLp))

/-- Unfolding formula for `ksETDRK4Step`. -/
theorem ksETDRK4Step_def (L : ℝ) (d_x : ℕ) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (t δt : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) :
    ksETDRK4Step L d_x y_curve t δt x =
      (ksComplexToRealEquiv d_x).symm (WithLp.toLp 2
        (NumericalAnalysis.etdrk4Update (ksLinearMatrix L d_x) (ksResolvedForcingReal L d_x y_curve)
          t δt (ksComplexToRealEquiv d_x x).ofLp)) := by rfl

/-- Zero-step identity `ksETDRK4Step L d_x y_curve t 0 x = x`. -/
@[simp]
theorem ksETDRK4Step_zero_step (L : ℝ) (d_x : ℕ) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (t : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) :
    ksETDRK4Step L d_x y_curve t 0 x = x := by
  rw [ksETDRK4Step, NumericalAnalysis.etdrk4Update_zero_step]
  exact (ksComplexToRealEquiv d_x).symm_apply_apply x

/-- When `ksLinearMatrix L d_x = 0`, `ksETDRK4Step` reduces to `rk4Step` in real coordinates. -/
theorem ksETDRK4Step_eq_rk4Step_of_linear_zero {L : ℝ} {d_x : ℕ}
    (hL : ksLinearMatrix L d_x = 0) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (t δt : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) :
    (ksComplexToRealEquiv d_x (ksETDRK4Step L d_x y_curve t δt x)).ofLp =
      rk4Step (ksResolvedForcingReal L d_x y_curve) δt t (ksComplexToRealEquiv d_x x).ofLp := by
  rw [ksETDRK4Step, hL, NumericalAnalysis.etdrk4Update_zero_linear]
  exact congrArg WithLp.ofLp ((ksComplexToRealEquiv d_x).apply_symm_apply (WithLp.toLp 2
    (rk4Step (ksResolvedForcingReal L d_x y_curve) δt t (ksComplexToRealEquiv d_x x).ofLp)))

/-- Multi-substep Kuramoto–Sivashinsky ETDRK4 map advancing `n_sub` steps of size `δt`. -/
def ksSubstepETDRK4 (L : ℝ) (d_x : ℕ) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (δt : ℝ) (n_sub : ℕ) (t₀ : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) : EuclideanSpace ℂ (Fin d_x) :=
  match n_sub with
  | 0 => x
  | k + 1 => ksETDRK4Step L d_x y_curve (t₀ + (k : ℝ) * δt) δt
      (ksSubstepETDRK4 L d_x y_curve δt k t₀ x)

/-- Zero-substep identity for `ksSubstepETDRK4`. -/
@[simp]
theorem ksSubstepETDRK4_zero (L : ℝ) (d_x : ℕ) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (δt t₀ : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) :
    ksSubstepETDRK4 L d_x y_curve δt 0 t₀ x = x := by rfl

/-- Recursive step identity for `ksSubstepETDRK4`. -/
@[simp]
theorem ksSubstepETDRK4_succ (L : ℝ) (d_x : ℕ) (y_curve : ℝ → EuclideanSpace ℂ (Fin d_x))
    (δt : ℝ) (k : ℕ) (t₀ : ℝ) (x : EuclideanSpace ℂ (Fin d_x)) :
    ksSubstepETDRK4 L d_x y_curve δt (k + 1) t₀ x =
      ksETDRK4Step L d_x y_curve (t₀ + (k : ℝ) * δt) δt
        (ksSubstepETDRK4 L d_x y_curve δt k t₀ x) := by rfl

/-- Log-bandwidth grid coordinates `log₁₀ ε ∈ [-3, 3]` with `13` equally spaced points. -/
def ksLogEpsGrid (i : Fin 13) : ℝ := -3 + (i.1 : ℝ) * (1 / 2)

/-- Unfolding formula for `ksLogEpsGrid`. -/
theorem ksLogEpsGrid_def (i : Fin 13) : ksLogEpsGrid i = -3 + (i.1 : ℝ) * (1 / 2) := by rfl

/-- Log-ridge grid coordinates `log₁₀ λ_reg ∈ [-16, 0]` with `13` equally spaced points. -/
def ksLogLamGrid (j : Fin 13) : ℝ := -16 + (j.1 : ℝ) * (4 / 3)

/-- Unfolding formula for `ksLogLamGrid`. -/
theorem ksLogLamGrid_def (j : Fin 13) : ksLogLamGrid j = -16 + (j.1 : ℝ) * (4 / 3) := by rfl

/-- Deterministic $13 \times 13$ logarithmic hyperparameter grid `(ε, λ_reg)` for KS KRR. -/
def ksHyperparamGrid (p : Fin 13 × Fin 13) : ℝ × ℝ :=
  ((10 : ℝ) ^ (ksLogEpsGrid p.1), (10 : ℝ) ^ (ksLogLamGrid p.2))

/-- Unfolding formula for `ksHyperparamGrid`. -/
theorem ksHyperparamGrid_def (p : Fin 13 × Fin 13) :
    ksHyperparamGrid p = ((10 : ℝ) ^ (ksLogEpsGrid p.1), (10 : ℝ) ^ (ksLogLamGrid p.2)) := by rfl

/-- Strict monotonicity of the log-bandwidth grid `ksLogEpsGrid`. -/
theorem strictMono_ksLogEpsGrid : StrictMono ksLogEpsGrid := fun _ _ hij ↦ by
  rw [ksLogEpsGrid, ksLogEpsGrid]; have : (_ : ℝ) < _ := Nat.cast_lt.2 hij; linarith

/-- Strict monotonicity of the log-ridge grid `ksLogLamGrid`. -/
theorem strictMono_ksLogLamGrid : StrictMono ksLogLamGrid := fun _ _ hij ↦ by
  rw [ksLogLamGrid, ksLogLamGrid]; have : (_ : ℝ) < _ := Nat.cast_lt.2 hij; linarith

/-- Left endpoint `ksLogEpsGrid 0 = -3`. -/
@[simp] theorem ksLogEpsGrid_zero : ksLogEpsGrid 0 = -3 := by simp [ksLogEpsGrid]
/-- Right endpoint `ksLogEpsGrid 12 = 3`. -/
@[simp] theorem ksLogEpsGrid_last : ksLogEpsGrid 12 = 3 := by simp [ksLogEpsGrid]; norm_num
/-- Left endpoint `ksLogLamGrid 0 = -16`. -/
@[simp] theorem ksLogLamGrid_zero : ksLogLamGrid 0 = -16 := by simp [ksLogLamGrid]
/-- Right endpoint `ksLogLamGrid 12 = 0`. -/
@[simp] theorem ksLogLamGrid_last : ksLogLamGrid 12 = 0 := by simp [ksLogLamGrid]; norm_num

/-- Range inclusion `ksLogEpsGrid i ∈ [-3, 3]`. -/
theorem ksLogEpsGrid_mem_Icc (i : Fin 13) : ksLogEpsGrid i ∈ Set.Icc (-3 : ℝ) 3 := by
  rw [← ksLogEpsGrid_zero, ← ksLogEpsGrid_last]
  exact ⟨strictMono_ksLogEpsGrid.monotone (Fin.zero_le i),
    strictMono_ksLogEpsGrid.monotone (Fin.le_last i)⟩

/-- Range inclusion `ksLogLamGrid j ∈ [-16, 0]`. -/
theorem ksLogLamGrid_mem_Icc (j : Fin 13) : ksLogLamGrid j ∈ Set.Icc (-16 : ℝ) 0 := by
  rw [← ksLogLamGrid_zero, ← ksLogLamGrid_last]
  exact ⟨strictMono_ksLogLamGrid.monotone (Fin.zero_le j),
    strictMono_ksLogLamGrid.monotone (Fin.le_last j)⟩

/-- Injectivity of the $13 \times 13$ hyperparameter grid `ksHyperparamGrid`. -/
theorem injective_ksHyperparamGrid : Function.Injective ksHyperparamGrid := by
  intro p₁ p₂ heq
  rw [ksHyperparamGrid, ksHyperparamGrid, Prod.mk.injEq] at heq
  have h10 : (1 : ℝ) < 10 := by norm_num
  exact Prod.ext
    (strictMono_ksLogEpsGrid.injective
      ((Real.strictMono_rpow_of_base_gt_one h10).injective heq.1))
    (strictMono_ksLogLamGrid.injective
      ((Real.strictMono_rpow_of_base_gt_one h10).injective heq.2))

/-- Exact cardinality `169` of the image of `ksHyperparamGrid`. -/
theorem card_image_ksHyperparamGrid_eq_169 :
    (Finset.univ.image ksHyperparamGrid).card = 169 := by
  rw [Finset.card_image_of_injective Finset.univ injective_ksHyperparamGrid, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

/-- Box inclusion `(ε, λ_reg) ∈ [10⁻³, 10³] × [10⁻¹⁶, 1]` for every `ksHyperparamGrid` point. -/
theorem ksHyperparamGrid_mem_box (p : Fin 13 × Fin 13) :
    (ksHyperparamGrid p).1 ∈ Set.Icc ((10 : ℝ) ^ (-3 : ℝ)) ((10 : ℝ) ^ (3 : ℝ)) ∧
      (ksHyperparamGrid p).2 ∈ Set.Icc ((10 : ℝ) ^ (-16 : ℝ)) 1 := by
  have h10 : (1 : ℝ) ≤ 10 := by norm_num
  have he := ksLogEpsGrid_mem_Icc p.1; have hl := ksLogLamGrid_mem_Icc p.2
  refine ⟨⟨Real.rpow_le_rpow_of_exponent_le h10 he.1, Real.rpow_le_rpow_of_exponent_le h10 he.2⟩,
    ⟨Real.rpow_le_rpow_of_exponent_le h10 hl.1, ?_⟩⟩
  rw [ksHyperparamGrid]
  exact (Real.rpow_le_rpow_of_exponent_le h10 hl.2).trans_eq (by norm_num)

/-- Kuramoto–Sivashinsky `n_sub`-substep ETDRK4 propagator compatible with `hybridX` /
`hybridRollout` (`n_sub = 10` for `Δt = 0.05`, `δt = 0.005`). -/
def ksETDRK4Propagator (L : ℝ) (d_x n_sub : ℕ) (Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin d_x))
    (y_curve : C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      EuclideanSpace ℂ (Fin d_x))) : EuclideanSpace ℂ (Fin d_x) :=
  ksSubstepETDRK4 L d_x
    (Set.IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt) y_curve)
    (Δt / (n_sub : ℝ)) n_sub ((n : ℝ) * Δt) x

/-- Unfolding formula for `ksETDRK4Propagator`. -/
theorem ksETDRK4Propagator_def (L : ℝ) (d_x n_sub : ℕ) (Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin d_x))
    (y_curve : C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      EuclideanSpace ℂ (Fin d_x))) :
    ksETDRK4Propagator L d_x n_sub Δt hΔt n x y_curve =
      ksSubstepETDRK4 L d_x
        (Set.IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt) y_curve)
        (Δt / (n_sub : ℝ)) n_sub ((n : ℝ) * Δt) x := by rfl

/-- One macro step of `hybridX` with `ksETDRK4Propagator` advances via `n_sub` substeps of
`ksETDRK4Step` of size `Δt / n_sub`. -/
theorem ksETDRK4_hybridX_succ (L : ℝ) (d_x n_sub p : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (I : ∀ n : ℕ, (Fin (p + 1) → EuclideanSpace ℂ (Fin d_x)) →
      C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), EuclideanSpace ℂ (Fin d_x)))
    (phiTildeY : EuclideanSpace ℂ (Fin d_x) → EuclideanSpace ℂ (Fin d_x) →
      EuclideanSpace ℂ (Fin d_x))
    (x₀ : EuclideanSpace ℂ (Fin d_x)) (y₀_hist : ℤ → EuclideanSpace ℂ (Fin d_x)) (n : ℕ) :
    hybridX p Δt I (ksETDRK4Propagator L d_x n_sub Δt hΔt) phiTildeY x₀ y₀_hist (n + 1) =
      ksSubstepETDRK4 L d_x
        (Set.IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt)
          (I n fun j ↦ hybridYExt p Δt I (ksETDRK4Propagator L d_x n_sub Δt hΔt)
            phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)))
        (Δt / (n_sub : ℝ)) n_sub ((n : ℝ) * Δt)
        (hybridX p Δt I (ksETDRK4Propagator L d_x n_sub Δt hΔt) phiTildeY x₀ y₀_hist n) := by
  rw [hybridX_succ]; rfl

end KuramotoSivashinsky

/-! ### Part 2: Concrete Non-Vacuity Witness -/

section KSConcreteWitnesses

/-- Non-vacuity witness for KS at `L = 2π / √0.085`: unstable mode `3`, dissipative mode `4`, and
resolved/closure decomposition for `d_x = 6, N_max = 48`. -/
theorem witness_ks_modes_and_closure :
    0 < ksLinearEigenval ksDomainLength 3 ∧
      ksLinearEigenval ksDomainLength 4 < 0 ∧
      (let vFull : ℤ → ℂ := fun m ↦ if 1 ≤ |m| ∧ |m| ≤ 48 then (m : ℂ) else 0
       ksLinearEigenval ksDomainLength 1 * vFull 1 +
          ksConvNonlin ksDomainLength ksTruncationMode vFull 1 =
        ksLinearEigenval ksDomainLength 1 * vFull 1 +
          ksResolvedNonlin ksDomainLength ksResolvedDim
            (fun i : Fin ksResolvedDim ↦ vFull ((i.1 : ℤ) + 1)) 1 +
          ksUnresolvedClosure ksDomainLength ksResolvedDim ksTruncationMode vFull 1) := by
  refine ⟨ksLinearEigenval_ksDomainLength_pos_of_abs_le_three (by decide) (by decide),
    ksLinearEigenval_ksDomainLength_neg_of_four_le_abs (by decide), ?_⟩
  dsimp only
  exact ksResolvedDynamics_decomp ksDomainLength ksResolvedDim ksTruncationMode
    (fun m ↦ if 1 ≤ |m| ∧ |m| ≤ 48 then (m : ℂ) else 0) ⟨0, by decide⟩

end KSConcreteWitnesses

end Papers.arxiv_2610_02564

end
