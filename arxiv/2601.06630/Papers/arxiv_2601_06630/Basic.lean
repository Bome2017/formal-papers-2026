module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, "Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in
   C^n", arXiv:2601.06630v1, https://arxiv.org/abs/2601.06630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscSchwarz
public import PaperLib.Analysis.Complex.BohrInequality.Basic

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Polydisc Schwarz Functions, Bohr-Type Functionals, and Slice Bounds

Shared definitions and foundational estimates for the formalization of
M. B. Ahamed, S. Majumder, and N. Sarkar, *"Sharp Bohr-Rogosinski radii for Schwarz functions
and Euler operators in $\mathbb{C}^n$"* (`arXiv:2601.06630v1`).

## Main declarations

* `Papers.arxiv_2601_06630.IsPolydiscSchwarzClass`: the multidimensional Schwarz map class
  $\mathcal{B}_{n,m}$ on `Metric.ball (0 : Fin n → ℂ) 1`.
* `Papers.arxiv_2601_06630.bohrSum`, `bohrRogosinskiSum`, `convexBohrRogosinskiSum`,
  `eulerBohrSum`, `areaBohrSum`: the five Bohr-type functionals $\mathcal{A}, \mathcal{B},
  \mathcal{C}, \mathcal{D}, \mathcal{E}$.
* `Papers.arxiv_2601_06630.bohrTail_le`, `bohrSum_le_add_mul`: degree-slice Wiener majorant
  bounds up to `n * ‖z‖ < 1`.
* `Papers.arxiv_2601_06630.sum_sq_holomorphicTaylorCoeff_degreeEq_le`,
  `Papers.arxiv_2601_06630.bohrTail_le_sqrt`,
  `Papers.arxiv_2601_06630.norm_eulerDeriv_le_norm`: Boas--Khavinson $L^2$ Parseval coefficient
  bound, $\sqrt{n}$-scaled Bohr tail bound, and slice Euler derivative bound.
* `Papers.arxiv_2601_06630.multidimBohrExtremal` and `finOne` specialization lemmas.
-/

public section

open Filter Finset Function Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2601_06630

/-! ### Section 1: Polydisc Schwarz Class $\mathcal{B}_{n,m}$ -/

section PolydiscSchwarzClass

/-- The multidimensional Schwarz map class $\mathcal{B}_{n,m}$: maps
`ω : (Fin n → ℂ) → (Fin n → ℂ)` agreeing on `Metric.ball (0 : Fin n → ℂ) 1` with a tuple of
coordinate-wise disk Schur maps `φ i : ℂ → ℂ` each having zero-multiplicity `m` at `0`. -/
def IsPolydiscSchwarzClass (n m : ℕ) (ω : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ φ : Fin n → ℂ → ℂ,
    (∀ z ∈ ball (0 : Fin n → ℂ) 1, ω z = fun i ↦ φ i (z i)) ∧
    ∀ i : Fin n,
      Complex.IsDiskSchur (φ i) ∧
        (∀ k < m, iteratedDeriv k (φ i) 0 = 0) ∧
        iteratedDeriv m (φ i) 0 ≠ 0

/-- Definitional expansion of `IsPolydiscSchwarzClass`. -/
theorem isPolydiscSchwarzClass_def (n m : ℕ) (ω : (Fin n → ℂ) → (Fin n → ℂ)) :
    IsPolydiscSchwarzClass n m ω =
      (∃ φ : Fin n → ℂ → ℂ,
        (∀ z ∈ ball (0 : Fin n → ℂ) 1, ω z = fun i ↦ φ i (z i)) ∧
        ∀ i : Fin n,
          Complex.IsDiskSchur (φ i) ∧
            (∀ k < m, iteratedDeriv k (φ i) 0 = 0) ∧
            iteratedDeriv m (φ i) 0 ≠ 0) := by
  rw [IsPolydiscSchwarzClass]

/-- Characterization of `IsPolydiscSchwarzClass`. -/
@[simp, grind =]
theorem isPolydiscSchwarzClass_iff {n m : ℕ} {ω : (Fin n → ℂ) → (Fin n → ℂ)} :
    IsPolydiscSchwarzClass n m ω ↔
      ∃ φ : Fin n → ℂ → ℂ,
        (∀ z ∈ ball (0 : Fin n → ℂ) 1, ω z = fun i ↦ φ i (z i)) ∧
        ∀ i : Fin n,
          Complex.IsDiskSchur (φ i) ∧
            (∀ k < m, iteratedDeriv k (φ i) 0 = 0) ∧
            iteratedDeriv m (φ i) 0 ≠ 0 := by
  rw [IsPolydiscSchwarzClass]

/-- Higher-order Schwarz lemma for `ω ∈ IsPolydiscSchwarzClass n m`: for every
`z ∈ Metric.ball 0 1`, `‖ω z‖ ≤ ‖z‖ ^ m`. -/
theorem IsPolydiscSchwarzClass.norm_le_pow {n m : ℕ} {ω : (Fin n → ℂ) → (Fin n → ℂ)}
    (hω : IsPolydiscSchwarzClass n m ω) {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) : ‖ω z‖ ≤ ‖z‖ ^ m := by
  rcases isPolydiscSchwarzClass_iff.mp hω with ⟨φ, heq, hφ⟩
  rw [heq z hz, pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg z) m)]
  intro i
  have hzi : z i ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.mp hz))
  have hle := (hφ i).1.norm_le_pow_of_iteratedDeriv_zero_eq_zero (hφ i).2.1 hzi
  exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) m)

/-- For `1 ≤ m`, every `ω ∈ IsPolydiscSchwarzClass n m` maps `Metric.ball 0 1` into itself. -/
theorem IsPolydiscSchwarzClass.mapsTo_ball {n m : ℕ} {ω : (Fin n → ℂ) → (Fin n → ℂ)}
    (hω : IsPolydiscSchwarzClass n m ω) (hm : 1 ≤ m) {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) : ω z ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hm0 : m ≠ 0 := by omega
  exact (hω.norm_le_pow hz).trans_lt (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) hm0)

private lemma iteratedDeriv_pow_at_zero (m k : ℕ) :
    iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) 0 = if k = m then (m.factorial : ℂ) else 0 := by
  let f : ℂ → ℂ := fun ζ ↦ ζ ^ m
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun j : ℕ ↦ if j = m then (1 : ℂ) else 0)
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <|
    Filter.Eventually.of_forall fun ζ ↦ by
      rw [zero_add]
      refine (hasSum_ite_eq m (ζ ^ m)).congr_fun fun j ↦ ?_
      by_cases hjm : j = m <;> simp [p, hjm]
  have hser := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k) hser
  have htc : iteratedDeriv k f 0 / (k.factorial : ℂ) = if k = m then (1 : ℂ) else 0 := by
    simpa [p, div_eq_inv_mul, mul_comm] using hcoeff
  split_ifs with hkm
  · subst hkm
    rw [ite_eq_left rfl] at htc
    exact (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp htc
  · rw [ite_eq_right hkm] at htc
    exact (div_eq_zero_iff.mp htc).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Coordinate-wise power map `z ↦ (z₁^m, ..., zₙ^m)` belongs to `IsPolydiscSchwarzClass n m`
for every `m : ℕ`. -/
theorem isPolydiscSchwarzClass_pow (n m : ℕ) :
    IsPolydiscSchwarzClass n m (fun z i ↦ z i ^ m) := by
  refine isPolydiscSchwarzClass_iff.mpr ⟨fun _ ζ ↦ ζ ^ m, fun _ _ ↦ rfl, fun _ ↦ ?_⟩
  refine ⟨Complex.isDiskSchur_monomial m, fun k hk ↦ ?_, ?_⟩
  · rw [iteratedDeriv_pow_at_zero, ite_eq_right hk.ne]
  · rw [iteratedDeriv_pow_at_zero, ite_eq_left rfl]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

/-- Non-triviality witness: constant map `1` is not in `IsPolydiscSchwarzClass (n + 1) (m + 1)`. -/
theorem not_isPolydiscSchwarzClass_const_one (n m : ℕ) :
    ¬ IsPolydiscSchwarzClass (n + 1) (m + 1) (fun _ _ ↦ 1) := by
  intro h
  rcases isPolydiscSchwarzClass_iff.mp h with ⟨φ, heq, hφ⟩
  have h0 := heq 0 (mem_ball_self zero_lt_one)
  have hphi0 : φ 0 0 = 1 := (congrFun h0 0).symm
  have hz := (hφ 0).2.1 0 (Nat.zero_lt_succ m)
  rw [iteratedDeriv_zero, hphi0] at hz
  exact one_ne_zero hz

end PolydiscSchwarzClass

/-! ### Section 2: Bohr-Type Functionals $\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D},
\mathcal{E}$ -/

section Functionals

/-- The multidimensional Bohr majorant sum
$\mathcal{A}(z) = \sum_{k=0}^{\infty} \sum_{|\alpha|=k} |a_\alpha| |z|^\alpha$. -/
noncomputable def bohrSum {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℝ :=
  ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n k,
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i

/-- Definitional expansion of `bohrSum`. -/
theorem bohrSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bohrSum f z = ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i := by
  rw [bohrSum]

/-- Evaluation lemma for `bohrSum`. -/
@[simp, grind =]
theorem bohrSum_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bohrSum f z = ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i := by
  rw [bohrSum]

/-- Nonnegativity of `bohrSum`. -/
theorem bohrSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : 0 ≤ bohrSum f z := by
  rw [bohrSum_def]
  exact tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The multidimensional Bohr--Rogosinski sum
$\mathcal{B}(z) = |f(\omega(z))| + \sum_{i=1}^{\infty} \sum_{|\alpha|=iN} |a_\alpha| |z|^\alpha$.
-/
noncomputable def bohrRogosinskiSum {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) : ℝ :=
  ‖f (ω z)‖ + ∑' i : ℕ, ∑ α ∈ Complex.degreeEqFinset n ((i + 1) * N),
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j

/-- Definitional expansion of `bohrRogosinskiSum`. -/
theorem bohrRogosinskiSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) :
    bohrRogosinskiSum f ω N z = ‖f (ω z)‖ + ∑' i : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n ((i + 1) * N),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [bohrRogosinskiSum]

/-- Evaluation lemma for `bohrRogosinskiSum`. -/
@[simp, grind =]
theorem bohrRogosinskiSum_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) :
    bohrRogosinskiSum f ω N z = ‖f (ω z)‖ + ∑' i : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n ((i + 1) * N),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [bohrRogosinskiSum]

/-- Nonnegativity of `bohrRogosinskiSum`. -/
theorem bohrRogosinskiSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) :
    0 ≤ bohrRogosinskiSum f ω N z := by
  rw [bohrRogosinskiSum_def]
  exact add_nonneg (norm_nonneg _)
    (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- The convex combination Bohr--Rogosinski functional
$\mathcal{C}(z) = t|f(\omega(z))| + (1 - t)\sum_{k=0}^\infty \sum_{|\alpha|=k} |a_\alpha|
|z|^\alpha$. -/
noncomputable def convexBohrRogosinskiSum {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (t : ℝ) (z : Fin n → ℂ) : ℝ :=
  t * ‖f (ω z)‖ + (1 - t) * bohrSum f z

/-- Definitional expansion of `convexBohrRogosinskiSum`. -/
theorem convexBohrRogosinskiSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (t : ℝ) (z : Fin n → ℂ) :
    convexBohrRogosinskiSum f ω t z = t * ‖f (ω z)‖ + (1 - t) * bohrSum f z := by
  rw [convexBohrRogosinskiSum]

/-- Evaluation lemma for `convexBohrRogosinskiSum`. -/
@[simp, grind =]
theorem convexBohrRogosinskiSum_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (t : ℝ) (z : Fin n → ℂ) :
    convexBohrRogosinskiSum f ω t z = t * ‖f (ω z)‖ + (1 - t) * bohrSum f z := by
  rw [convexBohrRogosinskiSum]

/-- Nonnegativity of `convexBohrRogosinskiSum` for `t ∈ [0, 1]`. -/
theorem convexBohrRogosinskiSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : Fin n → ℂ) :
    0 ≤ convexBohrRogosinskiSum f ω t z := by
  rw [convexBohrRogosinskiSum_def]
  exact add_nonneg (mul_nonneg ht0 (norm_nonneg _))
    (mul_nonneg (sub_nonneg.mpr ht1) (bohrSum_nonneg f z))

/-- The Euler-operator Bohr functional
$\mathcal{D}(z) = |f(z)| + |Df(z)| + \lambda \sum_{k=2}^\infty \sum_{|\alpha|=k}
|a_\alpha| |z|^\alpha$. -/
noncomputable def eulerBohrSum {n : ℕ} (f : (Fin n → ℂ) → ℂ) (lam : ℝ) (z : Fin n → ℂ) : ℝ :=
  ‖f z‖ + ‖Complex.eulerDeriv f z‖ + lam * ∑' k : ℕ,
    ∑ α ∈ Complex.degreeEqFinset n (k + 2),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j

/-- Definitional expansion of `eulerBohrSum`. -/
theorem eulerBohrSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (lam : ℝ) (z : Fin n → ℂ) :
    eulerBohrSum f lam z = ‖f z‖ + ‖Complex.eulerDeriv f z‖ + lam * ∑' k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n (k + 2),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [eulerBohrSum]

/-- Evaluation lemma for `eulerBohrSum`. -/
@[simp, grind =]
theorem eulerBohrSum_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (lam : ℝ) (z : Fin n → ℂ) :
    eulerBohrSum f lam z = ‖f z‖ + ‖Complex.eulerDeriv f z‖ + lam * ∑' k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n (k + 2),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [eulerBohrSum]

/-- Nonnegativity of `eulerBohrSum` for `0 ≤ lam`. -/
theorem eulerBohrSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (z : Fin n → ℂ) : 0 ≤ eulerBohrSum f lam z := by
  rw [eulerBohrSum_def]
  exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hlam (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- The area-weighted Bohr functional
$\mathcal{E}(z) = t\sum_{k=0}^\infty \sum_{|\alpha|=k} |a_\alpha||z|^\alpha +
(1 - t)\sum_{k=1}^\infty k\sum_{|\alpha|=k} |a_\alpha|^2 |z|^{2\alpha}$. -/
noncomputable def areaBohrSum {n : ℕ} (f : (Fin n → ℂ) → ℂ) (t : ℝ) (z : Fin n → ℂ) : ℝ :=
  t * bohrSum f z + (1 - t) * ∑' k : ℕ,
    ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j)

/-- Definitional expansion of `areaBohrSum`. -/
theorem areaBohrSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (t : ℝ) (z : Fin n → ℂ) :
    areaBohrSum f t z = t * bohrSum f z + (1 - t) * ∑' k : ℕ,
      ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j) := by
  rw [areaBohrSum]

/-- Evaluation lemma for `areaBohrSum`. -/
@[simp, grind =]
theorem areaBohrSum_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (t : ℝ) (z : Fin n → ℂ) :
    areaBohrSum f t z = t * bohrSum f z + (1 - t) * ∑' k : ℕ,
      ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j) := by
  rw [areaBohrSum]

/-- Nonnegativity of `areaBohrSum` for `t ∈ [0, 1]`. -/
theorem areaBohrSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (z : Fin n → ℂ) : 0 ≤ areaBohrSum f t z := by
  rw [areaBohrSum_def]
  exact add_nonneg (mul_nonneg ht0 (bohrSum_nonneg f z))
    (mul_nonneg (sub_nonneg.mpr ht1)
      (tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)))

end Functionals

/-! ### Section 3: Boas--Khavinson Homogeneous Polynomial & Parseval Bounds -/

section HomogeneousAndParseval

private lemma isCompleteReinhardt_unitPolydisc (n : ℕ) :
    Complex.IsCompleteReinhardt (ball (0 : Fin n → ℂ) 1) := by
  rw [Complex.isCompleteReinhardt_iff]
  intro u v hu huv
  rcases eq_or_ne n 0 with rfl | _
  · rw [Subsingleton.elim v u]; exact hu
  · rw [mem_ball, dist_pi_lt_iff zero_lt_one] at hu ⊢
    intro i
    simpa [dist_zero_right] using (huv i).trans_lt (by simpa [dist_zero_right] using hu i)

private lemma hasSum_slice_degree {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {w : Fin n → ℂ} (hw : ‖w‖ ≤ 1)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦
      (∑ α ∈ Complex.degreeEqFinset n m,
        MultiIndex.monomial w α * Complex.holomorphicTaylorCoeff f 0 α) * ζ ^ m) (f (ζ • w)) := by
  have hζw : ζ • w ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg ζ) hw).trans_lt (mem_ball_zero_iff.mp hζ)
  have hsum := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
    isOpen_ball (isCompleteReinhardt_unitPolydisc n) hf.differentiableOn hζw
  have heq : (fun α : MultiIndex n ↦
      (∏ j, (ζ • w) j ^ α j) • Complex.holomorphicTaylorCoeff f 0 α) =
      fun α : MultiIndex n ↦
        (MultiIndex.monomial w α * Complex.holomorphicTaylorCoeff f 0 α) *
          ζ ^ MultiIndex.degree α := by
    ext α
    have hmon : (∏ j, (ζ • w) j ^ α j) = MultiIndex.monomial (ζ • w) α := rfl
    rw [hmon, MultiIndex.monomial_smul, smul_eq_mul]
    ring
  rw [heq] at hsum
  let e : (Σ m : ℕ, ↥(Complex.degreeEqFinset n m)) ≃ MultiIndex n :=
    { toFun p := p.2.1
      invFun α := ⟨MultiIndex.degree α, ⟨α, Complex.mem_degreeEqFinset_iff.mpr rfl⟩⟩
      left_inv p := by
        rcases p with ⟨m, ⟨α, hα⟩⟩
        have hm : MultiIndex.degree α = m := Complex.mem_degreeEqFinset_iff.mp hα
        subst hm; rfl
      right_inv _ := rfl }
  have hsig : HasSum (fun p : Σ m : ℕ, ↥(Complex.degreeEqFinset n m) ↦
      MultiIndex.monomial w p.2.1 * Complex.holomorphicTaylorCoeff f 0 p.2.1 * ζ ^ p.1)
      (f (ζ • w)) := by
    refine (e.symm.hasSum_iff (f := fun p : Σ m : ℕ, ↥(Complex.degreeEqFinset n m) ↦
      MultiIndex.monomial w p.2.1 * Complex.holomorphicTaylorCoeff f 0 p.2.1 * ζ ^ p.1)).mp ?_
    exact hsum.congr_fun fun α ↦ by simp [e]
  refine hsig.sigma fun m ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_attach (Complex.degreeEqFinset n m) fun α ↦
    MultiIndex.monomial w α * Complex.holomorphicTaylorCoeff f 0 α * ζ ^ m]
  exact hasSum_fintype _

private lemma taylorCoeffZero_eq_of_hasSum_nhds {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦ c m * ζ ^ m) (f ζ)) (m : ℕ) :
    Complex.taylorCoeffZero f m = c m := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun ζ hζ ↦ by
    rw [zero_add]
    exact hζ.congr_fun fun k ↦ by simp [p, mul_comm]
  have hser := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff m) hser
  simpa [p, Complex.taylorCoeffZero_def, div_eq_inv_mul, mul_comm] using hcoeff

/-- Uniform slice bound on the $k$-th homogeneous Taylor polynomial of `f ∈ IsPolydiscSchur n`:
for `1 ≤ k` and `‖w‖ ≤ 1`,
`‖∑ α ∈ Complex.degreeEqFinset n k, MultiIndex.monomial w α * holomorphicTaylorCoeff f 0 α‖ ≤
  1 - ‖f 0‖ ^ 2`. -/
theorem norm_degreeHomogPoly_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {k : ℕ} (hk : 1 ≤ k) {w : Fin n → ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∑ α ∈ Complex.degreeEqFinset n k,
      MultiIndex.monomial w α * Complex.holomorphicTaylorCoeff f 0 α‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hslice := hf.isDiskSchur_slice hw
  have hhas : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦
      (∑ α ∈ Complex.degreeEqFinset n m,
        MultiIndex.monomial w α * Complex.holomorphicTaylorCoeff f 0 α) * ζ ^ m)
      (f (ζ • w)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
    exact hasSum_slice_degree hf hw hζ
  have htc := taylorCoeffZero_eq_of_hasSum_nhds hhas k
  have hwiener := hslice.norm_taylorCoeffZero_le hk
  simpa [htc, Complex.taylorCoeffZero_zero] using hwiener

private lemma rootOfUnity_ortho (M : ℕ) (hM : 1 ≤ M) {a b : ℕ} (ha : a < M) (hb : b < M) :
    ∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I * (r.val * a : ℕ) / M) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r.val * b : ℕ) / M)) =
      if a = b then (M : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * m / M) = ζ ^ m := fun m ↦ by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show (2 * Real.pi * Complex.I / (M : ℂ)) = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hconj : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', hζ_norm]; simp
  have hζ_mul : ζ * starRingEnd ℂ ζ = 1 := mul_comm (starRingEnd ℂ ζ) ζ ▸ hconj
  have hrewrite : ∀ r : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (r.val * a : ℕ) / M) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r.val * b : ℕ) / M)) =
        (ζ ^ a * starRingEnd ℂ (ζ ^ b)) ^ r.val := fun r ↦ by
    calc Complex.exp (2 * Real.pi * Complex.I * (r.val * a : ℕ) / M) *
            starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r.val * b : ℕ) / M))
        = ζ ^ (a * r.val) * starRingEnd ℂ (ζ ^ (b * r.val)) := by
            rw [hterm, hterm, mul_comm r.val a, mul_comm r.val b]
      _ = (ζ ^ a) ^ r.val * (starRingEnd ℂ (ζ ^ b)) ^ r.val := by
            rw [pow_mul, pow_mul, map_pow]
      _ = (ζ ^ a * starRingEnd ℂ (ζ ^ b)) ^ r.val := (mul_pow _ _ _).symm
  simp_rw [hrewrite]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have h1 : ζ ^ a * starRingEnd ℂ (ζ ^ a) = 1 := by
      rw [map_pow, ← mul_pow, hζ_mul, one_pow]
    simp_rw [h1, one_pow]
    simp
  · rw [ite_eq_right hab]
    let ξ : ℂ := ζ ^ a * starRingEnd ℂ (ζ ^ b)
    have hξM : ξ ^ M = 1 := by
      have hζM : ζ ^ M = 1 := by
        rw [← hterm, show 2 * Real.pi * Complex.I * (M : ℂ) / M = (2 * Real.pi * Complex.I) by
          field_simp [hMC0], Complex.exp_two_pi_mul_I]
      simp only [ξ, mul_pow]
      rw [← pow_mul, ← map_pow, ← pow_mul, mul_comm a M, mul_comm b M, pow_mul, pow_mul, hζM]
      simp
    have hξ_ne : ξ ≠ 1 := by
      intro hξ1
      have hpow_ne : ∀ d : ℕ, 0 < d → d < M → ζ ^ d ≠ 1 := fun d hd0 hdM hzd ↦ by
        rw [← hterm] at hzd
        let θ : ℝ := 2 * Real.pi * (d : ℝ) / M
        have hθ_pos : 0 < θ := by positivity
        have hθ_lt : θ < 2 * Real.pi := by
          dsimp [θ]
          rw [mul_div_assoc, mul_lt_iff_lt_one_right (by positivity)]
          exact (div_lt_one (by exact_mod_cast hM)).mpr (by exact_mod_cast hdM)
        by_cases hθpi : θ ≤ Real.pi
        · have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp 0 := by
            rw [Complex.exp_zero, ← hzd]
            congr 1; dsimp [θ]; push_cast; ring
          have heq := Complex.exp_inj_of_neg_pi_lt_of_le_pi
            (by rw [Complex.mul_im]; simp only [Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith [Real.pi_pos])
            (by rw [Complex.mul_im]; simp only [Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; exact hθpi)
            (by simp only [Complex.zero_im]; linarith [Real.pi_pos])
            (by simp only [Complex.zero_im]; exact Real.pi_pos.le) hexp_eq
          have him := congrArg Complex.im heq
          simp at him
          linarith
        · have hθ_gt : Real.pi < θ := lt_of_not_ge hθpi
          let θ' : ℝ := θ - 2 * Real.pi
          have hexp_eq : Complex.exp ((θ' : ℂ) * Complex.I) = Complex.exp 0 := by
            have hsub : (θ' : ℂ) * Complex.I = (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
              dsimp [θ']; push_cast; ring
            rw [Complex.exp_zero, hsub, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ← hzd]
            congr 1; dsimp [θ]; push_cast; ring
          have heq := Complex.exp_inj_of_neg_pi_lt_of_le_pi
            (by rw [Complex.mul_im]; simp only [Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith)
            (by rw [Complex.mul_im]; simp only [Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith)
            (by simp only [Complex.zero_im]; linarith [Real.pi_pos])
            (by simp only [Complex.zero_im]; exact Real.pi_pos.le) hexp_eq
          have him := congrArg Complex.im heq
          simp at him
          linarith
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hsimp : ξ = (starRingEnd ℂ ζ) ^ (b - a) := by
          have hb_eq : ζ ^ b = ζ ^ a * ζ ^ (b - a) := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          dsimp [ξ]
          rw [hb_eq, map_mul, map_pow, map_pow]
          calc ζ ^ a * ((starRingEnd ℂ ζ) ^ a * (starRingEnd ℂ ζ) ^ (b - a))
              = (ζ * starRingEnd ℂ ζ) ^ a * (starRingEnd ℂ ζ) ^ (b - a) := by
                  rw [mul_pow]; ring
            _ = (starRingEnd ℂ ζ) ^ (b - a) := by rw [hζ_mul, one_pow, one_mul]
        have h1' : (starRingEnd ℂ ζ) ^ (b - a) = 1 := hsimp ▸ hξ1
        have h2' : ζ ^ (b - a) = 1 := by
          have hs := congrArg (starRingEnd ℂ) h1'
          simpa [map_pow] using hs
        exact hpow_ne (b - a) (by omega) (by omega) h2'
      · have hsimp : ξ = ζ ^ (a - b) := by
          have ha_eq : ζ ^ a = ζ ^ b * ζ ^ (a - b) := by
            rw [← pow_add, Nat.add_sub_cancel' hgt.le]
          dsimp [ξ]
          rw [ha_eq, map_pow]
          calc ζ ^ b * ζ ^ (a - b) * (starRingEnd ℂ ζ) ^ b
              = ζ ^ (a - b) * (ζ * starRingEnd ℂ ζ) ^ b := by rw [mul_pow]; ring
            _ = ζ ^ (a - b) := by rw [hζ_mul, one_pow, mul_one]
        exact hpow_ne (a - b) (by omega) (by omega) (hsimp ▸ hξ1)
    have hsum_fin : (∑ r : Fin M, ξ ^ r.val) = ∑ r ∈ Finset.range M, ξ ^ r :=
      Fin.sum_univ_eq_sum_range (fun r ↦ ξ ^ r) M
    rw [hsum_fin]
    have hm := geom_sum_mul ξ M
    rw [hξM, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hξ_ne)

/-- **Boas--Khavinson $L^2$ Parseval coefficient bound**: for every `f ∈ IsPolydiscSchur n` and
every degree `1 ≤ k`,
`∑ α ∈ Complex.degreeEqFinset n k, ‖holomorphicTaylorCoeff f 0 α‖ ^ 2 ≤ (1 - ‖f 0‖ ^ 2) ^ 2`.
-/
theorem sum_sq_holomorphicTaylorCoeff_degreeEq_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {k : ℕ} (hk : 1 ≤ k) :
    ∑ α ∈ Complex.degreeEqFinset n k, ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 ≤
      (1 - ‖f 0‖ ^ 2) ^ 2 := by
  let M : ℕ := k + 1
  have hM : 1 ≤ M := by omega
  let a : MultiIndex n → ℂ := Complex.holomorphicTaylorCoeff f 0
  let S : Finset (MultiIndex n) := Complex.degreeEqFinset n k
  let P : (Fin n → ℂ) → ℂ := fun w ↦ ∑ α ∈ S, MultiIndex.monomial w α * a α
  let w : (Fin n → Fin M) → Fin n → ℂ :=
    fun u i ↦ Complex.exp (2 * Real.pi * Complex.I * (u i).val / M)
  have hw_norm : ∀ u : Fin n → Fin M, ‖w u‖ ≤ 1 := fun u ↦ by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    dsimp [w]
    rw [show (2 * Real.pi * Complex.I * ((u i).val : ℂ) / (M : ℂ)) =
        ((2 * Real.pi * ((u i).val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hP_le : ∀ u : Fin n → Fin M, ‖P (w u)‖ ^ 2 ≤ (1 - ‖f 0‖ ^ 2) ^ 2 := fun u ↦ by
    have h1 := norm_degreeHomogPoly_le hf hk (hw_norm u)
    have h2 : 0 ≤ ‖P (w u)‖ := norm_nonneg _
    nlinarith
  have hid : ((∑ u : Fin n → Fin M, ‖P (w u)‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℂ) ^ n) * ∑ α ∈ S, ((‖a α‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq : ∀ u : Fin n → Fin M,
        ((‖P (w u)‖ ^ 2 : ℝ) : ℂ) = P (w u) * starRingEnd ℂ (P (w u)) := fun u ↦ by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [Complex.ofReal_sum]
    simp_rw [hnormSq, P, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ α ∈ S, ∑ u : Fin n → Fin M, ∑ β ∈ S,
        MultiIndex.monomial (w u) α * a α *
          (starRingEnd ℂ (MultiIndex.monomial (w u) β) * starRingEnd ℂ (a β))) =
        ∑ α ∈ S, ∑ β ∈ S, a α * starRingEnd ℂ (a β) *
          ∑ u : Fin n → Fin M,
            ∏ i : Fin n, w u i ^ α i * starRingEnd ℂ (w u i ^ β i) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [MultiIndex.monomial_def, map_prod, Finset.prod_mul_distrib]
      ring
    rw [hswap]
    have hprod_sum : ∀ α β : MultiIndex n,
        (∑ u : Fin n → Fin M, ∏ i : Fin n, w u i ^ α i * starRingEnd ℂ (w u i ^ β i)) =
          ∏ i : Fin n, ∑ r : Fin M,
            Complex.exp (2 * Real.pi * Complex.I * (r.val * α i : ℕ) / M) *
              starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r.val * β i : ℕ) / M)) := by
      intro α β
      have hre : ∀ u : Fin n → Fin M,
          (∏ i : Fin n, w u i ^ α i * starRingEnd ℂ (w u i ^ β i)) =
            ∏ i : Fin n,
              Complex.exp (2 * Real.pi * Complex.I * ((u i).val * α i : ℕ) / M) *
                starRingEnd ℂ
                  (Complex.exp (2 * Real.pi * Complex.I * ((u i).val * β i : ℕ) / M)) := fun u ↦ by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [w]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        rw [show (α i : ℂ) * (2 * Real.pi * Complex.I * ((u i).val : ℂ) / M) =
              2 * Real.pi * Complex.I * ((u i).val * α i : ℕ) / M by push_cast; ring,
          show (β i : ℂ) * (2 * Real.pi * Complex.I * ((u i).val : ℂ) / M) =
              2 * Real.pi * Complex.I * ((u i).val * β i : ℕ) / M by push_cast; ring]
      simp_rw [hre]
      exact (Fintype.prod_sum (fun i (r : Fin M) ↦
        Complex.exp (2 * Real.pi * Complex.I * (r.val * α i : ℕ) / M) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r.val * β i : ℕ) / M)))).symm
    have hortho : ∀ α ∈ S, ∀ β ∈ S,
        (∑ u : Fin n → Fin M, ∏ i : Fin n, w u i ^ α i * starRingEnd ℂ (w u i ^ β i)) =
          if α = β then (M : ℂ) ^ n else 0 := fun α hα β hβ ↦ by
      rw [hprod_sum α β]
      have hα_lt : ∀ i : Fin n, α i < M := fun i ↦
        Nat.lt_succ_of_le ((MultiIndex.apply_le_degree α i).trans
          (Complex.mem_degreeEqFinset_iff.mp hα).le)
      have hβ_lt : ∀ i : Fin n, β i < M := fun i ↦
        Nat.lt_succ_of_le ((MultiIndex.apply_le_degree β i).trans
          (Complex.mem_degreeEqFinset_iff.mp hβ).le)
      have hfac : ∀ i : Fin n,
          (∑ r : Fin M,
            Complex.exp (2 * Real.pi * Complex.I * (r.val * α i : ℕ) / M) *
              starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r.val * β i : ℕ) / M))) =
            if α i = β i then (M : ℂ) else 0 :=
        fun i ↦ rootOfUnity_ortho M hM (hα_lt i) (hβ_lt i)
      simp_rw [hfac]
      by_cases h : α = β
      · subst h
        simp
      · rw [ite_eq_right h]
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, α i₀ ≠ β i₀ := by
          by_contra hall
          push Not at hall
          exact h (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have heval : (∑ α ∈ S, ∑ β ∈ S, a α * starRingEnd ℂ (a β) *
        ∑ u : Fin n → Fin M, ∏ i : Fin n, w u i ^ α i * starRingEnd ℂ (w u i ^ β i)) =
        ∑ α ∈ S, ((M : ℂ) ^ n) * ((‖a α‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.sum_eq_single α]
      · rw [hortho α hα α hα, ite_eq_left rfl, Complex.mul_conj', Complex.ofReal_pow]; ring
      · intro β hβ hne
        rw [hortho α hα β hβ, ite_eq_right hne.symm, mul_zero]
      · intro hnot; exact absurd hα hnot
    rw [heval, ← Finset.mul_sum]
  have hreal_eq : (∑ u : Fin n → Fin M, ‖P (w u)‖ ^ 2) = (M : ℝ) ^ n * ∑ α ∈ S, ‖a α‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum] using hid
  have hbound : (M : ℝ) ^ n * ∑ α ∈ S, ‖a α‖ ^ 2 ≤ (M : ℝ) ^ n * (1 - ‖f 0‖ ^ 2) ^ 2 := by
    calc (M : ℝ) ^ n * ∑ α ∈ S, ‖a α‖ ^ 2
        = ∑ u : Fin n → Fin M, ‖P (w u)‖ ^ 2 := hreal_eq.symm
      _ ≤ ∑ _u : Fin n → Fin M, (1 - ‖f 0‖ ^ 2) ^ 2 := Finset.sum_le_sum fun u _ ↦ hP_le u
      _ = (M : ℝ) ^ n * (1 - ‖f 0‖ ^ 2) ^ 2 := by simp
  have hMn_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (by exact_mod_cast hM) n
  exact le_of_mul_le_mul_left hbound hMn_pos

private lemma sum_degreeEq_prod_pow_le {n : ℕ} (k : ℕ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ α ∈ Complex.degreeEqFinset n k, ∏ i : Fin n, x i ^ α i ≤ (∑ i : Fin n, x i) ^ k := by
  let φ : (Fin k → Fin n) → MultiIndex n := fun p i ↦ (Finset.univ.filter fun j ↦ p j = i).card
  have hmaps : MapsTo φ (Finset.univ : Finset (Fin k → Fin n))
      (Complex.degreeEqFinset n k) := fun p _ ↦ by
    rw [Finset.mem_coe, Complex.mem_degreeEqFinset_iff, MultiIndex.degree_def]
    simp only [φ]
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ : Finset (Fin n)).biUnion (fun i ↦ Finset.univ.filter (p · = i)) =
          Finset.univ := by
        ext j; simp
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · intro i₁ _ i₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  have hfib : (∑ i : Fin n, x i) ^ k =
      ∑ α ∈ Complex.degreeEqFinset n k,
        ∑ p ∈ Finset.univ.filter (fun p ↦ φ p = α), ∏ j : Fin k, x (p j) := by
    rw [Fintype.sum_pow]
    exact (Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ ∏ j : Fin k, x (p j))).symm
  rw [hfib]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hdeg : MultiIndex.degree α = k := Complex.mem_degreeEqFinset_iff.mp hα
  let p₀ : Fin k → Fin n := α.coordFun ∘ (finCongr hdeg).symm
  have hp₀ : p₀ ∈ Finset.univ.filter (fun p ↦ φ p = α) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
    simp only [φ]
    rw [← MultiIndex.card_coordFun_eq α i, Fintype.card_subtype]
    exact Finset.card_bij (fun l _ ↦ (finCongr hdeg).symm l)
      (fun l hl ↦ by simpa [p₀] using (Finset.mem_filter.mp hl).2)
      (fun l₁ _ l₂ _ h ↦ (finCongr hdeg).symm.injective h)
      (fun l hl ↦ ⟨finCongr hdeg l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [p₀] using (Finset.mem_filter.mp hl).2⟩, by simp⟩)
  have hterm : ∏ j : Fin k, x (p₀ j) = ∏ i : Fin n, x i ^ α i := by
    have hp₀_eq : φ p₀ = α := (Finset.mem_filter.mp hp₀).2
    have hprod := Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (g := p₀) (f := fun j ↦ x (p₀ j))
    rw [← hprod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcon : ∏ j ∈ Finset.univ.filter (fun j ↦ p₀ j = i), x (p₀ j) =
        ∏ _j ∈ Finset.univ.filter (fun j ↦ p₀ j = i), x i :=
      Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hcon, Finset.prod_const, ← hp₀_eq]
  rw [← hterm]
  exact Finset.single_le_sum (fun p _ ↦ Finset.prod_nonneg fun j _ ↦ hx (p j)) hp₀

/-- **Boas--Khavinson degree-slice bound**: for every `f ∈ IsPolydiscSchur n`, `1 ≤ k`, and
`z : Fin n → ℂ`,
`∑ α ∈ Complex.degreeEqFinset n k, ‖holomorphicTaylorCoeff f 0 α‖ * ∏ i, ‖z i‖ ^ α i ≤
  (1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) ^ k`. -/
theorem degreeSlice_norm_le_sqrt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {k : ℕ} (hk : 1 ≤ k) (z : Fin n → ℂ) :
    ∑ α ∈ Complex.degreeEqFinset n k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
        (1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) ^ k := by
  let S := Complex.degreeEqFinset n k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun α ↦ ‖Complex.holomorphicTaylorCoeff f 0 α‖)
    (fun α ↦ ∏ i : Fin n, ‖z i‖ ^ α i)
  have hA : ∑ α ∈ S, ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 ≤ (1 - ‖f 0‖ ^ 2) ^ 2 :=
    sum_sq_holomorphicTaylorCoeff_degreeEq_le hf hk
  have hB : ∑ α ∈ S, (∏ i : Fin n, ‖z i‖ ^ α i) ^ 2 ≤ (Real.sqrt n * ‖z‖) ^ (2 * k) := by
    have hpow : ∀ α : MultiIndex n, (∏ i : Fin n, ‖z i‖ ^ α i) ^ 2 =
        ∏ i : Fin n, (‖z i‖ ^ 2) ^ α i := fun α ↦ by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, mul_comm, pow_mul]
    simp_rw [hpow]
    calc ∑ α ∈ S, ∏ i : Fin n, (‖z i‖ ^ 2) ^ α i
        ≤ (∑ i : Fin n, ‖z i‖ ^ 2) ^ k :=
          sum_degreeEq_prod_pow_le k (fun i ↦ sq_nonneg _)
      _ ≤ (∑ _i : Fin n, ‖z‖ ^ 2) ^ k := by
          gcongr with i
          exact norm_le_pi_norm z i
      _ = ((n : ℝ) * ‖z‖ ^ 2) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt n ^ 2) ^ k * (‖z‖ ^ 2) ^ k := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (Real.sqrt n * ‖z‖) ^ (2 * k) := by
          rw [← pow_mul, ← pow_mul, ← mul_pow]
  have hf0 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
  have hsq : (∑ α ∈ S, ‖Complex.holomorphicTaylorCoeff f 0 α‖ *
      ∏ i : Fin n, ‖z i‖ ^ α i) ^ 2 ≤
      ((1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) ^ k) ^ 2 := by
    calc (∑ α ∈ S, ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i) ^ 2
        ≤ (∑ α ∈ S, ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) *
            (∑ α ∈ S, (∏ i : Fin n, ‖z i‖ ^ α i) ^ 2) := hcs
      _ ≤ (1 - ‖f 0‖ ^ 2) ^ 2 * (Real.sqrt n * ‖z‖) ^ (2 * k) :=
          mul_le_mul hA hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = ((1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) ^ k) ^ 2 := by
          rw [mul_pow (1 - ‖f 0‖ ^ 2), ← pow_mul, mul_comm k 2]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Boas--Khavinson $\sqrt{n}$-scaled Bohr tail bound: for `1 ≤ K` and `Real.sqrt n * ‖z‖ < 1`,
`∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + K), ‖holomorphicTaylorCoeff f 0 α‖ * ∏ i, ‖z i‖ ^ α i
  ≤ (1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) ^ K / (1 - Real.sqrt n * ‖z‖)`. -/
theorem bohrTail_le_sqrt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {K : ℕ} (hK : 1 ≤ K) {z : Fin n → ℂ}
    (hz : Real.sqrt n * ‖z‖ < 1) :
    ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + K),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
        (1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) ^ K / (1 - Real.sqrt n * ‖z‖) := by
  let ρ : ℝ := Real.sqrt n * ‖z‖
  have hρ0 : 0 ≤ ρ := by positivity
  have hterm : ∀ k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n (k + K),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
          (1 - ‖f 0‖ ^ 2) * ρ ^ K * ρ ^ k := fun k ↦ by
    calc ∑ α ∈ Complex.degreeEqFinset n (k + K),
          ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i
        ≤ (1 - ‖f 0‖ ^ 2) * ρ ^ (k + K) := degreeSlice_norm_le_sqrt hf (by omega) z
      _ = (1 - ‖f 0‖ ^ 2) * ρ ^ K * ρ ^ k := by rw [add_comm k K, pow_add]; ring
  have hgeom : Summable (fun k : ℕ ↦ (1 - ‖f 0‖ ^ 2) * ρ ^ K * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hz).mul_left _
  have hsum : Summable (fun k : ℕ ↦ ∑ α ∈ Complex.degreeEqFinset n (k + K),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i) :=
    hgeom.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hterm
  calc ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + K),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i
      ≤ ∑' k : ℕ, ((1 - ‖f 0‖ ^ 2) * ρ ^ K) * ρ ^ k := hsum.tsum_le_tsum hterm hgeom
    _ = (1 - ‖f 0‖ ^ 2) * ρ ^ K / (1 - ρ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hz, div_eq_mul_inv]

end HomogeneousAndParseval

/-! ### Section 4: Summability, Degree-Slice Wiener Bounds, and Tight Slice Euler Bound -/

section DegreeSliceBounds

private lemma summable_prod_pow_real : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
    Summable (fun α : Fin n → ℕ ↦ ∏ i : Fin n, r ^ α i)
  | 0, _, _, _ => (hasSum_fintype _).summable
  | n + 1, r, hr0, hr1 => by
    have ih := summable_prod_pow_real n hr0 hr1
    have hg : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr0 hr1
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun α := (α 0, Fin.tail α)
        invFun p := Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail
        right_inv p := by simp }
    refine (e.symm.summable_iff (f := fun α : Fin (n + 1) → ℕ ↦ ∏ i, r ^ α i)).mp ?_
    have hm : Summable (fun p : ℕ × (Fin n → ℕ) ↦ r ^ p.1 * ∏ i : Fin n, r ^ p.2 i) := by
      have hg' : Summable (fun m : ℕ ↦ ‖r ^ m‖) := hg.congr fun m ↦
        (Real.norm_of_nonneg (pow_nonneg hr0 m)).symm
      have ih' : Summable (fun β : Fin n → ℕ ↦ ‖∏ i : Fin n, r ^ β i‖) := ih.congr fun β ↦
        (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg hr0 (β i))).symm
      exact summable_mul_of_summable_norm hg' ih'
    refine hm.congr fun p ↦ ?_
    change r ^ p.1 * ∏ i : Fin n, r ^ p.2 i = ∏ i : Fin (n + 1), r ^ (Fin.cons p.1 p.2 i)
    rw [Fin.prod_univ_succ]
    simp

private lemma summable_multiIndex_bohrTerm {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    Summable (fun α : MultiIndex n ↦
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine (summable_prod_pow_real n (norm_nonneg z) hz_lt).of_nonneg_of_le
    (fun _ ↦ by positivity) (fun α ↦ ?_)
  have hc : ‖Complex.holomorphicTaylorCoeff f 0 α‖ ≤ 1 := by
    by_cases hα : α = 0
    · subst hα; simpa [Complex.holomorphicTaylorCoeff_zero] using hf.norm_apply_zero_le_one
    · linarith [hf.norm_holomorphicTaylorCoeff_le hα, sq_nonneg ‖f 0‖]
  have hprod : (∏ i : Fin n, ‖z i‖ ^ α i) ≤ ∏ i : Fin n, ‖z‖ ^ α i := by
    gcongr with i _
    exact norm_le_pi_norm z i
  exact (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans
    (by simpa using hprod)

private def sigmaDegreeEquiv (n : ℕ) :
    (Σ k : ℕ, ↥(Complex.degreeEqFinset n k)) ≃ MultiIndex n where
  toFun p := p.2.1
  invFun α := ⟨MultiIndex.degree α, ⟨α, Complex.mem_degreeEqFinset_iff.mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨α, hα⟩⟩
    have hk : MultiIndex.degree α = k := Complex.mem_degreeEqFinset_iff.mp hα
    subst hk; rfl
  right_inv _ := rfl

/-- The degree-slice Bohr terms are unconditionally summable on `Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem summable_degreeSliceNorm {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    Summable (fun k : ℕ ↦ ∑ α ∈ Complex.degreeEqFinset n k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i) := by
  have hsig : Summable (fun p : Σ k : ℕ, ↥(Complex.degreeEqFinset n k) ↦
      ‖Complex.holomorphicTaylorCoeff f 0 p.2.1‖ * ∏ i : Fin n, ‖z i‖ ^ p.2.1 i) :=
    ((sigmaDegreeEquiv n).summable_iff).mpr (summable_multiIndex_bohrTerm hf hz)
  refine hsig.sigma.congr fun k ↦ ?_
  rw [← Finset.sum_coe_sort (Complex.degreeEqFinset n k) fun α ↦
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i]
  exact tsum_fintype _

/-- The area-weighted degree-slice terms are summable on `Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem summable_degreeSliceNormSq {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ i : Fin n, ‖z i‖ ^ (2 * α i)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have h1d : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (‖z‖ ^ 2) ^ (k + 1)) := by
    have hser : Summable (fun k : ℕ ↦ ((k + 1).choose 1 : ℝ) * (‖z‖ ^ 2) ^ k) :=
      (hasSum_choose_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg (sq_nonneg ‖z‖)]; exact hr2)).summable
    refine (hser.mul_left (‖z‖ ^ 2)).congr fun k ↦ ?_
    rw [Nat.choose_one_right, pow_succ']
    ring
  refine h1d.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    fun k ↦ ?_
  have hprod_le : ∀ α ∈ Complex.degreeEqFinset n (k + 1),
      ∏ i : Fin n, ‖z i‖ ^ (2 * α i) ≤ (‖z‖ ^ 2) ^ (k + 1) := fun α hα ↦ by
    have hdeg : MultiIndex.degree α = k + 1 := Complex.mem_degreeEqFinset_iff.mp hα
    calc ∏ i : Fin n, ‖z i‖ ^ (2 * α i)
        = ∏ i : Fin n, (‖z i‖ ^ 2) ^ α i := Finset.prod_congr rfl fun i _ ↦ by
            rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ∏ i : Fin n, (‖z‖ ^ 2) ^ α i := by
            gcongr with i _; exact norm_le_pi_norm z i
      _ = (‖z‖ ^ 2) ^ (k + 1) := by rw [Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def, hdeg]
  have hsum_sq : ∑ α ∈ Complex.degreeEqFinset n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 ≤ 1 := by
    have h := sum_sq_holomorphicTaylorCoeff_degreeEq_le hf (Nat.succ_pos k)
    have h1 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
    have h2 : 1 - ‖f 0‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖f 0‖]
    have hf0 : (1 - ‖f 0‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
    exact h.trans hf0
  calc ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ i : Fin n, ‖z i‖ ^ (2 * α i)
      ≤ ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
          ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * (‖z‖ ^ 2) ^ (k + 1) := by
          gcongr with α hα; exact hprod_le α hα
    _ = ((k + 1 : ℕ) : ℝ) * ((∑ α ∈ Complex.degreeEqFinset n (k + 1),
          ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) * (‖z‖ ^ 2) ^ (k + 1)) := by
          rw [Finset.sum_mul]
    _ ≤ ((k + 1 : ℕ) : ℝ) * (1 * (‖z‖ ^ 2) ^ (k + 1)) := by gcongr
    _ = ((k + 1 : ℕ) : ℝ) * (‖z‖ ^ 2) ^ (k + 1) := by rw [one_mul]

/-- Decomposition of `bohrSum` into `‖f 0‖` and its positive-degree tail on `Metric.ball 0 1`. -/
theorem bohrSum_eq_norm_zero_add_tsum {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    bohrSum f z = ‖f 0‖ + ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + 1),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i := by
  rw [bohrSum_def, (summable_degreeSliceNorm hf hz).tsum_eq_zero_add]
  congr 1
  have hdeg0 : Complex.degreeEqFinset n 0 = {0} := by
    ext α
    simp [Complex.mem_degreeEqFinset_iff, MultiIndex.degree_eq_zero_iff]
  simp [hdeg0, Complex.holomorphicTaylorCoeff_zero]

/-- Degree-slice Wiener upper bound: for `f ∈ IsPolydiscSchur n`, `1 ≤ k`, and `z : Fin n → ℂ`,
`∑ α ∈ Complex.degreeEqFinset n k, ‖holomorphicTaylorCoeff f 0 α‖ * ∏ i, ‖z i‖ ^ α i ≤
  (1 - ‖f 0‖ ^ 2) * ((n : ℝ) * ‖z‖) ^ k`. -/
theorem degreeSlice_norm_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {k : ℕ} (hk : 1 ≤ k) (z : Fin n → ℂ) :
    ∑ α ∈ Complex.degreeEqFinset n k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
        (1 - ‖f 0‖ ^ 2) * ((n : ℝ) * ‖z‖) ^ k := by
  have hterm : ∀ α ∈ Complex.degreeEqFinset n k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
        (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ k := fun α hα ↦ by
    have hdeg : MultiIndex.degree α = k := Complex.mem_degreeEqFinset_iff.mp hα
    have hα0 : α ≠ 0 := fun h0 ↦ by
      rw [h0, MultiIndex.degree_zero] at hdeg; omega
    have hc := hf.norm_holomorphicTaylorCoeff_le hα0
    have hp : (∏ i : Fin n, ‖z i‖ ^ α i) ≤ ‖z‖ ^ k := by
      calc ∏ i : Fin n, ‖z i‖ ^ α i
          ≤ ∏ i : Fin n, ‖z‖ ^ α i := by gcongr with i _; exact norm_le_pi_norm z i
        _ = ‖z‖ ^ k := by rw [Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def, hdeg]
    exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)])
  have hf0 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
  calc ∑ α ∈ Complex.degreeEqFinset n k,
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i
      ≤ ∑ _α ∈ Complex.degreeEqFinset n k, (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ k :=
        Finset.sum_le_sum hterm
    _ = ((Complex.degreeEqFinset n k).card : ℝ) * ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ k) := by simp
    _ ≤ (n : ℝ) ^ k * ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ k) := by
        gcongr
        exact_mod_cast Complex.card_degreeEqFinset_le n k
    _ = (1 - ‖f 0‖ ^ 2) * ((n : ℝ) * ‖z‖) ^ k := by rw [mul_pow]; ring

/-- Wiener tail bound for degrees `≥ K` (`1 ≤ K`) when `(n : ℝ) * ‖z‖ < 1`. -/
theorem bohrTail_le {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {K : ℕ} (hK : 1 ≤ K) {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ < 1) :
    ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + K),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
        (1 - ‖f 0‖ ^ 2) * ((n : ℝ) * ‖z‖) ^ K / (1 - (n : ℝ) * ‖z‖) := by
  let ρ : ℝ := (n : ℝ) * ‖z‖
  have hρ0 : 0 ≤ ρ := by positivity
  have hterm : ∀ k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n (k + K),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i ≤
          (1 - ‖f 0‖ ^ 2) * ρ ^ K * ρ ^ k := fun k ↦ by
    calc ∑ α ∈ Complex.degreeEqFinset n (k + K),
          ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i
        ≤ (1 - ‖f 0‖ ^ 2) * ρ ^ (k + K) := degreeSlice_norm_le hf (by omega) z
      _ = (1 - ‖f 0‖ ^ 2) * ρ ^ K * ρ ^ k := by rw [add_comm k K, pow_add]; ring
  have hgeom : Summable (fun k : ℕ ↦ (1 - ‖f 0‖ ^ 2) * ρ ^ K * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hz).mul_left _
  have hsum : Summable (fun k : ℕ ↦ ∑ α ∈ Complex.degreeEqFinset n (k + K),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i) :=
    hgeom.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hterm
  calc ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + K),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ i : Fin n, ‖z i‖ ^ α i
      ≤ ∑' k : ℕ, ((1 - ‖f 0‖ ^ 2) * ρ ^ K) * ρ ^ k := hsum.tsum_le_tsum hterm hgeom
    _ = (1 - ‖f 0‖ ^ 2) * ρ ^ K / (1 - ρ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hz, div_eq_mul_inv]

/-- Wiener majorant upper bound on `bohrSum` for `f ∈ IsPolydiscSchur n` and `(n : ℝ) * ‖z‖ < 1`.
-/
theorem bohrSum_le_add_mul {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ < 1) :
    bohrSum f z ≤
      ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * ((n : ℝ) * ‖z‖) / (1 - (n : ℝ) * ‖z‖) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hz0 : z = 0 := Subsingleton.elim z 0
    subst hz0
    rw [bohrSum_eq_norm_zero_add_tsum hf (mem_ball_self zero_lt_one)]
    have hemp : ∀ k : ℕ, Complex.degreeEqFinset 0 (k + 1) = ∅ := fun k ↦ by
      ext α
      simp [Complex.mem_degreeEqFinset_iff, MultiIndex.degree_def]
    simp [hemp]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact (le_mul_of_one_le_left (norm_nonneg z) hn1).trans_lt hz
    rw [bohrSum_eq_norm_zero_add_tsum hf hz_ball]
    gcongr
    simpa only [pow_one] using bohrTail_le hf le_rfl hz

/-- Tight slice Schwarz--Pick bound for the Euler derivative on the unit polydisc (with factor
`‖z‖` rather than `n * ‖z‖`): for every `f ∈ IsPolydiscSchur n` and `z ∈ Metric.ball 0 1`,
`‖Complex.eulerDeriv f z‖ ≤ ‖z‖ * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)`. -/
theorem norm_eulerDeriv_le_norm {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖Complex.eulerDeriv f z‖ ≤ ‖z‖ * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let u : Fin n → ℂ := ((‖z‖ : ℂ)⁻¹) • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • u)
    have hslice : Complex.IsDiskSchur g := hf.isDiskSchur_slice hu_norm.le
    have hval : (‖z‖ : ℂ) • u = z := by
      ext i; dsimp [u]
      simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hdiff_f : DifferentiableAt ℂ f ((‖z‖ : ℂ) • u) :=
      hval.symm ▸ hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hderiv_lin : HasDerivAt (fun ζ : ℂ ↦ ζ • u) u (‖z‖ : ℂ) := by
      simpa using (hasDerivAt_id (‖z‖ : ℂ)).smul_const u
    have hderiv_g : HasDerivAt g (fderiv ℂ f z u) (‖z‖ : ℂ) := by
      have hcomp := hdiff_f.hasFDerivAt.comp_hasDerivAt (‖z‖ : ℂ) hderiv_lin
      simpa only [g, Function.comp_def, hval] using hcomp
    have heq_deriv : deriv g (‖z‖ : ℂ) = (‖z‖ : ℂ)⁻¹ * Complex.eulerDeriv f z := by
      rw [hderiv_g.deriv, show u = (‖z‖ : ℂ)⁻¹ • z from rfl, map_smul, smul_eq_mul,
        Complex.eulerDeriv_eq_fderiv_apply]
    have hmem : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hsp := hslice.norm_deriv_le hmem
    rw [heq_deriv, norm_mul, norm_inv, Complex.norm_of_nonneg hr_pos.le] at hsp
    have hgr : g (‖z‖ : ℂ) = f z := by simp [g, hval]
    rw [hgr] at hsp
    have hmul := mul_le_mul_of_nonneg_left hsp hr_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_div_assoc'] at hmul
    exact hmul

end DegreeSliceBounds

/-! ### Section 5: 1D Specializations and the Multidimensional Bohr Extremal Function -/

section DimensionOneAndExtremal

/-- The paper's extremal Möbius test map
$f_a(z) = \frac{a - (z_1 + \dots + z_n)}{1 - a(z_1 + \dots + z_n)}$. -/
noncomputable def multidimBohrExtremal (n : ℕ) (a : ℝ) (z : Fin n → ℂ) : ℂ :=
  Complex.bohrExtremal a (∑ i : Fin n, z i)

/-- Definitional expansion of `multidimBohrExtremal`. -/
theorem multidimBohrExtremal_def (n : ℕ) (a : ℝ) (z : Fin n → ℂ) :
    multidimBohrExtremal n a z =
      ((a : ℂ) - ∑ i : Fin n, z i) / (1 - (a : ℂ) * ∑ i : Fin n, z i) := by
  rw [multidimBohrExtremal, Complex.bohrExtremal_apply]

/-- Evaluation lemma for `multidimBohrExtremal`. -/
@[simp, grind =]
theorem multidimBohrExtremal_apply (n : ℕ) (a : ℝ) (z : Fin n → ℂ) :
    multidimBohrExtremal n a z = Complex.bohrExtremal a (∑ i : Fin n, z i) := by
  rw [multidimBohrExtremal]

/-- Characterization of `Complex.IsPolydiscSchur 1` in terms of `Complex.IsDiskSchur`. -/
theorem isPolydiscSchur_finOne_iff {f : (Fin 1 → ℂ) → ℂ} :
    Complex.IsPolydiscSchur 1 f ↔ Complex.IsDiskSchur (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) := by
  let emb : ℂ → Fin 1 → ℂ := fun ζ _ ↦ ζ
  let prj : (Fin 1 → ℂ) → ℂ := fun z ↦ z 0
  have hemb_diff : Differentiable ℂ emb :=
    differentiable_pi.mpr fun _ ↦ differentiable_id
  have hprj_diff : Differentiable ℂ prj := differentiable_apply 0
  have hmem : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) 1 ↔ emb ζ ∈ ball (0 : Fin 1 → ℂ) 1 := fun ζ ↦ by
    simp [pi_norm_const, emb]
  constructor
  · intro hf
    refine Complex.isDiskSchur_iff.mpr ⟨?_, fun ζ hζ ↦ hf.norm_le_one ((hmem ζ).mp hζ)⟩
    exact hf.differentiableOn.comp hemb_diff.differentiableOn fun ζ hζ ↦ (hmem ζ).mp hζ
  · intro hg
    refine Complex.isPolydiscSchur_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
    · have hcomp : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0)) (ball 0 1) :=
        hg.differentiableOn.comp hprj_diff.differentiableOn fun z hz ↦
          mem_ball_zero_iff.mpr ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz))
      refine hcomp.congr fun z _ ↦ ?_
      congr 1; ext i; fin_cases i; rfl
    · have h0 : z 0 ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz))
      have hz_eq : z = emb (z 0) := by ext i; fin_cases i; rfl
      rw [hz_eq]
      exact hg.norm_le_one h0

/-- For `a ∈ [0, 1)`, `multidimBohrExtremal 1 a` belongs to `Complex.IsPolydiscStrictSchur 1`. -/
theorem isPolydiscStrictSchur_multidimBohrExtremal_finOne {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    Complex.IsPolydiscStrictSchur 1 (multidimBohrExtremal 1 a) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have h1d := Complex.isUnitDiscSelfMap_bohrExtremal ha_abs
  have hprj_diff : Differentiable ℂ (fun z : Fin 1 → ℂ ↦ ∑ i : Fin 1, z i) :=
    Differentiable.fun_sum fun i _ ↦ differentiable_apply i
  refine Complex.isPolydiscStrictSchur_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
  · have hcomp : DifferentiableOn ℂ (multidimBohrExtremal 1 a) (ball 0 1) :=
      h1d.differentiableOn.comp hprj_diff.differentiableOn fun z hz ↦ by
        rw [Fin.sum_univ_one, mem_ball_zero_iff]
        exact (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
    exact hcomp
  · rw [multidimBohrExtremal_apply, Fin.sum_univ_one]
    exact h1d.norm_lt_one (mem_ball_zero_iff.mpr
      ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)))

/-- Identification of 1D Cauchy--Taylor coefficients with `Complex.taylorCoeffAtZero`. -/
theorem holomorphicTaylorCoeff_finOne {f : (Fin 1 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : Fin 1 → ℂ) 1)) (k : ℕ) :
    Complex.holomorphicTaylorCoeff f 0 (fun _ ↦ k) =
      Complex.taylorCoeffAtZero (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) k := by
  let g : ℂ → ℂ := fun ζ ↦ f (fun _ ↦ ζ)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    hf.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun ζ hζ ↦ by simpa [mem_ball_zero_iff, pi_norm_const] using hζ
  let e : ℕ ≃ MultiIndex 1 :=
    { toFun m _ := m
      invFun α := α 0
      left_inv _ := rfl
      right_inv α := by ext i; fin_cases i; rfl }
  have hsum : ∀ ζ ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ Complex.holomorphicTaylorCoeff f 0 (fun _ ↦ m) * ζ ^ m) (g ζ) := by
    intro ζ hζ
    have hζ1 : (fun _ : Fin 1 ↦ ζ) ∈ ball (0 : Fin 1 → ℂ) 1 := by
      simpa [mem_ball_zero_iff, pi_norm_const] using hζ
    have hs := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_ball (isCompleteReinhardt_unitPolydisc 1) hf hζ1
    refine ((e.hasSum_iff (f := fun α : MultiIndex 1 ↦
      (∏ j : Fin 1, (fun _ : Fin 1 ↦ ζ) j ^ α j) •
        Complex.holomorphicTaylorCoeff f 0 α)).mpr hs).congr_fun fun m ↦ ?_
    simp [e, smul_eq_mul, mul_comm]
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun m ↦ Complex.holomorphicTaylorCoeff f 0 (fun _ ↦ m))
  have hp : HasFPowerSeriesAt g p 0 := hasFPowerSeriesAt_iff.mpr <| by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
    rw [zero_add]
    exact (hsum ζ hζ).congr_fun fun m ↦ by simp [p, mul_comm]
  have hser :=
    (hg_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasFPowerSeriesAt
  have heq := hser.eq_formalMultilinearSeries hp
  have hc := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k) heq
  have htc : Complex.taylorCoeffAtZero g k = Complex.holomorphicTaylorCoeff f 0 (fun _ ↦ k) := by
    simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using hc
  exact htc.symm

/-- For `n = 1`, `bohrSum f z` equals `Complex.bohrMajorant (fun ζ ↦ f (fun _ ↦ ζ)) ‖z 0‖`. -/
theorem bohrSum_finOne {f : (Fin 1 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (z : Fin 1 → ℂ) :
    bohrSum f z = Complex.bohrMajorant (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) ‖z 0‖ := by
  rw [bohrSum_def, Complex.bohrMajorant_def]
  refine tsum_congr fun k ↦ ?_
  have hdeg : Complex.degreeEqFinset 1 k = {fun _ ↦ k} := by
    ext α
    rw [Complex.mem_degreeEqFinset_iff, Finset.mem_singleton, MultiIndex.degree_def,
      Fin.sum_univ_one]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
  rw [hdeg, Finset.sum_singleton, Fin.prod_univ_one, holomorphicTaylorCoeff_finOne hf k]

/-- For `n = 1`, `Complex.eulerDeriv f z = z 0 * deriv (fun ζ ↦ f (fun _ ↦ ζ)) (z 0)` on
`Metric.ball 0 1`. -/
theorem eulerDeriv_finOne {f : (Fin 1 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : Fin 1 → ℂ} (hz : z ∈ ball (0 : Fin 1 → ℂ) 1) :
    Complex.eulerDeriv f z = z 0 * deriv (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) (z 0) := by
  let emb : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have hz_eq : emb (z 0) = z := by ext i; fin_cases i; rfl
  have hdiff_f : DifferentiableAt ℂ f (emb (z 0)) :=
    hz_eq.symm ▸ hf.differentiableAt (isOpen_ball.mem_nhds hz)
  have hemb : HasDerivAt (fun ζ : ℂ ↦ emb ζ) (fun _ ↦ 1) (z 0) := emb.hasFDerivAt.hasDerivAt
  have hg : HasDerivAt (fun ζ : ℂ ↦ f (emb ζ)) (fderiv ℂ f z (fun _ ↦ 1)) (z 0) := by
    have hcomp := hdiff_f.hasFDerivAt.comp_hasDerivAt (z 0) hemb
    simpa only [Function.comp_def, hz_eq] using hcomp
  have hdeq : deriv (fun ζ : ℂ ↦ f (emb ζ)) (z 0) =
      deriv (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) (z 0) := by
    congr 1
  calc Complex.eulerDeriv f z
      = fderiv ℂ f z z := Complex.eulerDeriv_eq_fderiv_apply f z
    _ = fderiv ℂ f z (z 0 • fun _ ↦ 1) := by congr 1; ext i; fin_cases i; simp
    _ = z 0 * fderiv ℂ f z (fun _ ↦ 1) := by rw [map_smul, smul_eq_mul]
    _ = z 0 * deriv (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) (z 0) := by rw [← hdeq, hg.deriv]

/-- For `n = 1`, `areaBohrSum f t z` matches `Complex.bohrMajorant` and `Complex.discSubdiskArea`
on `Metric.ball 0 1`. -/
theorem areaBohrSum_finOne {f : (Fin 1 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : Fin 1 → ℂ} (hz : z ∈ ball (0 : Fin 1 → ℂ) 1) (t : ℝ) :
    areaBohrSum f t z =
      t * Complex.bohrMajorant (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) ‖z 0‖ +
        (1 - t) * (Complex.discSubdiskArea (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) ‖z 0‖ / Real.pi) := by
  let g : ℂ → ℂ := fun ζ ↦ f (fun _ ↦ ζ)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    hf.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun ζ hζ ↦ by simpa [mem_ball_zero_iff, pi_norm_const] using hζ
  have hz0_lt : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
  rw [areaBohrSum_def, bohrSum_finOne hf z,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ hg_diff (norm_nonneg _) hz0_lt]
  congr 2
  refine tsum_congr fun k ↦ ?_
  have hdeg : Complex.degreeEqFinset 1 (k + 1) = {fun _ ↦ k + 1} := by
    ext α
    rw [Complex.mem_degreeEqFinset_iff, Finset.mem_singleton, MultiIndex.degree_def,
      Fin.sum_univ_one]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
  rw [hdeg, Finset.sum_singleton, Fin.prod_univ_one, holomorphicTaylorCoeff_finOne hf (k + 1)]
  dsimp only [g]
  push_cast
  ring

end DimensionOneAndExtremal

end Papers.arxiv_2601_06630
