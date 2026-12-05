module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Numerical Designs for Heavy-Tailed Ball-Codifference Screening

Lean 4 formalization of the Toeplitz Gaussian, AR(1), and sub-Gaussian symmetric $\alpha$-stable
simulation design models and the screening target size $d_1 = \lfloor n / \log n \rfloor$ from
Section 5 of Mohsen Rezapour and Vahed Maroufy, *Ball-Codifference Screening for Heavy-Tailed
Predictors* (`arXiv:2607.20821v1`), under `namespace Papers.arxiv_2607_20821`.

In `TauCeti.Probability.stableMeasure`, scalar stable laws follow Nolan's `S₀` parameterization,
so a nonnegative (`S₁`-location zero) positive-stable mixing variable `S` of shape `α / 2 ∈ (0, 1)`
and scale `s₀` uses the `S₀`-location shift `posStableLocation α s₀ = s₀ * tan (π * (α / 2) / 2)`.

## Main declarations

* `Papers.arxiv_2607_20821.toeplitzCov`,
  `Papers.arxiv_2607_20821.toeplitzCov_eq_matrix_toeplitz`,
  `Papers.arxiv_2607_20821.isToeplitz_toeplitzCov`,
  `Papers.arxiv_2607_20821.isHermitian_toeplitzCov`,
  `Papers.arxiv_2607_20821.posSemidef_toeplitzCov`,
  `Papers.arxiv_2607_20821.posDef_toeplitzCov`: Toeplitz covariance matrix $\Sigma_{jk} =
  \rho^{|j-k|}$ (`Matrix.toeplitz` bridge, `PosSemidef` for $|\rho| \le 1$, `PosDef` for
  $|\rho| < 1$).
* `Papers.arxiv_2607_20821.arOneMatrix`,
  `Papers.arxiv_2607_20821.arOneMatrix_mul_transpose_eq_toeplitzCov`,
  `Papers.arxiv_2607_20821.arOneGaussianMap`,
  `Papers.arxiv_2607_20821.hasLaw_arOneGaussianMap`: lower Cholesky factorization and AR(1)
  Gaussian design law.
* `Papers.arxiv_2607_20821.posStableLocation`,
  `Papers.arxiv_2607_20821.ae_nonneg_of_hasLaw_posStableMeasure`,
  `Papers.arxiv_2607_20821.charFun_subGaussianStable`,
  `Papers.arxiv_2607_20821.charFun_subGaussianStable_normalized`: nonnegative positive-stable
  mixing variables and characteristic functions of sub-Gaussian stable scale mixtures $\sqrt{S} G$.
* `Papers.arxiv_2607_20821.screeningTargetSize`,
  `Papers.arxiv_2607_20821.screeningTargetSize_pos`,
  `Papers.arxiv_2607_20821.screeningTargetSize_le_div`: target size $\lfloor n / \log n \rfloor$.

## Source correspondence

* `ball_codifference.tex`: Section 5:
  Toeplitz covariance, AR(1) Gaussian design, sub-Gaussian stable mixture, and $d_1$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_20821

/-! ### Section 5 numerical study models -/

section NumericalModels

/-- The `p × p` Toeplitz covariance matrix `Σ_{jk} = ρ^{|j - k|}` (with `0^0 = 1`). -/
def toeplitzCov (ρ : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (j k : Fin p) ↦ ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ))

theorem toeplitzCov_def (ρ : ℝ) (p : ℕ) :
    toeplitzCov ρ p = Matrix.of fun (j k : Fin p) ↦ ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ)) := rfl

@[simp] theorem toeplitzCov_apply (ρ : ℝ) (p : ℕ) (j k : Fin p) :
    toeplitzCov ρ p j k = ρ ^ Int.natAbs ((j : ℤ) - (k : ℤ)) := rfl

/-- Every diagonal entry of `toeplitzCov ρ p` equals `1`. -/
theorem toeplitzCov_diag (ρ : ℝ) (p : ℕ) (j : Fin p) : toeplitzCov ρ p j j = 1 := by simp

@[simp] theorem toeplitzCov_zero (p : ℕ) : toeplitzCov 0 p = (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp
  · have hpos : Int.natAbs ((j : ℤ) - (k : ℤ)) ≠ 0 := fun h0 ↦ hjk (Fin.ext (by omega))
    simp [hjk, zero_pow hpos]

/-- `toeplitzCov ρ p` is symmetric (Hermitian). -/
theorem isHermitian_toeplitzCov (ρ : ℝ) (p : ℕ) : (toeplitzCov ρ p).IsHermitian := by
  ext j k; simp [show Int.natAbs ((k : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (k : ℤ)) by omega]

/-- Bridge between `toeplitzCov ρ p` and PaperLib's canonical `Matrix.toeplitz`. -/
theorem toeplitzCov_eq_matrix_toeplitz (ρ : ℝ) (p : ℕ) :
    toeplitzCov ρ p = Matrix.toeplitz p (fun k : ℤ ↦ ρ ^ k.natAbs) := by
  ext j k
  rw [toeplitzCov_apply, Matrix.toeplitz_apply]
  congr 1; omega

/-- `toeplitzCov ρ p` is a Toeplitz matrix in the sense of `Matrix.IsToeplitz`. -/
theorem isToeplitz_toeplitzCov (ρ : ℝ) (p : ℕ) : (toeplitzCov ρ p).IsToeplitz := by
  rw [toeplitzCov_eq_matrix_toeplitz]
  exact Matrix.isToeplitz_toeplitz p _

/-- Lower-triangular AR(1) Cholesky factor `L` with `L * Lᵀ = toeplitzCov ρ p`. -/
def arOneMatrix (ρ : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (j m : Fin p) ↦
    if (j : ℕ) < (m : ℕ) then 0
    else if (m : ℕ) = 0 then ρ ^ (j : ℕ)
    else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((j : ℕ) - (m : ℕ))

@[simp] theorem arOneMatrix_apply (ρ : ℝ) (p : ℕ) (j m : Fin p) :
    arOneMatrix ρ p j m =
      if (j : ℕ) < (m : ℕ) then 0
      else if (m : ℕ) = 0 then ρ ^ (j : ℕ)
      else Real.sqrt (1 - ρ ^ 2) * ρ ^ ((j : ℕ) - (m : ℕ)) := rfl

private lemma arOneMatrix_mul_transpose_entry_of_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {p : ℕ}
    {j k : Fin p} (hjk : (j : ℕ) ≤ (k : ℕ)) :
    (arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ) j k = ρ ^ ((k : ℕ) - (j : ℕ)) := by
  have hsq1 : ρ ^ 2 ≤ 1 := by simpa [sq_abs] using show |ρ| ^ 2 ≤ 1 by nlinarith [abs_nonneg ρ]
  have hsqrt : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
    Real.mul_self_sqrt (sub_nonneg.2 hsq1)
  rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (p := fun m : Fin p ↦ m.1 ≤ j.1)
    (fun m _ hne ↦ by by_contra hm; exact hne (by simp [lt_of_not_ge hm]))]
  have hsum_sub : ∑ m ∈ Finset.univ.filter (fun m : Fin p ↦ m.1 ≤ j.1),
      arOneMatrix ρ p j m * (arOneMatrix ρ p)ᵀ m k =
      ∑ m : Fin (j.1 + 1), arOneMatrix ρ p j ⟨m.1, lt_of_le_of_lt (Nat.lt_succ_iff.1 m.2) j.2⟩ *
        arOneMatrix ρ p k ⟨m.1, lt_of_le_of_lt (Nat.lt_succ_iff.1 m.2) (hjk.trans_lt k.2)⟩ := by
    refine Finset.sum_bij (fun m hm ↦ ⟨m.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hm).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun m _ ↦ ⟨⟨m.1, lt_of_le_of_lt (Nat.lt_succ_iff.1 m.2) j.2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 m.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_sub, Fin.sum_univ_succ]
  have h0 : arOneMatrix ρ p j ⟨0, j.pos⟩ * arOneMatrix ρ p k ⟨0, k.pos⟩ = ρ ^ (j.1 + k.1) := by
    simp [pow_add]
  have hdiff : ∀ m : Fin j.1,
      arOneMatrix ρ p j ⟨(m.succ : ℕ), by omega⟩ * arOneMatrix ρ p k ⟨(m.succ : ℕ), by omega⟩ =
        ρ ^ (j.1 + k.1 - 2 * (m.1 + 1)) - ρ ^ (j.1 + k.1 - 2 * m.1) := fun m ↦ by
    have hm1 : ¬ j.1 < m.1 + 1 := by omega
    have hm2 : ¬ k.1 < m.1 + 1 := by omega
    have hm0 : m.1 + 1 ≠ 0 := by omega
    simp only [Fin.val_succ, arOneMatrix_apply, hm1, hm2, hm0, ↓reduceIte]
    calc Real.sqrt (1 - ρ ^ 2) * ρ ^ (j.1 - (m.1 + 1)) *
          (Real.sqrt (1 - ρ ^ 2) * ρ ^ (k.1 - (m.1 + 1))) =
          (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) *
            (ρ ^ (j.1 - (m.1 + 1)) * ρ ^ (k.1 - (m.1 + 1))) := by ring
      _ = (1 - ρ ^ 2) * ρ ^ (j.1 + k.1 - 2 * (m.1 + 1)) := by
        rw [hsqrt, ← pow_add]; congr 2; omega
      _ = ρ ^ (j.1 + k.1 - 2 * (m.1 + 1)) - ρ ^ (j.1 + k.1 - 2 * (m.1 + 1) + 2) := by
        rw [pow_add]; ring
      _ = ρ ^ (j.1 + k.1 - 2 * (m.1 + 1)) - ρ ^ (j.1 + k.1 - 2 * m.1) := by congr 2; omega
  have hgen : ∀ r : ℕ, r ≤ j.1 →
      ∑ m : Fin r, (ρ ^ (j.1 + k.1 - 2 * (m.1 + 1)) - ρ ^ (j.1 + k.1 - 2 * m.1)) =
        ρ ^ (j.1 + k.1 - 2 * r) - ρ ^ (j.1 + k.1) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hr)]; ring
  have htel : ∑ m : Fin j.1,
      arOneMatrix ρ p j ⟨(m.succ : ℕ), by omega⟩ * arOneMatrix ρ p k ⟨(m.succ : ℕ), by omega⟩ =
      ρ ^ (k.1 - j.1) - ρ ^ (j.1 + k.1) := by
    rw [Finset.sum_congr rfl fun m _ ↦ hdiff m, hgen j.1 le_rfl,
      show j.1 + k.1 - 2 * j.1 = k.1 - j.1 by omega]
  change (arOneMatrix ρ p j ⟨0, j.pos⟩ * arOneMatrix ρ p k ⟨0, k.pos⟩) +
      ∑ m : Fin j.1, arOneMatrix ρ p j ⟨(m.succ : ℕ), by omega⟩ *
        arOneMatrix ρ p k ⟨(m.succ : ℕ), by omega⟩ = _
  rw [h0, htel]; ring

/-- The AR(1) factor satisfies `L * Lᵀ = toeplitzCov ρ p` whenever `|ρ| ≤ 1`. -/
theorem arOneMatrix_mul_transpose_eq_toeplitzCov {ρ : ℝ} (hρ : |ρ| ≤ 1) (p : ℕ) :
    arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ = toeplitzCov ρ p := by
  ext j k
  rcases le_total (j : ℕ) (k : ℕ) with hjk | hkj
  · rw [arOneMatrix_mul_transpose_entry_of_le hρ hjk, toeplitzCov_apply]; congr 1; omega
  · have hsym : (arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ) j k =
        (arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ) k j := by
      calc (arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ) j k
          = ((arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ)ᵀ) k j := rfl
        _ = (arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ) k j := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsym, arOneMatrix_mul_transpose_entry_of_le hρ hkj, toeplitzCov_apply]; congr 1; omega

/-- The Toeplitz covariance matrix `toeplitzCov ρ p` is positive semidefinite for `|ρ| ≤ 1`. -/
theorem posSemidef_toeplitzCov {ρ : ℝ} (hρ : |ρ| ≤ 1) (p : ℕ) :
    (toeplitzCov ρ p).PosSemidef := by
  rw [← arOneMatrix_mul_transpose_eq_toeplitzCov hρ p]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)).mul_mul_conjTranspose_same (arOneMatrix ρ p)

/-- The Toeplitz covariance matrix `toeplitzCov ρ p` is positive definite for `|ρ| < 1`. -/
theorem posDef_toeplitzCov {ρ : ℝ} (hρ : |ρ| < 1) (p : ℕ) : (toeplitzCov ρ p).PosDef := by
  refine ⟨isHermitian_toeplitzCov ρ p, fun x hx ↦ ?_⟩
  rw [← arOneMatrix_mul_transpose_eq_toeplitzCov hρ.le p]
  have h1 : x.sum (fun i xi ↦ x.sum fun j xj ↦
      star xi * (arOneMatrix ρ p * (arOneMatrix ρ p)ᵀ) i j * xj) =
      ∑ m : Fin p, (∑ i ∈ x.support, arOneMatrix ρ p i m * x i) ^ 2 := by
    simp_rw [Finsupp.sum, Matrix.mul_apply, Matrix.transpose_apply, star_trivial, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul (i : Fin p) :
        ∑ b ∈ x.support, x i * (arOneMatrix ρ p i m * arOneMatrix ρ p b m) * x b =
          (arOneMatrix ρ p i m * x i) * ∑ b ∈ x.support, arOneMatrix ρ p b m * x b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hmul i, ← Finset.sum_mul, ← sq]
  rw [h1]
  have hsupp : x.support.Nonempty := Finsupp.support_nonempty_iff.2 hx
  let m₀ : Fin p := x.support.max' hsupp
  have hm₀mem : m₀ ∈ x.support := Finset.max'_mem x.support hsupp
  have hm₀ne : x m₀ ≠ 0 := Finsupp.mem_support_iff.1 hm₀mem
  have hdiag : arOneMatrix ρ p m₀ m₀ ≠ 0 := by
    rw [arOneMatrix_apply, ite_eq_right (lt_irrefl _)]
    split_ifs with hm0
    · simp [hm0]
    · have h1ρ : 0 < 1 - ρ ^ 2 := by
        simpa [sq_abs] using sub_pos.2 (show |ρ| ^ 2 < 1 by nlinarith [abs_nonneg ρ])
      simpa using (Real.sqrt_pos.2 h1ρ).ne'
  have hterm : ∑ i ∈ x.support, arOneMatrix ρ p i m₀ * x i = arOneMatrix ρ p m₀ m₀ * x m₀ :=
    Finset.sum_eq_single_of_mem m₀ hm₀mem fun i hi hne ↦ by
      have hlt : i.1 < m₀.1 := lt_of_le_of_ne (Finset.le_max' x.support i hi) (Fin.val_ne_of_ne hne)
      rw [arOneMatrix_apply, ite_eq_left hlt, zero_mul]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨m₀, Finset.mem_univ m₀, by rw [hterm]; exact sq_pos_of_ne_zero (mul_ne_zero hdiag hm₀ne)⟩

/-- The AR(1) Gaussian design map sending innovations `ε : Fin p → ℝ` to
`Z₀ = ε₀`, `Z_{k+1} = ρ Z_k + √(1 - ρ²) ε_{k+1}` in `EuclideanSpace ℝ (Fin p)`. -/
def arOneGaussianMap (ρ : ℝ) (p : ℕ) (ε : Fin p → ℝ) : EuclideanSpace ℝ (Fin p) :=
  (arOneMatrix ρ p).toEuclideanLin (WithLp.toLp 2 ε)

theorem arOneGaussianMap_def (ρ : ℝ) (p : ℕ) (ε : Fin p → ℝ) :
    arOneGaussianMap ρ p ε = (arOneMatrix ρ p).toEuclideanLin (WithLp.toLp 2 ε) := rfl

/-- Initial coordinate identity `Z₀ = ε₀` of `arOneGaussianMap`. -/
theorem arOneGaussianMap_zero (ρ : ℝ) {p : ℕ} (hp : 0 < p) (ε : Fin p → ℝ) :
    arOneGaussianMap ρ p ε ⟨0, hp⟩ = ε ⟨0, hp⟩ := by
  rw [arOneGaussianMap_def]
  have heval : ((arOneMatrix ρ p).toEuclideanLin (WithLp.toLp 2 ε)) ⟨0, hp⟩ =
      ((arOneMatrix ρ p) *ᵥ ε) ⟨0, hp⟩ := by
    simpa only [Matrix.toLin'_apply] using congrFun
      (Matrix.ofLp_toLpLin (p := 2) (q := 2) (arOneMatrix ρ p) (WithLp.toLp 2 ε)) ⟨0, hp⟩
  rw [heval, Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem ⟨0, hp⟩ (Finset.mem_univ _)]
  · simp
  · intro m _ hm
    have hmpos : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)
    simp [hmpos]

/-- AR(1) recurrence `Z_{k+1} = ρ Z_k + √(1 - ρ²) ε_{k+1}` of `arOneGaussianMap`. -/
theorem arOneGaussianMap_succ (ρ : ℝ) {p : ℕ} {k : ℕ} (hk : k + 1 < p) (ε : Fin p → ℝ) :
    arOneGaussianMap ρ p ε ⟨k + 1, hk⟩ =
      ρ * arOneGaussianMap ρ p ε ⟨k, Nat.lt_of_succ_lt hk⟩ +
        Real.sqrt (1 - ρ ^ 2) * ε ⟨k + 1, hk⟩ := by
  rw [arOneGaussianMap_def]
  have heval (idx : Fin p) : ((arOneMatrix ρ p).toEuclideanLin (WithLp.toLp 2 ε)) idx =
      ((arOneMatrix ρ p) *ᵥ ε) idx := by
    simpa only [Matrix.toLin'_apply] using congrFun
      (Matrix.ofLp_toLpLin (p := 2) (q := 2) (arOneMatrix ρ p) (WithLp.toLp 2 ε)) idx
  rw [heval, heval]; simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k + 1, hk⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k + 1, hk⟩)]
  have hdiag1 : arOneMatrix ρ p ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = Real.sqrt (1 - ρ ^ 2) := by simp
  have hdiag0 : arOneMatrix ρ p ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = 0 := by simp
  rw [hdiag1, hdiag0, zero_mul, zero_add, Finset.mul_sum, add_comm]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hne : m.1 ≠ k + 1 := fun heq ↦ (Finset.mem_erase.1 hm).1 (Fin.ext heq)
  rcases lt_trichotomy m.1 (k + 1) with hlt | heq | hgt
  · have h1 : ¬ k + 1 < m.1 := by omega
    have h2 : ¬ k < m.1 := by omega
    simp only [arOneMatrix_apply, h1, h2, ↓reduceIte]
    split_ifs with hm0
    · rw [pow_succ']; ring
    · rw [show k + 1 - m.1 = (k - m.1) + 1 by omega, pow_succ']; ring
  · exact absurd heq hne
  · simp [hgt, Nat.lt_of_succ_lt hgt]

/-- Under i.i.d. standard Gaussian innovations, `arOneGaussianMap ρ p` has law
`multivariateGaussian 0 (toeplitzCov ρ p)` for `|ρ| ≤ 1`. -/
theorem hasLaw_arOneGaussianMap {ρ : ℝ} (hρ : |ρ| ≤ 1) (p : ℕ) :
    HasLaw (arOneGaussianMap ρ p) (multivariateGaussian 0 (toeplitzCov ρ p))
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  have heq : arOneGaussianMap ρ p =
      (fun x : EuclideanSpace ℝ (Fin p) ↦ (arOneMatrix ρ p).toEuclideanLin x + 0) ∘
        WithLp.toLp 2 := by funext ε; simp [arOneGaussianMap_def]
  have hmeas : Measurable (arOneGaussianMap ρ p) := by rw [heq]; fun_prop
  refine ⟨hmeas.aemeasurable, ?_⟩
  have h0 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin p))
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at h0
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), ← h0,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
      (arOneMatrix ρ p) 0,
    Matrix.mul_one, arOneMatrix_mul_transpose_eq_toeplitzCov hρ p, map_zero, zero_add]

/-- Any i.i.d. standard Gaussian sequence `ε : Fin p → Ω → ℝ` maps under `arOneGaussianMap`
to a `multivariateGaussian 0 (toeplitzCov ρ p)` random vector for `|ρ| ≤ 1`. -/
theorem hasLaw_arOneGaussianMap_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {ε : Fin p → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    HasLaw (fun ω ↦ arOneGaussianMap ρ p (fun i ↦ ε i ω))
      (multivariateGaussian 0 (toeplitzCov ρ p)) P :=
  (hasLaw_arOneGaussianMap hρ p).fun_comp (hind.hasLaw_pi hlaw)

/-- Nolan's `S₀` location shift `s₀ * tan (π * (α / 2) / 2)` making a totally right-skewed
`(α / 2)`-stable law nonnegative (`S₁`-location `0`). -/
def posStableLocation (α : ℝ) (s₀ : ℝ≥0) : ℝ :=
  (s₀ : ℝ) * Real.tan (Real.pi * (α / 2) / 2)

theorem posStableLocation_def (α : ℝ) (s₀ : ℝ≥0) :
    posStableLocation α s₀ = (s₀ : ℝ) * Real.tan (Real.pi * (α / 2) / 2) := rfl

@[simp] theorem stableS1Location_posStableLocation {α : ℝ} (hα : α ∈ Ioo 0 2) (s₀ : ℝ≥0) :
    TauCeti.Probability.stableS1Location (α / 2) 1 s₀ (posStableLocation α s₀) = 0 := by
  have hne : α / 2 ≠ 1 := by linarith [hα.2]
  rw [TauCeti.Probability.stableS1Location_of_ne_one hne 1 (posStableLocation α s₀),
    posStableLocation_def]; ring

private lemma ae_nonneg_posStableMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) (s₀ : ℝ≥0) :
    ∀ᵐ x ∂TauCeti.Probability.stableMeasure (α / 2) 1 s₀ (posStableLocation α s₀), 0 ≤ x := by
  have hγ : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hγ2 : α / 2 ∈ Ioc (0 : ℝ) 2 := ⟨hγ.1, by linarith [hγ.2]⟩
  rcases eq_zero_or_pos s₀ with rfl | hs₀
  · have hzero : posStableLocation α 0 = 0 := by simp [posStableLocation_def]
    rw [hzero, TauCeti.Probability.stableMeasure_zero_scale hγ2 (by simp) 0]; simp
  · have hsupp : (TauCeti.Probability.stableMeasure (α / 2) 1 s₀
        (posStableLocation α s₀)).support = Set.Ici 0 := by
      simpa [stableS1Location_posStableLocation hα s₀] using
        TauCeti.Probability.support_stableMeasure_one_of_lt_one hγ hs₀ (posStableLocation α s₀)
    filter_upwards [Measure.support_mem_ae] with x hx
    simpa [hsupp] using hx

/-- A positive-stable mixing variable distributed as `stableMeasure (α / 2) 1 s₀
(posStableLocation α s₀)` is almost surely nonnegative. -/
theorem ae_nonneg_of_hasLaw_posStableMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioo 0 2) {s₀ : ℝ≥0}
    (hS : HasLaw S (TauCeti.Probability.stableMeasure (α / 2) 1 s₀ (posStableLocation α s₀)) P) :
    ∀ᵐ ω ∂P, 0 ≤ S ω :=
  ae_of_ae_map hS.aemeasurable (hS.map_eq ▸ ae_nonneg_posStableMeasure hα s₀)

/-- Characteristic function of the sub-Gaussian stable scale mixture `Z = √S • G` where
`S ~ stableMeasure (α / 2) 1 s₀ (posStableLocation α s₀)` is independent of `G ~ N_p(0, cov)`. -/
theorem charFun_subGaussianStable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2) {s₀ : ℝ≥0}
    {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.PosSemidef) {S : Ω → ℝ}
    {G : Ω → EuclideanSpace ℝ (Fin p)} (hSG : IndepFun S G P)
    (hS : HasLaw S (TauCeti.Probability.stableMeasure (α / 2) 1 s₀ (posStableLocation α s₀)) P)
    (hG : HasLaw G (multivariateGaussian 0 cov) P) (t : EuclideanSpace ℝ (Fin p)) :
    charFun (P.map fun ω ↦ Real.sqrt (S ω) • G ω) t =
      Complex.exp (-((((s₀ : ℝ) * (t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2)) ^ (α / 2) /
        Real.cos (Real.pi * α / 4) : ℝ) : ℂ)) := by
  let μS := TauCeti.Probability.stableMeasure (α / 2) 1 s₀ (posStableLocation α s₀)
  have hγ : α / 2 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hγ2 : α / 2 ∈ Ioc (0 : ℝ) 2 := ⟨hγ.1, hγ.2.le⟩
  have hμS_prob : IsProbabilityMeasure μS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hγ2 (by simp) s₀ _
  have hSG_law : P.map (fun ω ↦ (S ω, G ω)) = μS.prod (multivariateGaussian 0 cov) := by
    rw [hSG.map_prod_eq_prod_map_map hS.aemeasurable hG.aemeasurable, hS.map_eq, hG.map_eq]
  have hZ_meas : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ Real.sqrt q.1 • q.2 :=
    (Real.continuous_sqrt.comp continuous_fst).measurable.smul measurable_snd
  have hZ_ae : AEMeasurable (fun ω ↦ Real.sqrt (S ω) • G ω) P :=
    hZ_meas.comp_aemeasurable (hS.aemeasurable.prodMk hG.aemeasurable)
  have hcf_prod : charFun (P.map fun ω ↦ Real.sqrt (S ω) • G ω) t =
      ∫ q : ℝ × EuclideanSpace ℝ (Fin p),
        Complex.exp ((⟪Real.sqrt q.1 • q.2, t⟫ : ℝ) * Complex.I)
          ∂(μS.prod (multivariateGaussian 0 cov)) := by
    rw [charFun_apply, integral_map hZ_ae (by fun_prop), ← hSG_law,
      integral_map (hS.aemeasurable.prodMk hG.aemeasurable) (by fun_prop)]
  have hint_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
      Complex.exp ((⟪Real.sqrt q.1 • q.2, t⟫ : ℝ) * Complex.I))
      (μS.prod (multivariateGaussian 0 cov)) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q ↦ by
      simp [Complex.norm_exp_ofReal_mul_I])
  rw [hcf_prod, integral_prod _ hint_prod]
  have hinner (s : ℝ) :
      ∫ g : EuclideanSpace ℝ (Fin p),
          Complex.exp ((⟪Real.sqrt s • g, t⟫ : ℝ) * Complex.I) ∂multivariateGaussian 0 cov =
        Complex.exp (-(((Real.sqrt s) ^ 2 * (t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2) : ℝ) : ℂ)) := by
    have hswap : (fun g : EuclideanSpace ℝ (Fin p) ↦
        Complex.exp ((⟪Real.sqrt s • g, t⟫ : ℝ) * Complex.I)) =
        fun g ↦ Complex.exp ((⟪g, Real.sqrt s • t⟫ : ℝ) * Complex.I) := by
      funext g; simp [real_inner_smul_left, real_inner_smul_right]
    rw [hswap, ← charFun_apply, charFun_multivariateGaussian hcov]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1
    have hquad : (Real.sqrt s • t).ofLp ⬝ᵥ cov *ᵥ (Real.sqrt s • t).ofLp =
        (Real.sqrt s) ^ 2 * (t.ofLp ⬝ᵥ cov *ᵥ t.ofLp) := by
      simp only [WithLp.ofLp_smul]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq]; ring
    rw [hquad]; push_cast; ring
  simp_rw [hinner]
  have hae_eq : (fun s : ℝ ↦
      Complex.exp (-(((Real.sqrt s) ^ 2 * (t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2) : ℝ) : ℂ))) =ᵐ[μS]
      fun s : ℝ ↦ ((Real.exp ((-(t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2)) * s) : ℝ) : ℂ) := by
    filter_upwards [ae_nonneg_posStableMeasure hα s₀] with s hs
    rw [Real.sq_sqrt hs, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [integral_congr_ae hae_eq, integral_complex_ofReal]
  change ((mgf id μS (-(t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2)) : ℝ) : ℂ) = _
  set r : ℝ := t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2
  have hr0 : 0 ≤ r := div_nonneg (by
    simpa [dotProduct_comm] using hcov.dotProduct_mulVec_nonneg t.ofLp) zero_le_two
  have hβ : |(1 : ℝ)| = 1 := by simp
  have hmgf := TauCeti.Probability.mgf_id_stableMeasure_eq_exp_integral hγ hβ s₀
    (posStableLocation α s₀) (t := -r) (by linarith)
  have hneg : (1 : ℝ) * ((s₀ : ℝ) * (-r)) ≤ 0 := by
    rw [one_mul]; exact mul_nonpos_of_nonneg_of_nonpos s₀.2 (neg_nonpos.2 hr0)
  have hint_levy :=
    TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
      hγ (by linarith [hα.2]) hβ (t := (s₀ : ℝ) * (-r)) hneg
  rw [hmgf, hint_levy]
  have habs : |(s₀ : ℝ) * (-r)| = (s₀ : ℝ) * r := by
    simp [abs_mul, abs_of_nonneg hr0]
  have hang : Real.pi * (α / 2) / 2 = Real.pi * α / 4 := by ring
  rw [habs, hang, posStableLocation_def]
  have hsimp : (s₀ : ℝ) * Real.tan (Real.pi * (α / 2) / 2) * (-r) +
      (-(1 * ((s₀ : ℝ) * (-r))) * Real.tan (Real.pi * α / 4) -
        ((s₀ : ℝ) * r) ^ (α / 2) / Real.cos (Real.pi * α / 4)) =
      -(((s₀ : ℝ) * r) ^ (α / 2) / Real.cos (Real.pi * α / 4)) := by
    rw [← hang]; ring
  rw [hsimp, Complex.ofReal_exp]; simp

/-- Normalized sub-Gaussian `SαS` characteristic function `exp (-(tᵀ cov t / 2) ^ (α / 2))`
when `(s₀ : ℝ) = (cos (π α / 4)) ^ (2 / α)`. -/
theorem charFun_subGaussianStable_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2) {s₀ : ℝ≥0}
    (hs₀ : (s₀ : ℝ) = (Real.cos (Real.pi * α / 4)) ^ (2 / α))
    {cov : Matrix (Fin p) (Fin p) ℝ} (hcov : cov.PosSemidef) {S : Ω → ℝ}
    {G : Ω → EuclideanSpace ℝ (Fin p)} (hSG : IndepFun S G P)
    (hS : HasLaw S (TauCeti.Probability.stableMeasure (α / 2) 1 s₀ (posStableLocation α s₀)) P)
    (hG : HasLaw G (multivariateGaussian 0 cov) P) (t : EuclideanSpace ℝ (Fin p)) :
    charFun (P.map fun ω ↦ Real.sqrt (S ω) • G ω) t =
      Complex.exp (-(((t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2) ^ (α / 2) : ℝ) : ℂ)) := by
  rw [charFun_subGaussianStable hα hcov hSG hS hG t, hs₀]
  have hcos : 0 < Real.cos (Real.pi * α / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩
  have hr : 0 ≤ t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2 :=
    div_nonneg (by simpa [dotProduct_comm] using hcov.dotProduct_mulVec_nonneg t.ofLp) zero_le_two
  have hpow : ((Real.cos (Real.pi * α / 4) ^ (2 / α) : ℝ) *
      (t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2)) ^ (α / 2) / Real.cos (Real.pi * α / 4) =
      (t.ofLp ⬝ᵥ cov *ᵥ t.ofLp / 2) ^ (α / 2) := by
    rw [Real.mul_rpow (by positivity) hr, ← Real.rpow_mul hcos.le,
      show (2 / α) * (α / 2) = 1 by field_simp [hα.1.ne'], Real.rpow_one,
      mul_div_cancel_left₀ _ hcos.ne']
  simpa using congrArg (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) hpow

/-- Screening target size `d₁ = ⌊n / log n⌋` from `\label{sec:numerical}`. -/
def screeningTargetSize (n : ℕ) : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ))

theorem screeningTargetSize_def (n : ℕ) :
    screeningTargetSize n = Nat.floor ((n : ℝ) / Real.log (n : ℝ)) := rfl

@[simp] theorem screeningTargetSize_zero : screeningTargetSize 0 = 0 := by
  simp [screeningTargetSize_def]

@[simp] theorem screeningTargetSize_one : screeningTargetSize 1 = 0 := by
  simp [screeningTargetSize_def]

/-- For `2 ≤ n`, the real cast of `screeningTargetSize n` is at most `n / log n`. -/
theorem screeningTargetSize_le_div {n : ℕ} (hn : 2 ≤ n) :
    (screeningTargetSize n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (Real.log_pos hn1).le)

/-- For `2 ≤ n`, `0 < screeningTargetSize n`. -/
theorem screeningTargetSize_pos {n : ℕ} (hn : 2 ≤ n) : 0 < screeningTargetSize n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog_lt : Real.log (n : ℝ) < (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_lt (by linarith)
  exact Nat.floor_pos.2 ((one_le_div hlog_pos).2 hlog_lt.le)

end NumericalModels

end Papers.arxiv_2607_20821
