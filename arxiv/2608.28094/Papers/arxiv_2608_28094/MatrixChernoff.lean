module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_28094.Defs
public import Papers.arxiv_2608_28094.LiebConcavity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order

/-!
# Matrix Chernoff Bounds (Tropp 2012)

This module proves **Imported Theorem 2.6 (`thm: matrix chernoff`, `main.tex:987`)**
unconditionally under standard Lean axioms, building on `LiebConcavity`
(`concaveOn_liebFun`, `integral_re_trace_exp_sum_le`):

1. **Extreme eigenvalues of real symmetric matrices**: `maxEigenvalue`, `minEigenvalue`, and
   Loewner-order characterizations (`le_smul_one_iff_maxEigenvalue_le`,
   `smul_one_le_iff_le_minEigenvalue`).
2. **Operator inequalities & Tropp's Matrix Chernoff Laplace transform bound**: operator convexity
   `exp(θ A) ≤ 1 + (e^θ - 1) A` on `0 ≤ A ≤ 1`, operator monotonicity of `log`, trace-exponential
   monotonicity, and the master MGF bound for independent real PSD random matrices.
3. **Matrix Chernoff upper and lower tail bounds** (`matrix_chernoff_upper`,
   `matrix_chernoff_lower`): for independent real PSD random matrices `0 ≤ Yᵢ ≤ R² I_k`
   and `t ∈ (0, 1)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped BigOperators ENNReal ComplexOrder MatrixOrder

namespace Papers.arxiv_2608_28094

/-! ### 1. Extreme Eigenvalues of Real Symmetric Matrices -/

/-- Largest eigenvalue `λ_max(M)` of a real Hermitian `k × k` matrix (`k > 0`). -/
noncomputable def maxEigenvalue {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian)
    (hk : 0 < k) : ℝ :=
  hM.eigenvalues₀ ⟨0, by simpa using hk⟩

/-- Smallest eigenvalue `λ_min(M)` of a real Hermitian `k × k` matrix (`k > 0`). -/
noncomputable def minEigenvalue {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian)
    (hk : 0 < k) : ℝ :=
  hM.eigenvalues₀ ⟨k - 1, by simp; omega⟩

/-- Every eigenvalue is at most `maxEigenvalue`. -/
theorem eigenvalues_le_maxEigenvalue {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) (i : Fin k) :
    hM.eigenvalues i ≤ maxEigenvalue hM hk := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  have hreidx : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := by
    have h := hM.eigenvalues_apply_equivOfCardEq (e.symm i)
    dsimp only [e] at h ⊢
    rwa [Equiv.apply_symm_apply] at h
  rw [hreidx, maxEigenvalue]
  exact hM.eigenvalues₀_antitone (Nat.zero_le _)

/-- Every eigenvalue is at least `minEigenvalue`. -/
theorem minEigenvalue_le_eigenvalues {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) (i : Fin k) :
    minEigenvalue hM hk ≤ hM.eigenvalues i := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  have hreidx : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := by
    have h := hM.eigenvalues_apply_equivOfCardEq (e.symm i)
    dsimp only [e] at h ⊢
    rwa [Equiv.apply_symm_apply] at h
  rw [hreidx, minEigenvalue]
  exact hM.eigenvalues₀_antitone (by
    change (e.symm i).val ≤ k - 1
    have := (e.symm i).isLt
    simp at this
    omega)

/-- Characterization of `u ≤ maxEigenvalue hM hk`: at least one eigenvalue is `≥ u`. -/
theorem le_maxEigenvalue_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) (u : ℝ) :
    u ≤ maxEigenvalue hM hk ↔ ∃ i : Fin k, u ≤ hM.eigenvalues i := by
  constructor
  · intro h
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
    refine ⟨e ⟨0, by simpa using hk⟩, ?_⟩
    have heq := hM.eigenvalues_apply_equivOfCardEq ⟨0, by simpa using hk⟩
    rw [heq]
    exact h
  · rintro ⟨i, hi⟩
    exact hi.trans (eigenvalues_le_maxEigenvalue hM hk i)

/-- Characterization of `minEigenvalue hM hk ≤ u`: at least one eigenvalue is `≤ u`. -/
theorem minEigenvalue_le_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) (u : ℝ) :
    minEigenvalue hM hk ≤ u ↔ ∃ i : Fin k, hM.eigenvalues i ≤ u := by
  constructor
  · intro h
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
    refine ⟨e ⟨k - 1, by simp; omega⟩, ?_⟩
    have heq := hM.eigenvalues_apply_equivOfCardEq ⟨k - 1, by simp; omega⟩
    rw [heq]
    exact h
  · rintro ⟨i, hi⟩
    exact (minEigenvalue_le_eigenvalues hM hk i).trans hi

/-- `M ≤ b • 1` iff `maxEigenvalue hM hk ≤ b`. -/
theorem le_smul_one_iff_maxEigenvalue_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) (b : ℝ) :
    M ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) ↔ maxEigenvalue hM hk ≤ b := by
  constructor
  · intro hle
    have hlow : minEigenvalue hM hk • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M :=
      (loewner_bounds_iff_eigenvalues hM (a := minEigenvalue hM hk) (b := maxEigenvalue hM hk)).mpr
        (fun i ↦ ⟨minEigenvalue_le_eigenvalues hM hk i,
          eigenvalues_le_maxEigenvalue hM hk i⟩) |>.1
    have hall := (loewner_bounds_iff_eigenvalues hM).mp ⟨hlow, hle⟩
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
    have h0 := (hall (e ⟨0, by simpa using hk⟩)).2
    have heq := hM.eigenvalues_apply_equivOfCardEq ⟨0, by simpa using hk⟩
    rwa [heq] at h0
  · intro hmax
    exact ((loewner_bounds_iff_eigenvalues hM (a := minEigenvalue hM hk) (b := b)).mpr
      (fun i ↦ ⟨minEigenvalue_le_eigenvalues hM hk i,
        (eigenvalues_le_maxEigenvalue hM hk i).trans hmax⟩)).2

/-- `a • 1 ≤ M` iff `a ≤ minEigenvalue hM hk`. -/
theorem smul_one_le_iff_le_minEigenvalue {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) (a : ℝ) :
    a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M ↔ a ≤ minEigenvalue hM hk := by
  constructor
  · intro hle
    have hhi : M ≤ maxEigenvalue hM hk • (1 : Matrix (Fin k) (Fin k) ℝ) :=
      (loewner_bounds_iff_eigenvalues hM (a := minEigenvalue hM hk) (b := maxEigenvalue hM hk)).mpr
        (fun i ↦ ⟨minEigenvalue_le_eigenvalues hM hk i,
          eigenvalues_le_maxEigenvalue hM hk i⟩) |>.2
    have hall := (loewner_bounds_iff_eigenvalues hM).mp ⟨hle, hhi⟩
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
    have hlast := (hall (e ⟨k - 1, by simp; omega⟩)).1
    have heq := hM.eigenvalues_apply_equivOfCardEq ⟨k - 1, by simp; omega⟩
    rwa [heq] at hlast
  · intro hmin
    exact ((loewner_bounds_iff_eigenvalues hM (a := a) (b := maxEigenvalue hM hk)).mpr
      (fun i ↦ ⟨hmin.trans (minEigenvalue_le_eigenvalues hM hk i),
        eigenvalues_le_maxEigenvalue hM hk i⟩)).1

/-! ### 2. Complexification and Operator Inequalities -/

section MatrixChernoffHelpers

/-- Finite sum of positive semidefinite matrices is positive semidefinite. -/
private lemma posSemidef_finset_sum {m ι R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] (s : Finset ι) {f : ι → Matrix m m R}
    (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Embedding a real matrix into a complex matrix entrywise. -/
private def ofRealMat {m : Type*} (A : Matrix m m ℝ) : Matrix m m ℂ :=
  A.map Complex.ofReal

private lemma ofRealMat_smul {m : Type*} (r : ℝ) (A : Matrix m m ℝ) :
    ofRealMat (r • A) = r • ofRealMat A := by
  ext i j; simp [ofRealMat, Complex.real_smul]

private lemma ofRealMat_one {m : Type*} [DecidableEq m] :
    ofRealMat (1 : Matrix m m ℝ) = (1 : Matrix m m ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [ofRealMat, Matrix.one_apply, h]

private lemma ofRealMat_sum {m ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℝ) :
    ofRealMat (∑ i ∈ s, f i) = ∑ i ∈ s, ofRealMat (f i) := by
  ext a b; simp [ofRealMat]

private lemma ofRealMat_isHermitian {m : Type*} {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (ofRealMat A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ofRealMat, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hA i) j)

private lemma ofRealMat_posSemidef {m : Type*} [Finite m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) : (ofRealMat A).PosSemidef := by
  have : Fintype m := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ofRealMat_isHermitian hA.1, fun z ↦ ?_⟩
  let u : m → ℝ := fun i ↦ (z i).re
  let v : m → ℝ := fun i ↦ (z i).im
  have hterm (i j : m) :
      star (z i) * (A i j : ℂ) * z j =
        ((u i * (A i j * u j) + v i * (A i j * v j) : ℝ) : ℂ) +
        ((u i * (A i j * v j) - v i * (A i j * u j) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [u, v] <;> ring
  have hsum : star z ⬝ᵥ ofRealMat A *ᵥ z =
      ((u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v : ℝ) : ℂ) := by
    have hexpand : star z ⬝ᵥ ofRealMat A *ᵥ z =
        ∑ i : m, ∑ j : m, star (z i) * (A i j : ℂ) * z j := by
      simp only [dotProduct, Matrix.mulVec, ofRealMat, Matrix.map_apply, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand]
    apply Complex.ext
    · rw [Complex.re_sum]
      calc ∑ i : m, (∑ j : m, star (z i) * (A i j : ℂ) * z j).re
          = ∑ i : m, ∑ j : m, (u i * (A i j * u j) + v i * (A i j * v j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hterm i j]
            simp
        _ = u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v := by
            simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
    · rw [Complex.im_sum]
      have him_eq : ∑ i : m, (∑ j : m, star (z i) * (A i j : ℂ) * z j).im =
          ∑ i : m, ∑ j : m, (u i * (A i j * v j) - v i * (A i j * u j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hterm i j]
        simp
      rw [him_eq, Complex.ofReal_im]
      have hsym : ∀ i j, A i j = A j i := fun i j ↦ by
        have h := congrFun (congrFun hA.1 i) j
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hsplit : ∑ i : m, ∑ j : m, (u i * (A i j * v j) - v i * (A i j * u j)) =
          (∑ i : m, ∑ j : m, u i * (A i j * v j)) - (∑ i : m, ∑ j : m, v i * (A i j * u j)) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [hsplit, sub_eq_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym j i]; ring
  rw [hsum]
  have hu : 0 ≤ u ⬝ᵥ A *ᵥ u := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg u
  have hv : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  exact Complex.nonneg_iff.mpr ⟨by simpa using add_nonneg hu hv, by simp⟩

private lemma ofRealMat_mono {m : Type*} [Finite m] {A B : Matrix m m ℝ} (hle : A ≤ B) :
    ofRealMat A ≤ ofRealMat B := by
  rw [Matrix.le_iff] at hle ⊢
  have hsub : ofRealMat B - ofRealMat A = ofRealMat (B - A) := by
    ext i j; simp [ofRealMat]
  rw [hsub]
  exact ofRealMat_posSemidef hle

private lemma continuous_ofRealMat {m : Type*} :
    Continuous (ofRealMat : Matrix m m ℝ → Matrix m m ℂ) :=
  continuous_pi fun r ↦ continuous_pi fun c ↦
    Complex.continuous_ofReal.comp (continuous_apply_apply r c)

/-- Nonnegative real scalar multiplication preserves Loewner order on complex matrices. -/
private lemma smul_le_smul_loewner {m : Type*} {A B : Matrix m m ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hle : A ≤ B) : t • A ≤ t • B := by
  rw [Matrix.le_iff] at hle ⊢
  rw [← smul_sub]
  exact hle.smul ht

/-- Nonpositive real scalar multiplication reverses Loewner order on complex matrices. -/
private lemma smul_le_smul_of_nonpos_loewner {m : Type*} {A B : Matrix m m ℂ} {t : ℝ}
    (ht : t ≤ 0) (hle : A ≤ B) : t • B ≤ t • A := by
  have h := smul_le_smul_loewner (show 0 ≤ -t by linarith) hle
  rw [Matrix.le_iff] at h ⊢
  simpa [neg_smul, sub_eq_add_neg, add_comm] using h

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- Entrywise trace formula `Re Tr exp M = ∑ exp (λᵢ(M))` for Hermitian complex `M`. -/
private lemma re_trace_exp_eq_sum_eigenvalues {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    Complex.re (NormedSpace.exp M).trace = ∑ i : n, Real.exp (hM.eigenvalues i) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp hM.isSelfAdjoint, hM.trace_cfc, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Complex.ofReal_re _

/-- Operator convexity of `x ↦ exp(θ x)` on `[0, 1]` (Tropp 2012, Lemma 5.8):
if `0 ≤ A ≤ 1`, then `exp(θ • A) ≤ 1 + (exp θ - 1) • A`. -/
private lemma exp_smul_le_one_add {A : Matrix n n ℂ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (θ : ℝ) :
    NormedSpace.exp (θ • A) ≤ (1 : Matrix n n ℂ) + (Real.exp θ - 1) • A := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hApsd : A.PosSemidef := by simpa using Matrix.le_iff.mp hA0
  have hAh : A.IsHermitian := hApsd.1
  have hθA : (θ • A).IsHermitian := hAh.smul (IsSelfAdjoint.all θ)
  have hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    have h0 := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hAh.isSelfAdjoint).mp hA0 x hx
    have hA1' : A ≤ Algebra.algebraMap ℝ (Matrix n n ℂ) 1 := by simpa only [map_one] using hA1
    have h1 := (le_algebraMap_iff_spectrum_le (ha := hAh.isSelfAdjoint)).mp hA1' x hx
    exact ⟨h0, h1⟩
  have hlhs : NormedSpace.exp (θ • A) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) A := by
    rw [← CFC.real_exp_eq_normedSpace_exp hθA.isSelfAdjoint, ← cfc_smul_id (R := ℝ) θ A]
    simp_rw [smul_eq_mul]
    rw [← cfc_comp Real.exp (fun x : ℝ ↦ θ * x) A]
    rfl
  have hrhs : (1 : Matrix n n ℂ) + (Real.exp θ - 1) • A =
      cfc (fun x : ℝ ↦ 1 + (Real.exp θ - 1) * x) A := by
    have hid : cfc (fun x : ℝ ↦ (Real.exp θ - 1) * x) A = (Real.exp θ - 1) • A := by
      have h1 := cfc_const_mul (Real.exp θ - 1) (fun x : ℝ ↦ x) A
      rw [cfc_id' ℝ A hAh.isSelfAdjoint] at h1
      exact h1
    rw [cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ (Real.exp θ - 1) * x)
      continuousOn_const (by fun_prop),
      cfc_const (1 : ℝ) A hAh.isSelfAdjoint, map_one, hid]
  rw [hlhs, hrhs]
  refine cfc_mono fun x hx ↦ ?_
  have ⟨hx0, hx1⟩ := hspec x hx
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ) (sub_nonneg.mpr hx1) hx0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm θ x]
  linarith

/-- For any Hermitian matrix `M`, `1 + M ≤ exp M`. -/
private lemma one_add_le_exp_hermitian {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (1 : Matrix n n ℂ) + M ≤ NormedSpace.exp M := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp hM.isSelfAdjoint]
  have hlhs : (1 : Matrix n n ℂ) + M = cfc (fun x : ℝ ↦ 1 + x) M := by
    have hadd := cfc_add M (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x)
      continuousOn_const continuousOn_id
    rw [cfc_const (1 : ℝ) M hM.isSelfAdjoint, map_one, cfc_id' ℝ M hM.isSelfAdjoint] at hadd
    exact hadd.symm
  rw [hlhs]
  exact cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]

/-- Operator monotonicity of `cfc Real.log` against `NormedSpace.exp`: if `0 < A ≤ exp M` with
`M` Hermitian, then `cfc Real.log A ≤ M`. -/
private lemma cfc_log_le_of_le_exp {A M : Matrix n n ℂ} (hA : A.PosDef) (hM : M.IsHermitian)
    (hle : A ≤ NormedSpace.exp M) : cfc Real.log A ≤ M := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hlog_mono := CFC.log_le_log hle (isStrictlyPositive_iff_posDef.mpr hA)
  rw [CFC.log, CFC.log, hM.cfc_log_exp] at hlog_mono
  exact hlog_mono

/-- Trace of `exp (α • 1)` is `card n * exp α`. -/
private lemma re_trace_exp_smul_one (α : ℝ) :
    Complex.re (NormedSpace.exp (α • (1 : Matrix n n ℂ))).trace =
      (Fintype.card n : ℝ) * Real.exp α := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hα : α • (1 : Matrix n n ℂ) = Algebra.algebraMap ℝ (Matrix n n ℂ) α :=
    (Algebra.algebraMap_eq_smul_one α).symm
  rw [← CFC.real_exp_eq_normedSpace_exp (isHermitian_one.smul (IsSelfAdjoint.all α)).isSelfAdjoint,
    hα, cfc_algebraMap, Algebra.algebraMap_eq_smul_one, trace_smul, trace_one]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  ring

/-- Trace-exponential monotonicity: if `A ≤ B` for Hermitian complex matrices, then
`Re Tr exp A ≤ Re Tr exp B`. -/
private lemma re_trace_exp_mono {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : A ≤ B) :
    Complex.re (NormedSpace.exp A).trace ≤ Complex.re (NormedSpace.exp B).trace := by
  have htr (M : Matrix n n ℂ) (hM : M.IsHermitian) :
      Complex.re (NormedSpace.exp M).trace =
        ∑ i : Fin (Fintype.card n), Real.exp (hM.eigenvalues₀ i) := by
    rw [re_trace_exp_eq_sum_eigenvalues hM]
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.eigenvalues_apply_equivOfCardEq]
  rw [htr A hA, htr B hB]
  refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
  have hmono := LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace
    (fun x ↦ by
      have hpsd := Matrix.le_iff.mp hle
      have hq := hpsd.dotProduct_mulVec_nonneg x.ofLp
      have hre := (Complex.nonneg_iff.mp hq).1
      have hinner (M : Matrix n n ℂ) :
          RCLike.re (inner ℂ (Matrix.toEuclideanLin M x) x) =
            Complex.re (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hsym : Complex.re (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp) =
            Complex.re (x.ofLp ⬝ᵥ star (M *ᵥ x.ofLp)) := by
          rw [← Complex.conj_re]
          congr 1
          simp [dotProduct]
        simpa [Matrix.toLpLin_apply] using hsym.symm
      rw [hinner A, hinner B]
      simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
      linarith) i
  simpa only [Matrix.IsHermitian.eigenvalues₀] using hmono

/-- Scalar Chernoff upper-tail inequality: for `t ∈ [0, 1]`, `t² / 3 ≤ (1 + t) log(1 + t) - t`. -/
private lemma sq_div_three_le_chernoff_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 / 3 ≤ (1 + t) * Real.log (1 + t) - t := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 / 3 * x
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g x) x := by
    intro x hx
    have hxpos : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log hxpos.ne').comp x h1
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * ((1 + x)⁻¹ * 1)) x := h1.mul hlog
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 3) (2 * x / 3) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (3 : ℝ))
    have hsub := (hmul.sub (hasDerivAt_id x)).sub hsq
    refine hsub.congr_deriv ?_
    dsimp only [g]
    field_simp [hxpos.ne']
    ring
  have hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := by
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((1 + x)⁻¹ - 2 / 3) x := by
      intro x hx
      have hxpos : 0 < 1 + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log hxpos.ne').comp x h1
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 / 3 * y) (2 / 3 * 1) x :=
        (hasDerivAt_id x).const_mul (2 / 3 : ℝ)
      exact (hlog.sub hlin).congr_deriv (by ring)
    have hinc : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
        (fun x hx ↦ (hg_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x ⟨(interior_subset hx).1, by
          linarith [(interior_subset hx).2]⟩).hasDerivWithinAt)
        (fun x hx ↦ by
          have hx' := interior_subset hx
          have hxpos : 0 < 1 + x := by linarith [hx'.1]
          have hle : (2 / 3 : ℝ) ≤ (1 + x)⁻¹ := by
            rw [le_inv_comm₀ (by norm_num) hxpos]
            linarith [hx'.2]
          linarith)
    have hdec : AntitoneOn g (Set.Icc (1 / 2 : ℝ) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 / 2) 1)
        (fun x hx ↦ (hg_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x ⟨by linarith [(interior_subset hx).1],
          (interior_subset hx).2⟩).hasDerivWithinAt)
        (fun x hx ↦ by
          have hx' := interior_subset hx
          have hxpos : 0 < 1 + x := by linarith [hx'.1]
          have hle : (1 + x)⁻¹ ≤ (2 / 3 : ℝ) := by
            rw [inv_le_comm₀ hxpos (by norm_num)]
            linarith [hx'.1]
          linarith)
    intro x hx
    by_cases hhalf : x ≤ 1 / 2
    · have h0 : g 0 ≤ g x :=
        hinc (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx.1, hhalf⟩ hx.1
      have hg0 : g 0 = 0 := by simp [g]
      linarith
    · have hhalf' : 1 / 2 ≤ x := le_of_not_ge hhalf
      have h1 : g 1 ≤ g x :=
        hdec ⟨hhalf', hx.2⟩ (Set.right_mem_Icc.mpr (by norm_num)) hx.2
      have hg1 : 0 ≤ g 1 := by simp only [g]; norm_num; linarith
      linarith
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hg_nonneg x (interior_subset hx))
  have h0le : f 0 ≤ f t := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0le
  dsimp only [f] at h0le
  linarith

/-- Scalar Chernoff lower-tail inequality: for `t ∈ [0, 1)`, `t² / 2 ≤ (1 - t) log(1 - t) + t`. -/
private lemma sq_div_two_le_chernoff_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / 2 ≤ (1 - t) * Real.log (1 - t) + t := by
  let f : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (g x) x := by
    intro x hx
    have hxpos : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hxpos.ne').comp x h1
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := h1.mul hlog
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x / 2) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
    have hsub := (hmul.add (hasDerivAt_id x)).sub hsq
    refine hsub.congr_deriv ?_
    dsimp only [g]
    field_simp [hxpos.ne']
    ring
  have hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ g x := by
    intro x hx
    have hxpos : 0 < 1 - x := by linarith [hx.2]
    have hle := Real.log_le_sub_one_of_pos hxpos
    dsimp only [g]
    linarith
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hg_nonneg x (interior_subset hx))
  have h0le : f 0 ≤ f t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0le
  dsimp only [f] at h0le
  linarith

private lemma integral_ofRealMat_eq_ofRealMat_expectedMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Matrix n n ℝ}
    (hY_int : Integrable (fun ω ↦ ofRealMat (Y ω)) μ) :
    ∫ ω, ofRealMat (Y ω) ∂μ = ofRealMat (expectedMatrix μ Y) := by
  ext i j
  let evalCLM : Matrix n n ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_apply_apply i j }
  have hcomm := evalCLM.integral_comp_comm hY_int
  change evalCLM (∫ ω, ofRealMat (Y ω) ∂μ) = (expectedMatrix μ Y i j : ℂ)
  rw [← hcomm]
  simp only [evalCLM, ofRealMat, expectedMatrix_apply]
  exact integral_ofReal

/-- Every eigenvalue of a real Hermitian matrix `M` satisfies
`exp(θ u) ≤ Re Tr exp(θ • ofRealMat M)` whenever `θ > 0` and `u ≤ λ_max(M)`. -/
private lemma exp_le_re_trace_exp_of_le_maxEigenvalue {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hk : 0 < k) {θ u : ℝ} (hθ : 0 < θ)
    (hu : u ≤ maxEigenvalue hM hk) :
    Real.exp (θ * u) ≤ Complex.re (NormedSpace.exp (θ • ofRealMat M)).trace := by
  have hθM : (θ • ofRealMat M).IsHermitian :=
    (ofRealMat_isHermitian hM).smul (IsSelfAdjoint.all θ)
  obtain ⟨i₀, hi₀⟩ := (le_maxEigenvalue_iff hM hk u).mp hu
  let vℝ : Fin k → ℝ := (hM.eigenvectorBasis i₀).ofLp
  let vℂ : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun j ↦ (vℝ j : ℂ))
  have hv_norm : ‖vℂ‖ = 1 := by
    have h1 : vℝ ⬝ᵥ vℝ = 1 := by
      have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i₀ i₀
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      exact h
    have hsq : ‖vℂ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [vℂ, dotProduct, sq] using h1
    nlinarith [norm_nonneg vℂ]
  have hv_eig : Matrix.toEuclideanLin (θ • ofRealMat M) vℂ =
      ((θ * hM.eigenvalues i₀ : ℝ) : ℂ) • vℂ := by
    apply PiLp.ext
    intro r
    have hr := congrFun (hM.mulVec_eigenvectorBasis i₀) r
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.smul_mulVec,
      Matrix.mulVec, dotProduct, ofRealMat, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      vℂ, Complex.real_smul, WithLp.ofLp_smul]
    calc (θ : ℂ) * ∑ j : Fin k, (M r j : ℂ) * (vℝ j : ℂ)
        = (θ : ℂ) * ((∑ j : Fin k, M r j * vℝ j : ℝ) : ℂ) := by push_cast; rfl
      _ = (θ : ℂ) * ((hM.eigenvalues i₀ * vℝ r : ℝ) : ℂ) := by
          have hr' : ∑ j : Fin k, M r j * vℝ j = hM.eigenvalues i₀ * vℝ r := hr
          rw [hr']
      _ = ((θ * hM.eigenvalues i₀ : ℝ) : ℂ) * (vℝ r : ℂ) := by push_cast; ring
  -- Expand `vℂ` in `hθM.eigenvectorBasis` to find `j₀` with `hθM.eigenvalues j₀ = θ * λ_{i₀}`.
  have hex_j₀ : ∃ j₀ : Fin k, hθM.eigenvalues j₀ = θ * hM.eigenvalues i₀ := by
    have hnonzero : ∃ j₀ : Fin k, (hθM.eigenvectorBasis.repr vℂ).ofLp j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr0 : hθM.eigenvectorBasis.repr vℂ = 0 := by
        apply PiLp.ext; intro j; exact hall j
      have hv0 : ‖vℂ‖ = 0 := by
        rw [← hθM.eigenvectorBasis.repr.norm_map vℂ, hrepr0, norm_zero]
      linarith
    rcases hnonzero with ⟨j₀, hj₀⟩
    refine ⟨j₀, ?_⟩
    have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hθM
    have hev_j₀ : Matrix.toEuclideanLin (θ • ofRealMat M) (hθM.eigenvectorBasis j₀) =
        ((hθM.eigenvalues j₀ : ℝ) : ℂ) • hθM.eigenvectorBasis j₀ := by
      apply PiLp.ext; intro r
      have hr := congrFun (hθM.mulVec_eigenvectorBasis j₀) r
      simpa [Matrix.toLpLin_apply, WithLp.ofLp_smul, Complex.real_smul] using hr
    have hlhs : inner ℂ (hθM.eigenvectorBasis j₀) (Matrix.toEuclideanLin (θ • ofRealMat M) vℂ) =
        ((θ * hM.eigenvalues i₀ : ℝ) : ℂ) * (hθM.eigenvectorBasis.repr vℂ).ofLp j₀ := by
      rw [hv_eig, inner_smul_right, OrthonormalBasis.repr_apply_apply]
    have hrhs : inner ℂ (hθM.eigenvectorBasis j₀) (Matrix.toEuclideanLin (θ • ofRealMat M) vℂ) =
        ((hθM.eigenvalues j₀ : ℝ) : ℂ) * (hθM.eigenvectorBasis.repr vℂ).ofLp j₀ := by
      rw [← hsymm (hθM.eigenvectorBasis j₀) vℂ, hev_j₀, inner_smul_left,
        OrthonormalBasis.repr_apply_apply]
      simp
    have hmul : ((hθM.eigenvalues j₀ : ℝ) : ℂ) * (hθM.eigenvectorBasis.repr vℂ).ofLp j₀ =
        ((θ * hM.eigenvalues i₀ : ℝ) : ℂ) * (hθM.eigenvectorBasis.repr vℂ).ofLp j₀ :=
      hrhs.symm.trans hlhs
    exact Complex.ofReal_injective (mul_right_cancel₀ hj₀ hmul)
  rcases hex_j₀ with ⟨j₀, hj₀⟩
  rw [re_trace_exp_eq_sum_eigenvalues hθM]
  calc Real.exp (θ * u)
      ≤ Real.exp (θ * hM.eigenvalues i₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi₀ hθ.le)
    _ = Real.exp (hθM.eigenvalues j₀) := by rw [hj₀]
    _ ≤ ∑ j : Fin k, Real.exp (hθM.eigenvalues j) :=
        Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)

/-- The Bochner integral of a PSD integrable complex random matrix is PSD. -/
private lemma integral_posSemidef_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Matrix n n ℂ} (hM_int : Integrable M μ) (hM_psd : ∀ ω, (M ω).PosSemidef) :
    (∫ ω, M ω ∂μ).PosSemidef := by
  let evalCLM (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun A ↦ A i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_apply_apply i j }
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply]
    change Complex.conjCLE.toContinuousLinearMap (evalCLM j i (∫ ω, M ω ∂μ)) =
      evalCLM i j (∫ ω, M ω ∂μ)
    rw [← (evalCLM j i).integral_comp_comm hM_int, ← (evalCLM i j).integral_comp_comm hM_int,
      ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((evalCLM j i).integrable_comp hM_int)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have h := congrFun (congrFun (hM_psd ω).1 i) j
    simp only [Matrix.conjTranspose_apply] at h
    exact h
  · let qCLM : Matrix n n ℂ →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun A ↦ star z ⬝ᵥ A *ᵥ z
            map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
            map_smul' := fun r A ↦ by
              simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
        cont := by
          simp only [dotProduct, Matrix.mulVec]
          fun_prop }
    have hq_int : Integrable (fun ω ↦ qCLM (M ω)) μ := qCLM.integrable_comp hM_int
    change 0 ≤ qCLM (∫ ω, M ω ∂μ)
    rw [← qCLM.integral_comp_comm hM_int, Complex.nonneg_iff]
    constructor
    · change 0 ≤ Complex.reCLM (∫ ω, qCLM (M ω) ∂μ)
      rw [← Complex.reCLM.integral_comp_comm hq_int]
      exact integral_nonneg fun ω ↦
        (Complex.nonneg_iff.mp ((hM_psd ω).dotProduct_mulVec_nonneg z)).1
    · change (0 : ℝ) = Complex.imCLM (∫ ω, qCLM (M ω) ∂μ)
      rw [← Complex.imCLM.integral_comp_comm hq_int]
      have hz0 : ∀ ω, Complex.imCLM (qCLM (M ω)) = 0 := fun ω ↦
        (Complex.nonneg_iff.mp ((hM_psd ω).dotProduct_mulVec_nonneg z)).2.symm
      simp [hz0]

/-- Monotonicity of the Bochner integral with respect to the Loewner order on `Matrix n n ℂ`. -/
private lemma integral_mono_loewner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Matrix n n ℂ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hle : ∀ ω, A ω ≤ B ω) :
    ∫ ω, A ω ∂μ ≤ ∫ ω, B ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hB hA]
  exact integral_posSemidef_complex (hB.sub hA) (fun ω ↦ Matrix.le_iff.mp (hle ω))

/-- Single-summand cumulant bound for Matrix Chernoff: if `0 ≤ Y ≤ R² • 1` (`R > 0`), then
`log 𝔼[exp((θ / R²) Y)] ≤ ((exp θ - 1) / R²) • 𝔼[Y]`. -/
private lemma cfc_log_integral_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ}
    {Y : Ω → Matrix (Fin k) (Fin k) ℝ} (hmeas : Measurable Y)
    {R : ℝ} (hR : 0 < R) (hpsd : ∀ ω, (Y ω).PosSemidef)
    (hbd : ∀ ω, Y ω ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) (θ : ℝ) :
    cfc Real.log (∫ ω, NormedSpace.exp (θ • ((R ^ 2)⁻¹ • ofRealMat (Y ω))) ∂μ) ≤
      (Real.exp θ - 1) • ((R ^ 2)⁻¹ • ofRealMat (expectedMatrix μ Y)) := by
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  let A : Ω → Matrix (Fin k) (Fin k) ℂ := fun ω ↦ (R ^ 2)⁻¹ • ofRealMat (Y ω)
  have hA0 (ω : Ω) : 0 ≤ A ω := by
    have hY0 : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ Y ω := by
      rw [Matrix.le_iff, sub_zero]; exact hpsd ω
    have h0 : (0 : Matrix (Fin k) (Fin k) ℂ) ≤ ofRealMat (Y ω) := by
      simpa [ofRealMat] using ofRealMat_mono hY0
    simpa [A] using smul_le_smul_loewner (inv_nonneg.mpr hR2.le) h0
  have hA1 (ω : Ω) : A ω ≤ 1 := by
    have h1 := ofRealMat_mono (hbd ω)
    rw [ofRealMat_smul, ofRealMat_one] at h1
    have h2 := smul_le_smul_loewner (inv_nonneg.mpr hR2.le) h1
    rwa [smul_smul, inv_mul_cancel₀ hR2.ne', one_smul] at h2
  have hA_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ (R ^ 2)⁻¹ • ofRealMat M) :=
    (continuous_const_smul (R ^ 2)⁻¹).comp continuous_ofRealMat
  have hA_meas : Measurable A := hA_cont.measurable.comp hmeas
  have hX_meas : Measurable (fun ω ↦ θ • A ω) :=
    (continuous_const_smul θ).measurable.comp hA_meas
  have hX_herm (ω : Ω) : (θ • A ω).IsHermitian :=
    ((ofRealMat_isHermitian (hpsd ω).1).smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)
  have hX_bd (ω : Ω) :
      min θ 0 • (1 : Matrix (Fin k) (Fin k) ℂ) ≤ θ • A ω ∧
        θ • A ω ≤ max θ 0 • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    by_cases hθ : 0 ≤ θ
    · rw [min_eq_right hθ, max_eq_left hθ, zero_smul]
      exact ⟨by simpa using smul_le_smul_loewner hθ (hA0 ω),
        by simpa using smul_le_smul_loewner hθ (hA1 ω)⟩
    · have hθ' : θ ≤ 0 := le_of_not_ge hθ
      rw [min_eq_left hθ', max_eq_right hθ', zero_smul]
      exact ⟨smul_le_smul_of_nonpos_loewner hθ' (hA1 ω),
        by simpa using smul_le_smul_of_nonpos_loewner hθ' (hA0 ω)⟩
  let BoxX := Set.Icc (Real.exp (min θ 0) • (1 : Matrix (Fin k) (Fin k) ℂ))
    (Real.exp (max θ 0) • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hexp_mem (ω : Ω) : NormedSpace.exp (θ • A ω) ∈ BoxX :=
    exp_mem_Icc_of_mem_Icc (hX_herm ω) (hX_bd ω).1 (hX_bd ω).2
  obtain ⟨Mx, hMx⟩ :=
    (isCompact_Icc (a := Real.exp (min θ 0) • (1 : Matrix (Fin k) (Fin k) ℂ))
      (b := Real.exp (max θ 0) • (1 : Matrix (Fin k) (Fin k) ℂ))).isBounded.subset_closedBall 0
  have hexp_int : Integrable (fun ω ↦ NormedSpace.exp (θ • A ω)) μ :=
    Integrable.of_bound (continuous_exp_matrix.measurable.comp hX_meas).aestronglyMeasurable
      Mx (ae_of_all _ fun ω ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hMx (hexp_mem ω))
  have hEexp_lo : Real.exp (min θ 0) • (1 : Matrix (Fin k) (Fin k) ℂ) ≤
      ∫ ω, NormedSpace.exp (θ • A ω) ∂μ := by
    have h := integral_mono_loewner (integrable_const _) hexp_int (fun ω ↦ (hexp_mem ω).1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hEexp_pd : (∫ ω, NormedSpace.exp (θ • A ω) ∂μ).PosDef :=
    posDef_of_smul_one_le (Real.exp_pos _) hEexp_lo
  have hA_int : Integrable A μ := by
    obtain ⟨Ma, hMa⟩ :=
      (isCompact_Icc (a := (0 : Matrix (Fin k) (Fin k) ℂ)) (b := 1)).isBounded.subset_closedBall 0
    exact Integrable.of_bound hA_meas.aestronglyMeasurable
      Ma (ae_of_all _ fun ω ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hMa ⟨hA0 ω, hA1 ω⟩)
  have hYℂ_int : Integrable (fun ω ↦ ofRealMat (Y ω)) μ := by
    have h : (fun ω ↦ ofRealMat (Y ω)) = fun ω ↦ R ^ 2 • A ω := by
      funext ω; simp [A, smul_smul, hR2.ne']
    rw [h]; exact hA_int.smul (R ^ 2)
  have hEA_eq : ∫ ω, A ω ∂μ = (R ^ 2)⁻¹ • ofRealMat (expectedMatrix μ Y) := by
    simp only [A, integral_smul, integral_ofRealMat_eq_ofRealMat_expectedMatrix hYℂ_int]
  have hsmul_int : Integrable (fun ω ↦ (Real.exp θ - 1) • A ω) μ :=
    hA_int.smul (Real.exp θ - 1)
  have hrhs_int : Integrable (fun ω ↦ (1 : Matrix (Fin k) (Fin k) ℂ) +
      (Real.exp θ - 1) • A ω) μ :=
    (integrable_const (1 : Matrix (Fin k) (Fin k) ℂ)).add hsmul_int
  have hE_le_lin : ∫ ω, NormedSpace.exp (θ • A ω) ∂μ ≤
      (1 : Matrix (Fin k) (Fin k) ℂ) + (Real.exp θ - 1) • (∫ ω, A ω ∂μ) := by
    have h := integral_mono_loewner hexp_int hrhs_int
      (fun ω ↦ exp_smul_le_one_add (hA0 ω) (hA1 ω) θ)
    rw [integral_add (integrable_const _) hsmul_int, integral_const,
      probReal_univ, one_smul, integral_smul] at h
    exact h
  have hEA_herm : ((Real.exp θ - 1) • (∫ ω, A ω ∂μ)).IsHermitian := by
    rw [hEA_eq]
    have hEY_herm := expectedMatrix_isHermitian (μ := μ) (ae_of_all _ fun ω ↦ (hpsd ω).1)
    exact ((ofRealMat_isHermitian hEY_herm).smul (IsSelfAdjoint.all _)).smul
      (IsSelfAdjoint.all _)
  have hE_le_exp : ∫ ω, NormedSpace.exp (θ • A ω) ∂μ ≤
      NormedSpace.exp ((Real.exp θ - 1) • (∫ ω, A ω ∂μ)) :=
    hE_le_lin.trans (one_add_le_exp_hermitian hEA_herm)
  rw [← hEA_eq]
  exact cfc_log_le_of_le_exp hEexp_pd hEA_herm hE_le_exp

/-- Core Matrix Chernoff Laplace transform bound: for independent real PSD matrices
`0 ≤ Yᵢ ≤ R² I_k` (`R > 0`) and any `θ : ℝ`,
`𝔼[Re Tr exp((θ / R²) ∑ Yᵢ)] ≤ k * exp(((exp θ - 1) / R²) * λ_ext)`,
where `λ_ext = λ_max(∑ 𝔼[Yᵢ])` if `θ ≥ 0` and `λ_ext = λ_min(∑ 𝔼[Yᵢ])` if `θ ≤ 0`. -/
private theorem matrix_chernoff_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m k : ℕ} (hk : 0 < k)
    (Y : Fin m → Ω → Matrix (Fin k) (Fin k) ℝ)
    (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ)
    {R : ℝ} (hR : 0 < R)
    (hpsd : ∀ i ω, (Y i ω).PosSemidef)
    (hbd : ∀ i ω, Y i ω ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ))
    (θ : ℝ) :
    let hM : (∑ i : Fin m, expectedMatrix μ (Y i)).IsHermitian :=
      isHermitian_finset_sum _ fun i _ ↦
        expectedMatrix_isHermitian (ae_of_all _ fun ω ↦ (hpsd i ω).1)
    ∫ ω, Complex.re (NormedSpace.exp ((θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω))).trace ∂μ ≤
      (k : ℝ) * Real.exp
        ((Real.exp θ - 1) / R ^ 2 *
          (if 0 ≤ θ then maxEigenvalue hM hk else minEigenvalue hM hk)) := by
  intro hM
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  let A : Fin m → Ω → Matrix (Fin k) (Fin k) ℂ :=
    fun i ω ↦ (R ^ 2)⁻¹ • ofRealMat (Y i ω)
  let X : Fin m → Ω → Matrix (Fin k) (Fin k) ℂ :=
    fun i ω ↦ θ • A i ω
  have hA0 (i : Fin m) (ω : Ω) : 0 ≤ A i ω := by
    have hY0 : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ Y i ω := by
      rw [Matrix.le_iff, sub_zero]; exact hpsd i ω
    have h0 : (0 : Matrix (Fin k) (Fin k) ℂ) ≤ ofRealMat (Y i ω) := by
      simpa [ofRealMat] using ofRealMat_mono hY0
    simpa [A] using smul_le_smul_loewner (inv_nonneg.mpr hR2.le) h0
  have hA1 (i : Fin m) (ω : Ω) : A i ω ≤ 1 := by
    have h1 := ofRealMat_mono (hbd i ω)
    rw [ofRealMat_smul, ofRealMat_one] at h1
    have h2 := smul_le_smul_loewner (inv_nonneg.mpr hR2.le) h1
    rwa [smul_smul, inv_mul_cancel₀ hR2.ne', one_smul] at h2
  have hmap_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦
      θ • ((R ^ 2)⁻¹ • ofRealMat M)) :=
    (continuous_const_smul θ).comp ((continuous_const_smul (R ^ 2)⁻¹).comp continuous_ofRealMat)
  have hX_meas (i : Fin m) : Measurable (X i) := hmap_cont.measurable.comp (hmeas i)
  have hX_indep : iIndepFun X μ :=
    hindep.comp (fun _ M ↦ θ • ((R ^ 2)⁻¹ • ofRealMat M)) (fun _ ↦ hmap_cont.measurable)
  have hX_herm (i : Fin m) (ω : Ω) : (X i ω).IsHermitian :=
    ((ofRealMat_isHermitian (hpsd i ω).1).smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)
  have hX_bd (i : Fin m) (ω : Ω) :
      min θ 0 • (1 : Matrix (Fin k) (Fin k) ℂ) ≤ X i ω ∧
        X i ω ≤ max θ 0 • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    by_cases hθ : 0 ≤ θ
    · rw [min_eq_right hθ, max_eq_left hθ, zero_smul]
      exact ⟨by simpa [X] using smul_le_smul_loewner hθ (hA0 i ω),
        by simpa [X] using smul_le_smul_loewner hθ (hA1 i ω)⟩
    · have hθ' : θ ≤ 0 := le_of_not_ge hθ
      rw [min_eq_left hθ', max_eq_right hθ', zero_smul]
      exact ⟨smul_le_smul_of_nonpos_loewner hθ' (hA1 i ω),
        by simpa [X] using smul_le_smul_of_nonpos_loewner hθ' (hA0 i ω)⟩
  -- Apply Tropp's master MGF bound with `H = 0`.
  have hmaster := integral_re_trace_exp_sum_le (H := 0) isHermitian_zero X hX_meas hX_indep
    hX_herm hX_bd
  have hsum_eq (ω : Ω) :
      (0 : Matrix (Fin k) (Fin k) ℂ) + ∑ i : Fin m, X i ω =
        (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω) := by
    simp only [zero_add, X, A, ofRealMat_sum, Finset.smul_sum, smul_smul, div_eq_mul_inv]
  simp_rw [hsum_eq] at hmaster
  -- Bound each `log 𝔼[exp(X i)] ≤ (exp θ - 1) • 𝔼[A i]` and sum over `i`.
  have hsum_log_le :
      ∑ i : Fin m, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ) ≤
        ((Real.exp θ - 1) / R ^ 2) • ofRealMat (∑ i : Fin m, expectedMatrix μ (Y i)) := by
    calc ∑ i : Fin m, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ)
        ≤ ∑ i : Fin m, (Real.exp θ - 1) • ((R ^ 2)⁻¹ • ofRealMat (expectedMatrix μ (Y i))) :=
          Finset.sum_le_sum fun i _ ↦
            cfc_log_integral_exp_le (hmeas i) hR (hpsd i) (hbd i) θ
      _ = ((Real.exp θ - 1) / R ^ 2) • ofRealMat (∑ i : Fin m, expectedMatrix μ (Y i)) := by
          simp only [ofRealMat_sum, Finset.smul_sum, smul_smul, div_eq_mul_inv]
  have hsum_log_herm :
      (∑ i : Fin m, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ)).IsHermitian :=
    isHermitian_finset_sum _ fun i _ ↦ isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
  have hM_bound_le :
      ((Real.exp θ - 1) / R ^ 2) • ofRealMat (∑ i : Fin m, expectedMatrix μ (Y i)) ≤
        (((Real.exp θ - 1) / R ^ 2 *
          (if 0 ≤ θ then maxEigenvalue hM hk else minEigenvalue hM hk))) •
            (1 : Matrix (Fin k) (Fin k) ℂ) := by
    by_cases hθ : 0 ≤ θ
    · rw [ite_eq_left hθ]
      have hfac : 0 ≤ (Real.exp θ - 1) / R ^ 2 :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp hθ)) hR2.le
      have hle_M : ∑ i : Fin m, expectedMatrix μ (Y i) ≤
          maxEigenvalue hM hk • (1 : Matrix (Fin k) (Fin k) ℝ) :=
        (le_smul_one_iff_maxEigenvalue_le hM hk _).mpr le_rfl
      have hℂ := ofRealMat_mono hle_M
      rw [ofRealMat_smul, ofRealMat_one] at hℂ
      simpa only [smul_smul] using smul_le_smul_loewner hfac hℂ
    · rw [ite_eq_right hθ]
      have hθ' : θ ≤ 0 := le_of_not_ge hθ
      have hfac : (Real.exp θ - 1) / R ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hθ')) hR2.le
      have hle_M : minEigenvalue hM hk • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          ∑ i : Fin m, expectedMatrix μ (Y i) :=
        (smul_one_le_iff_le_minEigenvalue hM hk _).mpr le_rfl
      have hℂ := ofRealMat_mono hle_M
      rw [ofRealMat_smul, ofRealMat_one] at hℂ
      simpa only [smul_smul] using smul_le_smul_of_nonpos_loewner hfac hℂ
  have htr_mono := re_trace_exp_mono hsum_log_herm
    (isHermitian_one.smul (IsSelfAdjoint.all _))
    (hsum_log_le.trans hM_bound_le)
  rw [zero_add] at hmaster
  exact hmaster.trans (htr_mono.trans_eq (by
    simpa only [Fintype.card_fin] using re_trace_exp_smul_one (n := Fin k) _))

/-- Entrywise integrability of a bounded PSD random matrix `0 ≤ Y ≤ R² • 1`. -/
private lemma integrable_entry_of_psd_le_sq_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    {Y : Ω → Matrix (Fin k) (Fin k) ℝ} (hmeas : Measurable Y) {R : ℝ}
    (hpsd : ∀ ω, (Y ω).PosSemidef) (hbd : ∀ ω, Y ω ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ))
    (r c : Fin k) :
    Integrable (fun ω ↦ Y ω r c) μ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hnorm_le (ω : Ω) : ‖Y ω r c‖ ≤ R ^ 2 := by
    have hY_le : ‖Y ω‖ ≤ R ^ 2 := by
      rw [(hpsd ω).l2_opNorm_eq_eigenvalues₀_zero]
      exact (le_smul_one_iff_maxEigenvalue_le (hpsd ω).isHermitian hk (R ^ 2)).mp (hbd ω)
    exact (Matrix.norm_apply_le_l2_opNorm (Y ω) r c).trans hY_le
  exact Integrable.of_bound
    (Matrix.measurable_iff.mp hmeas r c).aestronglyMeasurable
    (R ^ 2) (ae_of_all _ hnorm_le)

/-! ### 3. Imported Theorem 2.6: Matrix Chernoff Upper and Lower Tails -/

/-- **Imported Theorem 2.6 — Upper Tail (Matrix Chernoff, Tropp 2012, `thm: matrix chernoff`,
`main.tex:987-996`)**: for independent real PSD matrices `0 ≤ Yᵢ ≤ R² I_k` (`R > 0`, `k > 0`),
letting `μ_max = λ_max(∑ 𝔼[Yᵢ])`, every `t ∈ (0, 1)` satisfies
`ℙ[λ_max(∑ Yᵢ) ≥ (1 + t) μ_max] ≤ k * exp(-t² μ_max / (3 R²))`. -/
theorem matrix_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m k : ℕ} (hk : 0 < k)
    (Y : Fin m → Ω → Matrix (Fin k) (Fin k) ℝ)
    (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ)
    {R : ℝ} (hR : 0 < R)
    (hpsd : ∀ i ω, (Y i ω).PosSemidef)
    (hbd : ∀ i ω, Y i ω ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let hM : (∑ i : Fin m, expectedMatrix μ (Y i)).IsHermitian :=
      isHermitian_finset_sum _ fun i _ ↦
        expectedMatrix_isHermitian (ae_of_all _ fun ω ↦ (hpsd i ω).1)
    let hS : ∀ ω, (∑ i : Fin m, Y i ω).IsHermitian :=
      fun ω ↦ isHermitian_finset_sum _ fun i _ ↦ (hpsd i ω).1
    μ.real {ω | (1 + t) * maxEigenvalue hM hk ≤ maxEigenvalue (hS ω) hk} ≤
      (k : ℝ) * Real.exp (-(t ^ 2 * maxEigenvalue hM hk / (3 * R ^ 2))) := by
  intro hM hS
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  set μmax := maxEigenvalue hM hk
  have hμmax_nn : 0 ≤ μmax := by
    have hMpsd : (∑ i : Fin m, expectedMatrix μ (Y i)).PosSemidef :=
      posSemidef_finset_sum _ fun i _ ↦
        expectedMatrix_posSemidef
          (integrable_entry_of_psd_le_sq_smul_one hk (hmeas i) (hpsd i) (hbd i))
          (ae_of_all _ (hpsd i))
    exact hMpsd.eigenvalues₀_nonneg ⟨0, by simpa using hk⟩
  -- Choose `θ = log(1 + t) > 0` and apply Markov to `Re Tr exp((θ / R²) ∑ Yᵢ)`.
  set θ : ℝ := Real.log (1 + t)
  have hθ : 0 < θ := Real.log_pos (by linarith)
  have hexpθ : Real.exp θ = 1 + t := Real.exp_log (by linarith)
  let Z : Ω → ℝ := fun ω ↦
    Complex.re (NormedSpace.exp ((θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω))).trace
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    have hHω : ((θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω)).IsHermitian :=
      (ofRealMat_isHermitian (hS ω)).smul (IsSelfAdjoint.all _)
    dsimp only [Z]
    rw [re_trace_exp_eq_sum_eigenvalues hHω]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hZ_int : Integrable Z μ := by
    have hsum_meas : Measurable (fun ω ↦ (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω)) :=
      ((continuous_const_smul (θ / R ^ 2)).comp continuous_ofRealMat).measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ hmeas i)
    have hsum_bd : ∀ ω, (0 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ≤
          (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω) ∧
        (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω) ≤
          ((m : ℝ) * θ) • (1 : Matrix (Fin k) (Fin k) ℂ) := fun ω ↦ by
      constructor
      · rw [zero_smul]
        have hY0 : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ ∑ i : Fin m, Y i ω := by
          rw [Matrix.le_iff, sub_zero]
          exact posSemidef_finset_sum Finset.univ fun i _ ↦ hpsd i ω
        have h0 : (0 : Matrix (Fin k) (Fin k) ℂ) ≤ ofRealMat (∑ i : Fin m, Y i ω) := by
          simpa [ofRealMat] using ofRealMat_mono hY0
        simpa using smul_le_smul_loewner (div_nonneg hθ.le hR2.le) h0
      · have hle : ∑ i : Fin m, Y i ω ≤ ((m : ℝ) * R ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
          calc ∑ i : Fin m, Y i ω
              ≤ ∑ _i : Fin m, R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hbd i ω
            _ = ((m : ℝ) * R ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have hℂ := ofRealMat_mono hle
        rw [ofRealMat_smul, ofRealMat_one] at hℂ
        have h2 := smul_le_smul_loewner (div_nonneg hθ.le hR2.le) hℂ
        rwa [smul_smul, show (θ / R ^ 2) * ((m : ℝ) * R ^ 2) = (m : ℝ) * θ by field_simp] at h2
    simpa [Z] using integrable_re_trace_exp_add (μ := μ) (0 : Matrix (Fin k) (Fin k) ℂ)
      hsum_meas hsum_bd
  have hsub : {ω | (1 + t) * μmax ≤ maxEigenvalue (hS ω) hk} ⊆
      {ω | Real.exp ((θ / R ^ 2) * ((1 + t) * μmax)) ≤ Z ω} := fun ω hω ↦
    exp_le_re_trace_exp_of_le_maxEigenvalue (hS ω) hk (div_pos hθ hR2) hω
  have hmarkov : μ.real {ω | Real.exp ((θ / R ^ 2) * ((1 + t) * μmax)) ≤ Z ω} ≤
      (∫ ω, Z ω ∂μ) / Real.exp ((θ / R ^ 2) * ((1 + t) * μmax)) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ_nn) hZ_int _)
  have hmgf := matrix_chernoff_mgf_bound hk Y hmeas hindep hR hpsd hbd θ
  dsimp only at hmgf
  rw [ite_eq_left hθ.le] at hmgf
  calc μ.real {ω | (1 + t) * μmax ≤ maxEigenvalue (hS ω) hk}
      ≤ μ.real {ω | Real.exp ((θ / R ^ 2) * ((1 + t) * μmax)) ≤ Z ω} := measureReal_mono hsub
    _ ≤ (∫ ω, Z ω ∂μ) / Real.exp ((θ / R ^ 2) * ((1 + t) * μmax)) := hmarkov
    _ ≤ ((k : ℝ) * Real.exp ((Real.exp θ - 1) / R ^ 2 * μmax)) /
          Real.exp ((θ / R ^ 2) * ((1 + t) * μmax)) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = (k : ℝ) * Real.exp ((t - (1 + t) * Real.log (1 + t)) * μmax / R ^ 2) := by
        rw [mul_div_assoc, ← Real.exp_sub, hexpθ]
        congr 2; dsimp only [θ]; ring
    _ ≤ (k : ℝ) * Real.exp (-(t ^ 2 * μmax / (3 * R ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        apply Real.exp_le_exp.mpr
        have hsc := sq_div_three_le_chernoff_upper ht0.le ht1.le
        have h1 : (t - (1 + t) * Real.log (1 + t)) * μmax ≤ -(t ^ 2 / 3) * μmax :=
          mul_le_mul_of_nonneg_right (by linarith) hμmax_nn
        have h2 := div_le_div_of_nonneg_right h1 hR2.le
        exact h2.trans_eq (by ring)

/-- **Imported Theorem 2.6 — Lower Tail (Matrix Chernoff, Tropp 2012, `thm: matrix chernoff`,
`main.tex:987-1001`)**: for independent real PSD matrices `0 ≤ Yᵢ ≤ R² I_k` (`R > 0`, `k > 0`),
letting `μ_min = λ_min(∑ 𝔼[Yᵢ])`, every `t ∈ (0, 1)` satisfies
`ℙ[λ_min(∑ Yᵢ) ≤ (1 - t) μ_min] ≤ k * exp(-t² μ_min / (2 R²))`. -/
theorem matrix_chernoff_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m k : ℕ} (hk : 0 < k)
    (Y : Fin m → Ω → Matrix (Fin k) (Fin k) ℝ)
    (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ)
    {R : ℝ} (hR : 0 < R)
    (hpsd : ∀ i ω, (Y i ω).PosSemidef)
    (hbd : ∀ i ω, Y i ω ≤ R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let hM : (∑ i : Fin m, expectedMatrix μ (Y i)).IsHermitian :=
      isHermitian_finset_sum _ fun i _ ↦
        expectedMatrix_isHermitian (ae_of_all _ fun ω ↦ (hpsd i ω).1)
    let hS : ∀ ω, (∑ i : Fin m, Y i ω).IsHermitian :=
      fun ω ↦ isHermitian_finset_sum _ fun i _ ↦ (hpsd i ω).1
    μ.real {ω | minEigenvalue (hS ω) hk ≤ (1 - t) * minEigenvalue hM hk} ≤
      (k : ℝ) * Real.exp (-(t ^ 2 * minEigenvalue hM hk / (2 * R ^ 2))) := by
  intro hM hS
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  set μmin := minEigenvalue hM hk
  have hμmin_nn : 0 ≤ μmin := by
    have hMpsd : (∑ i : Fin m, expectedMatrix μ (Y i)).PosSemidef :=
      posSemidef_finset_sum _ fun i _ ↦
        expectedMatrix_posSemidef
          (integrable_entry_of_psd_le_sq_smul_one hk (hmeas i) (hpsd i) (hbd i))
          (ae_of_all _ (hpsd i))
    exact hMpsd.eigenvalues₀_nonneg ⟨k - 1, by simp; omega⟩
  -- Choose `θ = log(1 - t) < 0` and apply Markov to `Re Tr exp((θ / R²) ∑ Yᵢ)`.
  set θ : ℝ := Real.log (1 - t)
  have hθ_neg : θ < 0 := Real.log_neg (by linarith) (by linarith)
  have hexpθ : Real.exp θ = 1 - t := Real.exp_log (by linarith)
  let Z : Ω → ℝ := fun ω ↦
    Complex.re (NormedSpace.exp ((θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω))).trace
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    have hHω : ((θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω)).IsHermitian :=
      (ofRealMat_isHermitian (hS ω)).smul (IsSelfAdjoint.all _)
    dsimp only [Z]
    rw [re_trace_exp_eq_sum_eigenvalues hHω]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hZ_int : Integrable Z μ := by
    have hsum_meas : Measurable (fun ω ↦ (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω)) :=
      ((continuous_const_smul (θ / R ^ 2)).comp continuous_ofRealMat).measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ hmeas i)
    have hsum_bd : ∀ ω, ((m : ℝ) * θ) • (1 : Matrix (Fin k) (Fin k) ℂ) ≤
          (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω) ∧
        (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω) ≤
          (0 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) := fun ω ↦ by
      have hfac_nonpos : θ / R ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hθ_neg.le hR2.le
      constructor
      · have hle : ∑ i : Fin m, Y i ω ≤ ((m : ℝ) * R ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
          calc ∑ i : Fin m, Y i ω
              ≤ ∑ _i : Fin m, R ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hbd i ω
            _ = ((m : ℝ) * R ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have hℂ := ofRealMat_mono hle
        rw [ofRealMat_smul, ofRealMat_one] at hℂ
        have h2 := smul_le_smul_of_nonpos_loewner hfac_nonpos hℂ
        rwa [smul_smul, show (θ / R ^ 2) * ((m : ℝ) * R ^ 2) = (m : ℝ) * θ by field_simp] at h2
      · rw [zero_smul]
        have hY0 : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ ∑ i : Fin m, Y i ω := by
          rw [Matrix.le_iff, sub_zero]
          exact posSemidef_finset_sum Finset.univ fun i _ ↦ hpsd i ω
        have h0 : (0 : Matrix (Fin k) (Fin k) ℂ) ≤ ofRealMat (∑ i : Fin m, Y i ω) := by
          simpa [ofRealMat] using ofRealMat_mono hY0
        simpa using smul_le_smul_of_nonpos_loewner hfac_nonpos h0
    simpa [Z] using integrable_re_trace_exp_add (μ := μ) (0 : Matrix (Fin k) (Fin k) ℂ)
      hsum_meas hsum_bd
  -- On `{λ_min(∑ Yᵢ) ≤ (1 - t) μ_min}`, `λ_max(-∑ Yᵢ) ≥ -(1 - t) μ_min`.
  have hsub : {ω | minEigenvalue (hS ω) hk ≤ (1 - t) * μmin} ⊆
      {ω | Real.exp ((θ / R ^ 2) * ((1 - t) * μmin)) ≤ Z ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hnegS : (-(∑ i : Fin m, Y i ω)).IsHermitian := (hS ω).neg
    have hneg_max : -((1 - t) * μmin) ≤ maxEigenvalue hnegS hk := by
      by_contra hlt
      push Not at hlt
      have h1 : -(∑ i : Fin m, Y i ω) ≤
          maxEigenvalue hnegS hk • (1 : Matrix (Fin k) (Fin k) ℝ) :=
        (le_smul_one_iff_maxEigenvalue_le hnegS hk _).mpr le_rfl
      have h2 : (-maxEigenvalue hnegS hk) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
          ∑ i : Fin m, Y i ω := by
        rw [Matrix.le_iff] at h1 ⊢
        simpa [neg_smul, sub_eq_add_neg, add_comm] using h1
      have h3 := (smul_one_le_iff_le_minEigenvalue (hS ω) hk _).mp h2
      linarith
    have hbd_neg := exp_le_re_trace_exp_of_le_maxEigenvalue hnegS hk
      (div_pos (neg_pos.mpr hθ_neg) hR2) hneg_max
    have harg : (-θ / R ^ 2) * -((1 - t) * μmin) = (θ / R ^ 2) * ((1 - t) * μmin) := by ring
    have hmat : (-θ / R ^ 2) • ofRealMat (-(∑ i : Fin m, Y i ω)) =
        (θ / R ^ 2) • ofRealMat (∑ i : Fin m, Y i ω) := by
      ext r c; simp [ofRealMat, Complex.real_smul]; ring
    rw [harg, hmat] at hbd_neg
    exact hbd_neg
  have hmarkov : μ.real {ω | Real.exp ((θ / R ^ 2) * ((1 - t) * μmin)) ≤ Z ω} ≤
      (∫ ω, Z ω ∂μ) / Real.exp ((θ / R ^ 2) * ((1 - t) * μmin)) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ_nn) hZ_int _)
  have hmgf := matrix_chernoff_mgf_bound hk Y hmeas hindep hR hpsd hbd θ
  dsimp only at hmgf
  rw [ite_eq_right (not_le.mpr hθ_neg)] at hmgf
  calc μ.real {ω | minEigenvalue (hS ω) hk ≤ (1 - t) * μmin}
      ≤ μ.real {ω | Real.exp ((θ / R ^ 2) * ((1 - t) * μmin)) ≤ Z ω} := measureReal_mono hsub
    _ ≤ (∫ ω, Z ω ∂μ) / Real.exp ((θ / R ^ 2) * ((1 - t) * μmin)) := hmarkov
    _ ≤ ((k : ℝ) * Real.exp ((Real.exp θ - 1) / R ^ 2 * μmin)) /
          Real.exp ((θ / R ^ 2) * ((1 - t) * μmin)) :=
        div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = (k : ℝ) * Real.exp ((-t - (1 - t) * Real.log (1 - t)) * μmin / R ^ 2) := by
        rw [mul_div_assoc, ← Real.exp_sub, hexpθ]
        congr 2; dsimp only [θ]; ring
    _ ≤ (k : ℝ) * Real.exp (-(t ^ 2 * μmin / (2 * R ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        apply Real.exp_le_exp.mpr
        have hsc := sq_div_two_le_chernoff_lower ht0.le ht1
        have h1 : (-t - (1 - t) * Real.log (1 - t)) * μmin ≤ -(t ^ 2 / 2) * μmin :=
          mul_le_mul_of_nonneg_right (by linarith) hμmin_nn
        have h2 := div_le_div_of_nonneg_right h1 hR2.le
        exact h2.trans_eq (by ring)

end MatrixChernoffHelpers

end Papers.arxiv_2608_28094
