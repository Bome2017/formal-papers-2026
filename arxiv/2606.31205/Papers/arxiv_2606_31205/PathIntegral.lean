module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atirat Meunson, Tanapat Deesuwan,
   "Cumulant-based quantum relative Rényi functional", arXiv:2606.31205 (v1),
   https://arxiv.org/abs/2606.31205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2606_31205.Defs

import PaperLib.InformationTheory.QuantumEntropy.GoldenThompson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Path-Integral-Like Representation of the Cumulant-Based Quantum Relative Rényi Functional

Formalizes the discrete cyclic path-integral-like representation of the cumulant-based quantum
relative Rényi functional for arbitrary orthonormal eigenbases of `ρ` and `σ`, together with its
commuting degeneration to the classical Rényi divergence, under standard Lean axioms, from
Section 5 of Meunson and Deesuwan, *"Cumulant-based quantum relative Rényi functional"*
(`arXiv:2606.31205v1`).

## Main declarations

- **Transition probabilities, overlap phases, effective action, and eigenbasis predicate**:
  `transitionProb`, `overlapPhase`, `inner_eq_sqrt_transitionProb_mul_exp_phase`,
  `effectiveAction`, `exp_effectiveAction_eq`, `IsActiveStep`, `IsOrthonormalEigenbasis`,
  `isOrthonormalEigenbasis_eigenvectorBasis`, `exists_common_isOrthonormalEigenbasis_of_commute`.
- **Theorem 1 (`prop:path_integral`, `eq:path_integral_form_new`)**: `pathIntegralSumOfBasis`,
  `pathIntegralSum`, `pathIntegralSumOfBasis_eq_trace_pow`, `tendsto_pathIntegralSumOfBasis`,
  `tendsto_pathIntegralOfBasis_cuQRenyiReal`, `cuQRenyiReal_eq_pathIntegralOfBasis_lim`,
  `cuQRenyi_eq_pathIntegralOfBasis_lim`, plus canonical-eigenbasis specializations
  `tendsto_pathIntegralSum`, `tendsto_pathIntegral_cuQRenyiReal`,
  `cuQRenyiReal_eq_pathIntegral_lim`, `cuQRenyi_eq_pathIntegral_lim`.
- **Commuting degeneration remark** (Section 5, line 166):
  `overlapPhase_sub_eq_zero_of_basis_eq`, `pathIntegralSumOfBasis_eq_of_common_basis`,
  `cuQRenyiReal_eq_classicalRenyiDiv_of_common_basis`,
  `exists_common_basis_pathIntegral_collapse_of_commute`.

## Source correspondence

Corresponds to `section05.tex` (`arXiv:2606.31205v1`):
- Eqs. (14), (29)–(47), (109)–(125): `transitionProb`, `overlapPhase`, `effectiveAction`,
  `IsActiveStep`, `pathIntegralSumOfBasis`.
- Theorem 1:
  `tendsto_pathIntegralSumOfBasis`, `cuQRenyiReal_eq_pathIntegralOfBasis_lim`,
  `cuQRenyi_eq_pathIntegralOfBasis_lim`.
- Commuting degeneration remark (`section05.tex:166`): `overlapPhase_sub_eq_zero_of_basis_eq`,
  `pathIntegralSumOfBasis_eq_of_common_basis`, `cuQRenyiReal_eq_classicalRenyiDiv_of_common_basis`,
  `exists_common_basis_pathIntegral_collapse_of_commute`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix NormedSpace Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_31205

/-! ### Section 1: Matrix Exponential, Diagonal, and Basis-Unitary Helpers -/
section MatrixHelpers

open scoped Matrix.Norms.L2Operator

private lemma exp_conj_of_unitary {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {W : Matrix m k ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (A : Matrix m m ℂ) : exp (Wᴴ * A * W) = Wᴴ * exp A * W := by
  let _ : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix k k ℂ) := Matrix.l2OpNormedAlgebraReal
  have hpow (r : ℕ) : (Wᴴ * A * W) ^ r = Wᴴ * A ^ r * W := by
    induction r with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hW1]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      calc Wᴴ * A ^ r * W * (Wᴴ * A * W) = Wᴴ * A ^ r * (W * Wᴴ) * A * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * (A ^ r * A) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let f : Matrix m m ℂ →L[ℝ] Matrix k k ℂ :=
    { toFun := fun X ↦ Wᴴ * X * W
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have hsum : HasSum (fun r : ℕ ↦ (r.factorial⁻¹ : ℝ) • (Wᴴ * A * W) ^ r) (Wᴴ * exp A * W) := by
    convert (exp_series_hasSum_exp' (𝕂 := ℝ) A).map f.toAddMonoidHom f.continuous using 1
    · funext r
      change (r.factorial⁻¹ : ℝ) • (Wᴴ * A * W) ^ r = Wᴴ * ((r.factorial⁻¹ : ℝ) • A ^ r) * W
      rw [hpow r, Matrix.mul_smul, Matrix.smul_mul]
    · rfl
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) (Wᴴ * A * W)).unique hsum

private lemma cfc_conj_of_unitary {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {W : Matrix m k ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Wᴴ * A * W) = Wᴴ * cfc f A * W := by
  have hB : (Wᴴ * A * W).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have hint : A * W = W * (Wᴴ * A * W) := by
    rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]
  calc cfc f (Wᴴ * A * W) = Wᴴ * (W * cfc f (Wᴴ * A * W)) := by
        rw [← Matrix.mul_assoc, hW1, Matrix.one_mul]
    _ = Wᴴ * cfc f A * W := by rw [← hA.cfc_mul_eq_mul_cfc hB hint f, Matrix.mul_assoc]

private lemma cfc_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s] (f : ℝ → ℝ) (d : s → ℝ) :
    cfc f (diagonal fun k : s ↦ (d k : ℂ)) = diagonal fun k : s ↦ (f (d k) : ℂ) := by
  set D : Matrix s s ℂ := diagonal fun k ↦ (d k : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D, conjTranspose_apply]
    · simp [D, conjTranspose_apply, h, Ne.symm h]
  ext i k
  have heig : toEuclideanLin D (PiLp.single 2 k (1 : ℂ)) = (d k : ℂ) • PiLp.single 2 k (1 : ℂ) := by
    apply WithLp.ofLp_injective 2; ext j; simp [D, toLpLin_apply, PiLp.single_apply, eq_comm]
  have hact := congrArg (fun v : EuclideanSpace ℂ s ↦ v.ofLp i)
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig)
  by_cases hik : i = k
  · subst hik; simpa [toLpLin_apply, mulVec_single, PiLp.single_apply] using hact
  · simpa [toLpLin_apply, mulVec_single, PiLp.single_apply, hik] using hact

private lemma exp_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s] (d : s → ℝ) :
    exp (diagonal fun k : s ↦ (d k : ℂ)) = diagonal fun k : s ↦ Complex.exp (d k : ℂ) := by
  rw [exp_diagonal]; congr 1; funext k
  simpa only [Pi.coe_exp] using (congrFun Complex.exp_eq_exp_ℂ (d k : ℂ)).symm

private lemma isHermitian_real_smul {s : Type*} {A : Matrix s s ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

/-- Unitary matrix whose columns are the vectors of an orthonormal basis `φ`. -/
private def basisUnitary {n : Type*} [Fintype n]
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (φ j).ofLp i

private lemma basisUnitary_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    (basisUnitary φ)ᴴ * basisUnitary φ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ k : n, (basisUnitary φ)ᴴ i k * basisUnitary φ k j = ⟪φ i, φ j⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [basisUnitary, conjTranspose_apply, mul_comm]
  rw [hinner, orthonormal_iff_ite.mp φ.orthonormal i j]

private lemma basisUnitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    basisUnitary φ * (basisUnitary φ)ᴴ = 1 :=
  mul_eq_one_comm.mp (basisUnitary_conjTranspose_mul φ)

private lemma basisUnitary_conjTranspose_mul_basisUnitary {n : Type*} [Fintype n]
    (φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i j : n) :
    ((basisUnitary φ)ᴴ * basisUnitary ψ) i j = ⟪φ i, ψ j⟫_ℂ := by
  rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [basisUnitary, conjTranspose_apply, mul_comm]

end MatrixHelpers

/-! ### Section 2: Transition Probabilities, Effective Action, and Orthonormal Eigenbases -/
section PathIntegralBasics

variable {n : Type*} [Fintype n]

/-- Transition probability `|⟨u, v⟩|²` between two complex Euclidean vectors. -/
def transitionProb (u v : EuclideanSpace ℂ n) : ℝ := ‖⟪u, v⟫_ℂ‖ ^ 2
theorem transitionProb_def (u v : EuclideanSpace ℂ n) :
    transitionProb u v = ‖⟪u, v⟫_ℂ‖ ^ 2 := by rfl
theorem transitionProb_nonneg (u v : EuclideanSpace ℂ n) : 0 ≤ transitionProb u v := sq_nonneg _
theorem transitionProb_symm (u v : EuclideanSpace ℂ n) :
    transitionProb v u = transitionProb u v := by
  rw [transitionProb_def, transitionProb_def, norm_inner_symm]
theorem transitionProb_pos_iff (u v : EuclideanSpace ℂ n) :
    0 < transitionProb u v ↔ ⟪u, v⟫_ℂ ≠ 0 := by
  rw [transitionProb_def, sq_pos_iff, norm_ne_zero_iff]

/-- Overlap polar phase `arg ⟨u, v⟩` between two complex Euclidean vectors. -/
def overlapPhase (u v : EuclideanSpace ℂ n) : ℝ := Complex.arg ⟪u, v⟫_ℂ
theorem overlapPhase_def (u v : EuclideanSpace ℂ n) :
    overlapPhase u v = Complex.arg ⟪u, v⟫_ℂ := by rfl

/-- Polar decomposition `⟨u, v⟩ = √(transitionProb u v) * exp (i * overlapPhase u v)`. -/
theorem inner_eq_sqrt_transitionProb_mul_exp_phase (u v : EuclideanSpace ℂ n) :
    ⟪u, v⟫_ℂ = ((Real.sqrt (transitionProb u v) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (overlapPhase u v : ℂ)) := by
  rw [transitionProb_def, overlapPhase_def, Real.sqrt_sq (norm_nonneg _), mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I ⟪u, v⟫_ℂ).symm

/-- Complex effective action per Trotter step `(iPrev, iCurr, m)` at order `α` and
discretization `N`. -/
def effectiveAction (α : ℝ) (N : ℕ) (p q : n → ℝ) (φ ψ : n → EuclideanSpace ℂ n)
    (iPrev iCurr m : n) : ℂ :=
  (((1 / 2 : ℝ) * Real.log (transitionProb (φ iCurr) (ψ m) * transitionProb (ψ m) (φ iPrev)) +
      ((α - 1) / (N : ℝ)) * Real.log (p iCurr / q m) : ℝ) : ℂ) +
    Complex.I * ((overlapPhase (φ iCurr) (ψ m) - overlapPhase (φ iPrev) (ψ m) : ℝ) : ℂ)

theorem effectiveAction_def (α : ℝ) (N : ℕ) (p q : n → ℝ) (φ ψ : n → EuclideanSpace ℂ n)
    (iPrev iCurr m : n) :
    effectiveAction α N p q φ ψ iPrev iCurr m =
      (((1 / 2 : ℝ) * Real.log (transitionProb (φ iCurr) (ψ m) * transitionProb (ψ m) (φ iPrev)) +
          ((α - 1) / (N : ℝ)) * Real.log (p iCurr / q m) : ℝ) : ℂ) +
        Complex.I * ((overlapPhase (φ iCurr) (ψ m) - overlapPhase (φ iPrev) (ψ m) : ℝ) : ℂ) := by
  rfl

/-- Exact step-factor identity: for nonzero overlaps `⟪φ iCurr, ψ m⟫_ℂ ≠ 0` and
`⟪ψ m, φ iPrev⟫_ℂ ≠ 0`, `exp (effectiveAction ...)` factors into the overlap product
`⟪φ iCurr, ψ m⟫_ℂ * ⟪ψ m, φ iPrev⟫_ℂ` times `exp (((α - 1) / N) * log (p iCurr / q m))`. -/
theorem exp_effectiveAction_eq (α : ℝ) (N : ℕ) {p q : n → ℝ} {φ ψ : n → EuclideanSpace ℂ n}
    {iPrev iCurr m : n} (h1 : ⟪φ iCurr, ψ m⟫_ℂ ≠ 0) (h2 : ⟪ψ m, φ iPrev⟫_ℂ ≠ 0) :
    Complex.exp (effectiveAction α N p q φ ψ iPrev iCurr m) =
      ⟪φ iCurr, ψ m⟫_ℂ * ⟪ψ m, φ iPrev⟫_ℂ *
        Complex.exp ((((α - 1) / (N : ℝ)) * Real.log (p iCurr / q m) : ℝ) : ℂ) := by
  have hP1 : 0 < transitionProb (φ iCurr) (ψ m) := (transitionProb_pos_iff _ _).mpr h1
  have hP2 : 0 < transitionProb (ψ m) (φ iPrev) := (transitionProb_pos_iff _ _).mpr h2
  have hsqrt : Real.exp ((1 / 2 : ℝ) *
      Real.log (transitionProb (φ iCurr) (ψ m) * transitionProb (ψ m) (φ iPrev))) =
      Real.sqrt (transitionProb (φ iCurr) (ψ m)) * Real.sqrt (transitionProb (ψ m) (φ iPrev)) := by
    rw [← Real.sqrt_mul hP1.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hP1 hP2), mul_comm]
  have hconj : ⟪ψ m, φ iPrev⟫_ℂ = ((Real.sqrt (transitionProb (ψ m) (φ iPrev)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (overlapPhase (φ iPrev) (ψ m) : ℂ))) := by
    rw [← inner_conj_symm, inner_eq_sqrt_transitionProb_mul_exp_phase (φ iPrev) (ψ m), map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, transitionProb_symm]
  have hphase : Complex.exp (Complex.I *
        ((overlapPhase (φ iCurr) (ψ m) - overlapPhase (φ iPrev) (ψ m) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (overlapPhase (φ iCurr) (ψ m) : ℂ)) *
        Complex.exp (-(Complex.I * (overlapPhase (φ iPrev) (ψ m) : ℂ))) := by
    rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
  rw [effectiveAction_def, Complex.ofReal_add, Complex.exp_add, Complex.exp_add,
    ← Complex.ofReal_exp, hsqrt, Complex.ofReal_mul, hphase,
    inner_eq_sqrt_transitionProb_mul_exp_phase (φ iCurr) (ψ m), hconj]
  ring

/-- Non-vanishing support and overlap guard for a single Trotter step `(iPrev → m → iCurr)`. -/
def IsActiveStep (p q : n → ℝ) (φ ψ : n → EuclideanSpace ℂ n) (iPrev iCurr m : n) : Prop :=
  0 < p iCurr ∧ 0 < q m ∧ ⟪φ iCurr, ψ m⟫_ℂ ≠ 0 ∧ ⟪ψ m, φ iPrev⟫_ℂ ≠ 0
theorem isActiveStep_def (p q : n → ℝ) (φ ψ : n → EuclideanSpace ℂ n) (iPrev iCurr m : n) :
    IsActiveStep p q φ ψ iPrev iCurr m =
      (0 < p iCurr ∧ 0 < q m ∧ ⟪φ iCurr, ψ m⟫_ℂ ≠ 0 ∧ ⟪ψ m, φ iPrev⟫_ℂ ≠ 0) := by rfl
theorem isActiveStep_iff {p q : n → ℝ} {φ ψ : n → EuclideanSpace ℂ n} {iPrev iCurr m : n} :
    IsActiveStep p q φ ψ iPrev iCurr m ↔
      0 < p iCurr ∧ 0 < q m ∧ ⟪φ iCurr, ψ m⟫_ℂ ≠ 0 ∧ ⟪ψ m, φ iPrev⟫_ℂ ≠ 0 := by rfl

/-- When two orthonormal bases coincide (`φ = ψ`), every active step satisfies `iPrev = m = iCurr`
and its phase increment `overlapPhase (φ iCurr) (ψ m) - overlapPhase (φ iPrev) (ψ m)` vanishes. -/
theorem overlapPhase_sub_eq_zero_of_basis_eq {p q : n → ℝ}
    {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} (hbasis : φ = ψ)
    {iPrev iCurr m : n} (hact : IsActiveStep p q φ ψ iPrev iCurr m) :
    iPrev = m ∧ iCurr = m ∧ overlapPhase (φ iCurr) (ψ m) - overlapPhase (φ iPrev) (ψ m) = 0 := by
  subst hbasis; obtain ⟨_, _, h1, h2⟩ := hact
  have hcurr : iCurr = m := by by_contra hne; exact h1 (by rw [φ.orthonormal.2 hne])
  have hprev : iPrev = m := by by_contra hne; exact h2 (by rw [φ.orthonormal.2 (Ne.symm hne)])
  exact ⟨hprev, hcurr, by rw [hprev, hcurr, sub_self]⟩

/-- Predicate expressing that `(φ, p)` is an orthonormal eigenbasis of `A` with real eigenvalues
`p`: `A *ᵥ (φ i).ofLp = (p i : ℂ) • (φ i).ofLp` for every `i : n`. -/
def IsOrthonormalEigenbasis (A : Matrix n n ℂ)
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p : n → ℝ) : Prop :=
  ∀ i : n, A *ᵥ (φ i).ofLp = (p i : ℂ) • (φ i).ofLp

theorem isOrthonormalEigenbasis_def (A : Matrix n n ℂ)
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p : n → ℝ) :
    IsOrthonormalEigenbasis A φ p = ∀ i : n, A *ᵥ (φ i).ofLp = (p i : ℂ) • (φ i).ofLp := by rfl

theorem isOrthonormalEigenbasis_iff {A : Matrix n n ℂ}
    {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p : n → ℝ} :
    IsOrthonormalEigenbasis A φ p ↔ ∀ i : n, A *ᵥ (φ i).ofLp = (p i : ℂ) • (φ i).ofLp := by rfl

/-- Any Hermitian matrix's canonical `eigenvectorBasis` and `eigenvalues` satisfy
`IsOrthonormalEigenbasis`. -/
theorem isOrthonormalEigenbasis_eigenvectorBasis [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    IsOrthonormalEigenbasis A hA.eigenvectorBasis hA.eigenvalues := fun i ↦ by
  simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i

/-- Eigenvalues of a positive semidefinite matrix in any orthonormal eigenbasis are nonnegative. -/
theorem IsOrthonormalEigenbasis.nonneg_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p : n → ℝ}
    (hφ : IsOrthonormalEigenbasis A φ p) (i : n) : 0 ≤ p i := by
  have hnn := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (φ i).ofLp)
  rw [hφ i, dotProduct_smul, smul_eq_mul] at hnn
  have hnorm1 : star (φ i).ofLp ⬝ᵥ (φ i).ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      φ.norm_eq_one i]; simp
  rw [hnorm1, mul_one, Complex.ofReal_re] at hnn; exact hnn.1

/-- Support inclusion in arbitrary orthonormal eigenbases: if `ker σ ≤ ker ρ`, `⟨φ i, ψ j⟩ ≠ 0`,
and `q j = 0`, then `p i = 0`. -/
theorem IsOrthonormalEigenbasis.eigenvalue_eq_zero_of_inner_ne_zero
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (_hσ : σ.IsHermitian)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q)
    {i j : n} (hij : ⟪φ i, ψ j⟫_ℂ ≠ 0) (hq : q j = 0) : p i = 0 := by
  have hσψ : σ *ᵥ (ψ j).ofLp = 0 := by rw [hψ j, hq, Complex.ofReal_zero, zero_smul]
  have hρψ : ρ *ᵥ (ψ j).ofLp = 0 := hker hσψ
  have hdot : star (φ i).ofLp ⬝ᵥ (ρ *ᵥ (ψ j).ofLp) = 0 := by rw [hρψ, dotProduct_zero]
  have hsym : star (φ i).ofLp ⬝ᵥ (ρ *ᵥ (ψ j).ofLp) = (p i : ℂ) * ⟪φ i, ψ j⟫_ℂ := by
    calc star (φ i).ofLp ⬝ᵥ (ρ *ᵥ (ψ j).ofLp)
        = (star (φ i).ofLp ᵥ* ρ) ⬝ᵥ (ψ j).ofLp := dotProduct_mulVec _ _ _
      _ = star (ρ *ᵥ (φ i).ofLp) ⬝ᵥ (ψ j).ofLp := by
          rw [star_mulVec, hρ.eq]
      _ = star ((p i : ℂ) • (φ i).ofLp) ⬝ᵥ (ψ j).ofLp := by rw [hφ i]
      _ = (p i : ℂ) * (star (φ i).ofLp ⬝ᵥ (ψ j).ofLp) := by
          rw [star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
      _ = (p i : ℂ) * ⟪φ i, ψ j⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hsym] at hdot
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_right hij)

/-- Any two commuting Hermitian matrices admit a simultaneous orthonormal eigenbasis `(φ, p, q)`. -/
theorem exists_common_isOrthonormalEigenbasis_of_commute {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hcomm : ρ * σ = σ * ρ) :
    ∃ (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ),
      IsOrthonormalEigenbasis ρ φ p ∧ IsOrthonormalEigenbasis σ φ q := by
  classical
  let A : Bool → Matrix n n ℂ := fun b ↦ if b then ρ else σ
  have hnorm : ∀ b : Bool, IsStarNormal (A b) := fun b ↦ by
    cases b
    · have : IsStarNormal σ := ⟨by change Commute σᴴ σ; rw [hσ.eq]⟩
      simpa [A] using this
    · have : IsStarNormal ρ := ⟨by change Commute ρᴴ ρ; rw [hρ.eq]⟩
      simpa [A] using this
  have hC : Pairwise (fun b₁ b₂ : Bool ↦ Commute (A b₁) (A b₂)) := by
    intro b₁ b₂ _
    cases b₁ <;> cases b₂
    · exact Commute.refl _
    · exact hcomm.symm
    · exact hcomm
    · exact Commute.refl _
  obtain ⟨U, hU, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal A hnorm hC
  have hU_mul : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hU_star_mul : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hdiag (b : Bool) : A b * U = U * diagonal (d b) := by
    calc A b * U = (U * star U) * (A b * U) := by rw [hU_mul, Matrix.one_mul]
      _ = U * (star U * A b * U) := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (d b) := by rw [hd b]
  let v : n → EuclideanSpace ℂ n := fun j ↦ WithLp.toLp 2 (fun i ↦ U i j)
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hij := congr_fun₂ hU_star_mul i j
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    simpa [v, Matrix.star_apply, mul_comm] using hij
  let φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hcard : Fintype.card n = Module.finrank ℂ (EuclideanSpace ℂ n) := by
        simp [finrank_euclideanSpace]
      have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
        rcases isEmpty_or_nonempty n with hempty | hne
        · ext x; simp only [Submodule.mem_top, iff_true]
          have hx0 : x = 0 := PiLp.ext fun i ↦ (isEmptyElim i)
          rw [hx0]; exact Submodule.zero_mem _
        · exact horth.linearIndependent.span_eq_top_of_card_eq_finrank hcard
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  have hφ_apply (j : n) : φ j = v j := by simp [φ]
  have hmul_v (b : Bool) (j : n) : A b *ᵥ (v j).ofLp = d b j • (v j).ofLp := by
    ext i
    have hij := congr_fun₂ (hdiag b) i j
    rw [Matrix.mul_diagonal] at hij
    simpa [v, mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hij
  have him (b : Bool) (hb : (A b).IsHermitian) (j : n) : (d b j).im = 0 := by
    have hself : star (d b j) = d b j := by
      have h1 : star (v j).ofLp ⬝ᵥ (A b *ᵥ (v j).ofLp) = d b j := by
        rw [hmul_v b j, dotProduct_smul, smul_eq_mul]
        have hnorm1 : star (v j).ofLp ⬝ᵥ (v j).ofLp = 1 := by
          rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
            inner_self_eq_norm_sq_to_K, horth.1 j]; simp
        rw [hnorm1, mul_one]
      have h2 : star (star (v j).ofLp ⬝ᵥ (A b *ᵥ (v j).ofLp)) =
          star (v j).ofLp ⬝ᵥ (A b *ᵥ (v j).ofLp) := by
        calc star (star (v j).ofLp ⬝ᵥ (A b *ᵥ (v j).ofLp))
            = (v j).ofLp ⬝ᵥ (star (v j).ofLp ᵥ* (A b)ᴴ) := by
              rw [star_dotProduct, star_star, star_mulVec, dotProduct_comm]
          _ = (star (v j).ofLp ᵥ* A b) ⬝ᵥ (v j).ofLp := by rw [hb.eq, dotProduct_comm]
          _ = star (v j).ofLp ⬝ᵥ (A b *ᵥ (v j).ofLp) := (dotProduct_mulVec _ _ _).symm
      rwa [h1] at h2
    exact Complex.conj_eq_iff_im.mp hself
  refine ⟨φ, fun j ↦ (d true j).re, fun j ↦ (d false j).re, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hφ_apply, show ((d true j).re : ℂ) = d true j from Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (him true hρ j))]
    exact hmul_v true j
  · rw [hφ_apply, show ((d false j).re : ℂ) = d false j from Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (him false hσ j))]
    exact hmul_v false j

end PathIntegralBasics

/-! ### Section 3: Path-Integral-Like Representation for Arbitrary Orthonormal Eigenbases -/
section PathIntegral

variable {n : Type*} [Fintype n]

/-- Discrete cyclic path-integral sum at Trotter order `N` for arbitrary orthonormal eigenbases
`(φ, p)` of `ρ` and `(ψ, q)` of `σ`: sum over active cyclic trajectories `(i, m)` (`i_N = i_0`) of
`p_{i_0} * exp (∑ β, effectiveAction ...)` for `N ≥ 1` (and `1` at `N = 0`). -/
def pathIntegralSumOfBasis (α : ℝ) (p q : n → ℝ)
    (φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (N : ℕ) : ℂ :=
  if hN : 0 < N then
    ∑ im : (Fin N → n) × (Fin N → n),
      let _ := Classical.propDecidable (∀ β : Fin N, IsActiveStep p q φ ψ
        (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β))
      if ∀ β : Fin N, IsActiveStep p q φ ψ
          (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β) then
        (p (im.1 ⟨0, hN⟩) : ℂ) *
          Complex.exp (∑ β : Fin N, effectiveAction α N p q φ ψ
            (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β))
      else 0
  else 1

theorem pathIntegralSumOfBasis_def (α : ℝ) (p q : n → ℝ)
    (φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (N : ℕ) :
    pathIntegralSumOfBasis α p q φ ψ N =
      if hN : 0 < N then
        ∑ im : (Fin N → n) × (Fin N → n),
          let _ := Classical.propDecidable (∀ β : Fin N, IsActiveStep p q φ ψ
            (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β))
          if ∀ β : Fin N, IsActiveStep p q φ ψ
              (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β) then
            (p (im.1 ⟨0, hN⟩) : ℂ) *
              Complex.exp (∑ β : Fin N, effectiveAction α N p q φ ψ
                (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β))
          else 0
      else 1 := by rfl

@[simp] theorem pathIntegralSumOfBasis_zero (α : ℝ) (p q : n → ℝ)
    (φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    pathIntegralSumOfBasis α p q φ ψ 0 = 1 := by simp [pathIntegralSumOfBasis_def]

/-- Canonical-eigenbasis specialization of `pathIntegralSumOfBasis` using `hρ.eigenvectorBasis`
and `hσ.eigenvectorBasis`. -/
def pathIntegralSum [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (N : ℕ) : ℂ :=
  pathIntegralSumOfBasis α hρ.eigenvalues hσ.eigenvalues hρ.eigenvectorBasis hσ.eigenvectorBasis N

theorem pathIntegralSum_def [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (N : ℕ) :
    pathIntegralSum α hρ hσ N =
      pathIntegralSumOfBasis α hρ.eigenvalues hσ.eigenvalues
        hρ.eigenvectorBasis hσ.eigenvectorBasis N := by rfl

@[simp] theorem pathIntegralSum_zero [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : pathIntegralSum α hρ hσ 0 = 1 := by
  simp [pathIntegralSum_def]

private lemma pathIntegralSumOfBasis_eq_filter_sum (α : ℝ) (p q : n → ℝ)
    (φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) {N : ℕ} (hN : 0 < N)
    [DecidablePred fun im : (Fin N → n) × (Fin N → n) ↦
      ∀ β : Fin N, IsActiveStep p q φ ψ
        (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β)] :
    pathIntegralSumOfBasis α p q φ ψ N =
      ∑ im ∈ Finset.univ.filter (fun im : (Fin N → n) × (Fin N → n) ↦
          ∀ β : Fin N, IsActiveStep p q φ ψ
            (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β)),
        (p (im.1 ⟨0, hN⟩) : ℂ) *
          Complex.exp (∑ β : Fin N, effectiveAction α N p q φ ψ
            (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β)) := by
  simp only [pathIntegralSumOfBasis_def, hN, ↓reduceDIte, Finset.sum_filter]
  exact Finset.sum_congr rfl fun im _ ↦ by
    by_cases h : ∀ β : Fin N, IsActiveStep p q φ ψ
      (im.1 β) (im.1 ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (im.2 β) <;>
      simp only [h]

private def extPath {s : Type*} (a b : s) {r : ℕ} (f : Fin r → s) : Fin (r + 2) → s :=
  Fin.cons (α := fun _ ↦ s) b (Fin.snoc (α := fun _ ↦ s) f a)

private lemma matrix_pow_succ_apply {s : Type*} [Fintype s] [DecidableEq s] (M : Matrix s s ℂ) :
    ∀ (r : ℕ) (a b : s), (M ^ (r + 1)) a b =
      ∑ f : Fin r → s, ∏ β : Fin (r + 1), M (extPath a b f β.succ) (extPath a b f β.castSucc) := by
  intro r
  induction r with
  | zero =>
    intro a b
    have h0 : extPath a b Fin.elim0 (Fin.succ 0) = a := by simp [extPath, Fin.snoc]
    rw [pow_one, Fintype.sum_eq_single Fin.elim0 (fun f hf ↦ (hf (funext fun x ↦ x.elim0)).elim),
      Fin.prod_univ_one, h0]; rfl
  | succ r ih =>
    intro a b
    rw [pow_succ', Matrix.mul_apply]; simp_rw [ih, Finset.mul_sum]
    let e : (s × (Fin r → s)) ≃ (Fin (r + 1) → s) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ s) p.2 p.1
        invFun := fun f ↦ (f (Fin.last r), Fin.init f)
        left_inv := fun ⟨c, g⟩ ↦ Prod.ext (by simp) (by ext j; simp [Fin.init])
        right_inv := fun f ↦ by simp }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨c, g⟩ _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · have h1 : extPath a b (e (c, g)) (Fin.last (r + 1)).succ = a := by simp [extPath]
      have h2 : extPath a b (e (c, g)) (Fin.last (r + 1)).castSucc = c := by
        change Fin.snoc (α := fun _ ↦ s) (Fin.snoc (α := fun _ ↦ s) g c) a
          (Fin.last r).castSucc = c
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h1, h2]
    · refine Finset.prod_congr rfl fun β _ ↦ ?_
      have h1 : extPath a b (e (c, g)) β.castSucc.castSucc = extPath c b g β.castSucc := by
        cases β using Fin.cases with
        | zero => simp [extPath]
        | succ j =>
          change Fin.snoc (α := fun _ ↦ s) (Fin.snoc (α := fun _ ↦ s) g c) a
            j.castSucc.castSucc = Fin.snoc (α := fun _ ↦ s) g c j.castSucc
          rw [Fin.snoc_castSucc]
      have h2 : extPath a b (e (c, g)) β.castSucc.succ = extPath c b g β.succ := by
        change Fin.snoc (α := fun _ ↦ s) (Fin.snoc (α := fun _ ↦ s) g c) a β.castSucc =
          Fin.snoc (α := fun _ ↦ s) g c β
        rw [Fin.snoc_castSucc]
      rw [h1, h2]

private lemma trace_diagonal_mul_pow {s : Type*} [Fintype s] [DecidableEq s]
    (d : s → ℂ) (M : Matrix s s ℂ) {N : ℕ} (hN : 0 < N) :
    (diagonal d * M ^ N).trace =
      ∑ k : Fin N → s, d (k ⟨0, hN⟩) *
        ∏ β : Fin N, M (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (k β) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, diagonal_mul, matrix_pow_succ_apply, Finset.mul_sum]
  let e : (s × (Fin r → s)) ≃ (Fin (r + 1) → s) :=
    { toFun := fun p ↦ Fin.cons (α := fun _ ↦ s) p.1 p.2
      invFun := fun k ↦ (k 0, Fin.tail k)
      left_inv := fun ⟨a, f⟩ ↦ Prod.ext (by simp) (by ext j; simp)
      right_inv := fun k ↦ by simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨a, f⟩ _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun β _ ↦ ?_
  have hprev : extPath a a f β.castSucc = e (a, f) β := by
    cases β using Fin.cases with
    | zero => simp [extPath, e]
    | succ j =>
      change Fin.snoc (α := fun _ ↦ s) f a j.castSucc = f j; rw [Fin.snoc_castSucc]
  have hcurr : extPath a a f β.succ =
      e (a, f) ⟨(β.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ := by
    by_cases hlt : β.1 < r
    · have hidx : (⟨(β.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ : Fin (r + 1)) =
          Fin.succ ⟨β.1, hlt⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
      rw [hidx]; change Fin.snoc (α := fun _ ↦ s) f a (Fin.castSucc ⟨β.1, hlt⟩) = f ⟨β.1, hlt⟩
      rw [Fin.snoc_castSucc]
    · have heq : β = Fin.last r := by ext; simp only [Fin.val_last]; omega
      subst heq
      have hidx : (⟨((Fin.last r).1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ : Fin (r + 1)) =
          0 := by ext; exact Nat.mod_self _
      rw [hidx]; simp [extPath, e]
  rw [hprev, hcurr]

private lemma basisUnitary_conj_eq_diagonal [DecidableEq n] {A : Matrix n n ℂ}
    {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p : n → ℝ}
    (hφ : IsOrthonormalEigenbasis A φ p) :
    (basisUnitary φ)ᴴ * A * basisUnitary φ = diagonal fun i : n ↦ (p i : ℂ) := by
  have hmul : A * basisUnitary φ = basisUnitary φ * diagonal fun i : n ↦ (p i : ℂ) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simpa [basisUnitary, mulVec, dotProduct, Matrix.mul_apply, mul_comm] using congrFun (hφ j) i
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, basisUnitary_conjTranspose_mul, Matrix.one_mul]

private lemma matrix_eq_basisUnitary_mul_diagonal [DecidableEq n] {A : Matrix n n ℂ}
    {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p : n → ℝ}
    (hφ : IsOrthonormalEigenbasis A φ p) :
    A = basisUnitary φ * diagonal (fun i : n ↦ (p i : ℂ)) * (basisUnitary φ)ᴴ := by
  rw [← basisUnitary_conj_eq_diagonal hφ]
  calc A = (basisUnitary φ * (basisUnitary φ)ᴴ) * A * (basisUnitary φ * (basisUnitary φ)ᴴ) := by
        rw [basisUnitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
    _ = basisUnitary φ * ((basisUnitary φ)ᴴ * A * basisUnitary φ) * (basisUnitary φ)ᴴ := by
        simp only [Matrix.mul_assoc]

private def basisSupportIsometry (p : n → ℝ)
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    Matrix n { i : n // 0 < p i } ℂ :=
  (basisUnitary φ).submatrix id Subtype.val

private lemma basisSupportIsometry_conjTranspose_mul [DecidableEq n] (p : n → ℝ)
    (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    (basisSupportIsometry p φ)ᴴ * basisSupportIsometry p φ = 1 := by
  ext i j
  have hij := congr_fun₂ (basisUnitary_conjTranspose_mul φ) i.1 j.1
  simpa [basisSupportIsometry, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    Subtype.ext_iff] using hij

private lemma basisSupportIsometry_conj_self [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) :
    basisSupportIsometry p φ * (diagonal fun k : { i : n // 0 < p i } ↦ (p k.1 : ℂ)) *
      (basisSupportIsometry p φ)ᴴ = ρ := by
  have hρ_eq := matrix_eq_basisUnitary_mul_diagonal hφ
  rw [hρ_eq]; ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsub : ∀ x : { i : n // 0 < p i },
      (basisSupportIsometry p φ * diagonal fun k : { i : n // 0 < p i } ↦ (p k.1 : ℂ)) a x *
        (basisSupportIsometry p φ)ᴴ x b =
      basisUnitary φ a x.1 * (p x.1 : ℂ) * star (basisUnitary φ b x.1) := fun x ↦ by
    rw [Matrix.mul_diagonal, conjTranspose_apply, basisSupportIsometry, submatrix_apply,
      submatrix_apply, id_eq, id_eq]
  have hfull : ∀ x : n,
      (basisUnitary φ * diagonal fun i : n ↦ (p i : ℂ)) a x * (basisUnitary φ)ᴴ x b =
      basisUnitary φ a x * (p x : ℂ) * star (basisUnitary φ b x) := fun x ↦ by
    rw [Matrix.mul_diagonal, conjTranspose_apply]
  simp_rw [hsub, hfull]
  let f : n → ℂ := fun i ↦ basisUnitary φ a i * (p i : ℂ) * star (basisUnitary φ b i)
  change ∑ x : { i : n // 0 < p i }, f x.1 = ∑ i : n, f i
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : n ↦ 0 < p i)
    (fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hp
  · rfl
  · have hp0 : p i = 0 := le_antisymm (not_lt.mp hp) (hφ.nonneg_of_posSemidef hρ i)
    simp [f, hp0]

private lemma basisSupportIsometry_mul_conjTranspose_eq_supportProj [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {p : n → ℝ} (hφ : IsOrthonormalEigenbasis ρ φ p) :
    basisSupportIsometry p φ * (basisSupportIsometry p φ)ᴴ =
      supportIsometry hρ * (supportIsometry hρ)ᴴ := by
  let V := basisSupportIsometry p φ
  let D : Matrix { i : n // 0 < p i } { i : n // 0 < p i } ℂ :=
    diagonal fun k ↦ (p k.1 : ℂ)
  have hV : Vᴴ * V = 1 := basisSupportIsometry_conjTranspose_mul p φ
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro k; exact Complex.zero_lt_real.mpr k.2
  have hcfc_ind : ∀ {k : Type _} [Fintype k] [DecidableEq k] {W : Matrix n k ℂ}
      {A : Matrix k k ℂ}, Wᴴ * W = 1 → A.PosDef →
      W * Wᴴ = cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) (W * A * Wᴴ) := by
    intro k _ _ W A hW hA
    have hA1 : cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) A = 1 := by
      rw [cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun x hx ↦ by
          have hne : x ≠ 0 := ((isStrictlyPositive_iff_posDef.mpr hA).spectrum_pos hx).ne'
          simp [hne],
        cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint]
    rw [cfc_conj_of_conjTranspose_mul_self hW (by simp) A, hA1, Matrix.mul_one]
  calc basisSupportIsometry p φ * (basisSupportIsometry p φ)ᴴ
      = cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) (V * D * Vᴴ) := hcfc_ind hV hD
    _ = cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) ρ := by
        rw [basisSupportIsometry_conj_self hρ hφ]
    _ = cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1)
          (supportIsometry hρ * supportState hρ * (supportIsometry hρ)ᴴ) := by
        rw [supportIsometry_conj_supportState hρ]
    _ = supportIsometry hρ * (supportIsometry hρ)ᴴ :=
        (hcfc_ind (conjTranspose_mul_supportIsometry hρ) (posDef_supportState hρ)).symm

private lemma trotterStepOfBasis_apply [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q) (α : ℝ) (N : ℕ)
    (kCurr kPrev : { i : n // 0 < p i }) :
    let V := basisSupportIsometry p φ
    let D : Matrix { i : n // 0 < p i } { i : n // 0 < p i } ℂ := diagonal fun k ↦ (p k.1 : ℂ)
    (exp (((α - 1) / (N : ℝ)) • cfc Real.log D) *
      (Vᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * V)) kCurr kPrev =
      ∑ m : n,
        let _ := Classical.propDecidable (IsActiveStep p q φ ψ kPrev.1 kCurr.1 m)
        if IsActiveStep p q φ ψ kPrev.1 kCurr.1 m then
          Complex.exp (effectiveAction α N p q φ ψ kPrev.1 kCurr.1 m)
        else 0 := by
  classical
  intro V D
  set t : ℝ := (α - 1) / (N : ℝ)
  have hA : exp (t • cfc Real.log D) =
      diagonal fun k : { i : n // 0 < p i } ↦
        Complex.exp ((t * Real.log (p k.1) : ℝ) : ℂ) := by
    rw [cfc_diagonal_ofReal,
      show t • diagonal (fun k : { i : n // 0 < p i } ↦ (Real.log (p k.1) : ℂ)) =
        diagonal fun k : { i : n // 0 < p i } ↦ ((t * Real.log (p k.1) : ℝ) : ℂ) by
        ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul], exp_diagonal_ofReal]
  set Uσ : Matrix n n ℂ := basisUnitary ψ
  have hU1 : (Uσᴴ)ᴴ * Uσᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact basisUnitary_mul_conjTranspose ψ
  have hU2 : Uσᴴ * (Uσᴴ)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact basisUnitary_conjTranspose_mul ψ
  have hB : exp (-t • cfc Real.log σ) = Uσ *
      diagonal (fun m : n ↦ Complex.exp ((-t * Real.log (q m) : ℝ) : ℂ)) * Uσᴴ := by
    have hlogσ : -t • cfc Real.log σ =
        (Uσᴴ)ᴴ * diagonal (fun m : n ↦ ((-t * Real.log (q m) : ℝ) : ℂ)) * Uσᴴ := by
      have hcfcσ : cfc Real.log σ = Uσ * diagonal (fun m : n ↦ (Real.log (q m) : ℂ)) * Uσᴴ := by
        have h1 := cfc_conj_of_unitary (basisUnitary_conjTranspose_mul ψ)
          (basisUnitary_mul_conjTranspose ψ) hρσ.isDensityMatrix_right.isHermitian Real.log
        rw [basisUnitary_conj_eq_diagonal hψ, cfc_diagonal_ofReal] at h1
        calc cfc Real.log σ = (Uσ * Uσᴴ) * cfc Real.log σ * (Uσ * Uσᴴ) := by
              rw [basisUnitary_mul_conjTranspose ψ, Matrix.one_mul, Matrix.mul_one]
          _ = Uσ * (Uσᴴ * cfc Real.log σ * Uσ) * Uσᴴ := by simp only [Matrix.mul_assoc]
          _ = Uσ * diagonal (fun m : n ↦ (Real.log (q m) : ℂ)) * Uσᴴ := by rw [← h1]
      rw [hcfcσ, conjTranspose_conjTranspose, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
    rw [hlogσ, exp_conj_of_unitary hU1 hU2, conjTranspose_conjTranspose]
    congr 2; exact exp_diagonal_ofReal (fun m : n ↦ -t * Real.log (q m))
  have hVU : ∀ (k : { i : n // 0 < p i }) (m : n), (Vᴴ * Uσ) k m = ⟪φ k.1, ψ m⟫_ℂ := fun k m ↦ by
    simpa [V, Uσ, basisSupportIsometry, Matrix.mul_apply, conjTranspose_apply] using
      basisUnitary_conjTranspose_mul_basisUnitary φ ψ k.1 m
  have hUV : ∀ (m : n) (k : { i : n // 0 < p i }), (Uσᴴ * V) m k = ⟪ψ m, φ k.1⟫_ℂ := fun m k ↦ by
    simpa [V, Uσ, basisSupportIsometry, Matrix.mul_apply, conjTranspose_apply] using
      basisUnitary_conjTranspose_mul_basisUnitary ψ φ m k.1
  rw [hA, hB, diagonal_mul,
    show Vᴴ * (Uσ * diagonal (fun m : n ↦
        Complex.exp ((-t * Real.log (q m) : ℝ) : ℂ)) * Uσᴴ) * V =
      (Vᴴ * Uσ) * diagonal (fun m : n ↦
        Complex.exp ((-t * Real.log (q m) : ℝ) : ℂ)) * (Uσᴴ * V) by simp only [Matrix.mul_assoc],
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_diagonal, hVU, hUV]
  by_cases hact : IsActiveStep p q φ ψ kPrev.1 kCurr.1 m
  · simp only [hact, ↓reduceIte]
    obtain ⟨hp, hq, h1, h2⟩ := hact
    rw [exp_effectiveAction_eq α N h1 h2, Real.log_div hp.ne' hq.ne']
    have hexp : Complex.exp ((t * Real.log (p kCurr.1) : ℝ) : ℂ) *
        Complex.exp ((-t * Real.log (q m) : ℝ) : ℂ) =
        Complex.exp ((t * (Real.log (p kCurr.1) - Real.log (q m)) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.ofReal_add]; congr 2; ring
    rw [← hexp]; ring
  · simp only [hact, ↓reduceIte]
    have hzero : ⟪φ kCurr.1, ψ m⟫_ℂ = 0 ∨ ⟪ψ m, φ kPrev.1⟫_ℂ = 0 := by
      by_contra hne; push Not at hne
      have hq : 0 < q m :=
        lt_of_le_of_ne (hψ.nonneg_of_posSemidef hρσ.isDensityMatrix_right.posSemidef m) fun h0 ↦
          kCurr.2.ne' (hφ.eigenvalue_eq_zero_of_inner_ne_zero hρσ.isDensityMatrix_left.isHermitian
            hρσ.isDensityMatrix_right.isHermitian hρσ.ker_le hψ hne.1 h0.symm)
      exact hact ⟨kCurr.2, hq, hne.1, hne.2⟩
    rcases hzero with h0 | h0 <;> simp [h0]

/-- Exact finite-`N` matrix-trace identity expressing `pathIntegralSumOfBasis` as the trace of the
compressed state times the `N`-th power of the Trotter step operator on `supp(ρ)`. -/
theorem pathIntegralSumOfBasis_eq_trace_pow [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q)
    {N : ℕ} (hN : 0 < N) :
    let hρ_psd := hρσ.isDensityMatrix_left.posSemidef
    pathIntegralSumOfBasis α p q φ ψ N =
      (supportState hρ_psd *
        (exp (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) *
          ((supportIsometry hρ_psd)ᴴ *
            exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) *
            supportIsometry hρ_psd)) ^ N).trace := by
  classical
  intro hρ_psd
  let V := basisSupportIsometry p φ
  let D : Matrix { i : n // 0 < p i } { i : n // 0 < p i } ℂ := diagonal fun k ↦ (p k.1 : ℂ)
  have hbasis_trace : pathIntegralSumOfBasis α p q φ ψ N =
      (D * (exp (((α - 1) / (N : ℝ)) • cfc Real.log D) *
        (Vᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * V)) ^ N).trace := by
    let next : Fin N → Fin N := fun β ↦ ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩
    rw [trace_diagonal_mul_pow _ _ hN]
    have hstep (k : Fin N → { i : n // 0 < p i }) :
        (p (k ⟨0, hN⟩).1 : ℂ) *
          ∏ β : Fin N, (exp (((α - 1) / (N : ℝ)) • cfc Real.log D) *
            (Vᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * V))
              (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (k β) =
        ∑ m : Fin N → n, (p (k ⟨0, hN⟩).1 : ℂ) *
          ∏ β : Fin N,
            (let _ := Classical.propDecidable (IsActiveStep p q φ ψ
              (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β))
            if IsActiveStep p q φ ψ (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β) then
              Complex.exp (effectiveAction α N p q φ ψ
                (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β))
            else 0) := by
      rw [← Finset.mul_sum]; congr 1
      let g : Fin N → n → ℂ := fun β m ↦
        let _ := Classical.propDecidable (IsActiveStep p q φ ψ
          (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 m)
        if IsActiveStep p q φ ψ (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 m then
          Complex.exp (effectiveAction α N p q φ ψ
            (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 m)
        else 0
      calc ∏ β : Fin N, (exp (((α - 1) / (N : ℝ)) • cfc Real.log D) *
              (Vᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * V))
                (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (k β)
          = ∏ β : Fin N, ∑ m : n, g β m := Finset.prod_congr rfl fun β _ ↦
              trotterStepOfBasis_apply hρσ hφ hψ α N (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩) (k β)
        _ = ∑ m : Fin N → n, ∏ β : Fin N, g β (m β) := Fintype.prod_sum g
    have hprod_ite (k : Fin N → { i : n // 0 < p i }) (m : Fin N → n) :
        (p (k ⟨0, hN⟩).1 : ℂ) *
          ∏ β : Fin N,
            (let _ := Classical.propDecidable (IsActiveStep p q φ ψ
              (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β))
            if IsActiveStep p q φ ψ (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β) then
              Complex.exp (effectiveAction α N p q φ ψ
                (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β))
            else 0) =
        if ∀ β : Fin N, IsActiveStep p q φ ψ
            (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β) then
          (p (k ⟨0, hN⟩).1 : ℂ) *
            Complex.exp (∑ β : Fin N, effectiveAction α N p q φ ψ
              (k β).1 (k ⟨(β.1 + 1) % N, Nat.mod_lt _ hN⟩).1 (m β))
        else 0 := by
      split_ifs with hall
      · rw [Complex.exp_sum]; congr 1
        exact Finset.prod_congr rfl fun β _ ↦ by simp only [hall β, ↓reduceIte]
      · push Not at hall; obtain ⟨β₀, hβ₀⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ β₀) (by simp only [hβ₀, ↓reduceIte]), mul_zero]
    rw [pathIntegralSumOfBasis_eq_filter_sum α p q φ ψ hN]
    symm
    refine (Finset.sum_congr rfl fun k _ ↦ (hstep k).trans
      (Finset.sum_congr rfl fun m _ ↦ hprod_ite k m)).trans ?_
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun km _ ↦ (fun β ↦ (km.1 β).1, km.2)) ?_ ?_ ?_ ?_
    · intro km hkm; simpa [Finset.mem_filter, next] using hkm
    · intro km₁ _ km₂ _ h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext (funext fun β ↦ Subtype.ext (congrFun h1 β)) h2
    · intro im him
      have hact := (Finset.mem_filter.mp him).2
      have hpos : ∀ γ : Fin N, 0 < p (im.1 γ) := fun γ ↦ by
        let prev : Fin N := ⟨(γ.1 + N - 1) % N, Nat.mod_lt _ hN⟩
        have hnext : next prev = γ := by
          ext; dsimp [next, prev]
          rcases eq_or_ne γ.1 0 with h0 | hne
          · have hlt : N - 1 < N := by omega
            rw [h0, zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hN, Nat.mod_self]
          · have h1 : γ.1 + N - 1 = N + (γ.1 - 1) := by omega
            have hlt : γ.1 - 1 < N := by omega
            have hge : 1 ≤ γ.1 := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hge,
              Nat.mod_eq_of_lt γ.2]
        have h : 0 < p (im.1 (next prev)) := (hact prev).1
        rwa [hnext] at h
      exact ⟨(fun γ ↦ ⟨im.1 γ, hpos γ⟩, im.2), by simpa [Finset.mem_filter, next] using hact, rfl⟩
    · intro _ _; rfl
  rw [hbasis_trace]
  set W := supportIsometry hρ_psd
  have hV : Vᴴ * V = 1 := basisSupportIsometry_conjTranspose_mul p φ
  have hW : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hρ_psd
  have hproj : V * Vᴴ = W * Wᴴ := basisSupportIsometry_mul_conjTranspose_eq_supportProj hρ_psd hφ
  set U : Matrix (SupportIdx hρ_psd) { i : n // 0 < p i } ℂ := Wᴴ * V
  have hU1 : Uᴴ * U = 1 := by
    calc Uᴴ * U = Vᴴ * (W * Wᴴ) * V := by
          simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Vᴴ * V) * (Vᴴ * V) := by rw [← hproj]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.one_mul]
  have hU2 : U * Uᴴ = 1 := by
    calc U * Uᴴ = Wᴴ * (V * Vᴴ) * W := by
          simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Wᴴ * W) * (Wᴴ * W) := by rw [hproj]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.one_mul]
  have hWU : W * U = V := by
    calc W * U = (W * Wᴴ) * V := by simp only [U, Matrix.mul_assoc]
      _ = V * (Vᴴ * V) := by rw [← hproj, Matrix.mul_assoc]
      _ = V := by rw [hV, Matrix.mul_one]
  have hD_eq : D = Uᴴ * supportState hρ_psd * U := by
    symm
    calc Uᴴ * supportState hρ_psd * U
        = Vᴴ * (W * supportState hρ_psd * Wᴴ) * V := by
          simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vᴴ * (V * D * Vᴴ) * V := by
          rw [supportIsometry_conj_supportState hρ_psd, ← basisSupportIsometry_conj_self hρ_psd hφ]
      _ = (Vᴴ * V) * D * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  set M_S := exp (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) *
    (Wᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * W)
  have hM_eq : exp (((α - 1) / (N : ℝ)) • cfc Real.log D) *
      (Vᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * V) = Uᴴ * M_S * U := by
    have hlogD : cfc Real.log D = Uᴴ * cfc Real.log (supportState hρ_psd) * U := by
      rw [hD_eq]
      exact cfc_conj_of_unitary hU1 hU2 (posDef_supportState hρ_psd).isHermitian Real.log
    have hexpD : exp (((α - 1) / (N : ℝ)) • cfc Real.log D) =
        Uᴴ * exp (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) * U := by
      rw [hlogD, show ((α - 1) / (N : ℝ)) • (Uᴴ * cfc Real.log (supportState hρ_psd) * U) =
          Uᴴ * (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) * U by
        simp only [Matrix.mul_smul, Matrix.smul_mul]]
      exact exp_conj_of_unitary hU1 hU2 _
    have hVσV : Vᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * V =
        Uᴴ * (Wᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * W) * U := by
      rw [← hWU, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hexpD, hVσV]
    calc Uᴴ * exp (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) * U *
          (Uᴴ * (Wᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * W) * U)
        = Uᴴ * exp (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) * (U * Uᴴ) *
            (Wᴴ * exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) * W) * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * M_S * U := by rw [hU2, Matrix.mul_one]; simp only [M_S, Matrix.mul_assoc]
  have hpow : ∀ k : ℕ, (Uᴴ * M_S * U) ^ k = Uᴴ * M_S ^ k * U := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU1]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc Uᴴ * M_S ^ k * U * (Uᴴ * M_S * U) = Uᴴ * M_S ^ k * (U * Uᴴ) * M_S * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᴴ * (M_S ^ k * M_S) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hM_eq, hD_eq, hpow N]
  calc (Uᴴ * supportState hρ_psd * U * (Uᴴ * M_S ^ N * U)).trace
      = (U * (Uᴴ * supportState hρ_psd * (U * Uᴴ) * M_S ^ N)).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm _ U]; simp only [Matrix.mul_assoc]
    _ = (supportState hρ_psd * M_S ^ N).trace := by
        rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]

/-- The discrete cyclic path-integral sum for any orthonormal eigenbases `(φ, p)` of `ρ` and
`(ψ, q)` of `σ` converges to `cuQGenFun ρ σ (α - 1)` as `N → ∞`. -/
theorem tendsto_pathIntegralSumOfBasis [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q) :
    Tendsto (fun N ↦ pathIntegralSumOfBasis α p q φ ψ N)
      atTop (𝓝 (cuQGenFun ρ σ (α - 1) : ℂ)) := by
  open scoped Matrix.Norms.L2Operator in
  let hρ_psd := hρσ.isDensityMatrix_left.posSemidef
  let V := supportIsometry hρ_psd
  let A := (α - 1) • cfc Real.log (supportState hρ_psd)
  let B := -((α - 1) • cfc Real.log σ)
  let _ : NormedAlgebra ℝ (Matrix (SupportIdx hρ_psd) (SupportIdx hρ_psd) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let f : ℝ → Matrix (SupportIdx hρ_psd) (SupportIdx hρ_psd) ℂ :=
    fun t ↦ exp (t • A) * (Vᴴ * exp (t • B) * V)
  let conjL : Matrix n n ℂ →L[ℝ] Matrix (SupportIdx hρ_psd) (SupportIdx hρ_psd) ℂ :=
    { toFun := fun X ↦ Vᴴ * X * V
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have hderiv : HasDerivAt f ((α - 1) • supportRelSurprisal hρ_psd σ) 0 := by
    have hA : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
      simpa only [zero_smul, exp_zero, Matrix.one_mul] using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
    have hB : HasDerivAt (fun t : ℝ ↦ Vᴴ * exp (t • B) * V) (Vᴴ * B * V) 0 :=
      conjL.hasFDerivAt.comp_hasDerivAt 0 <| by
        simpa only [zero_smul, exp_zero, Matrix.one_mul] using
          hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
    refine (hA.mul hB).congr_deriv ?_
    simp only [zero_smul, exp_zero, Matrix.mul_one, Matrix.one_mul, V,
      conjTranspose_mul_supportIsometry, A, B, supportRelSurprisal_def, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← sub_eq_add_neg, ← smul_sub]
  have hpow := Matrix.tendsto_pow_div_exp_of_hasDerivAt_zero
    (by simp [f, V, conjTranspose_mul_supportIsometry]) hderiv
  have htr_lim := ((show Continuous (fun M : Matrix (SupportIdx hρ_psd) (SupportIdx hρ_psd) ℂ ↦
      (supportState hρ_psd * M).trace) by fun_prop).tendsto _).comp hpow
  have htr_real : (supportState hρ_psd * exp ((α - 1) • supportRelSurprisal hρ_psd σ)).trace =
      (cuQGenFun ρ σ (α - 1) : ℂ) := by
    rw [cuQGenFun_of_posSemidef hρ_psd]
    have hE := (isHermitian_real_smul (isHermitian_supportRelSurprisal hρ_psd σ) (α - 1)).posDef_exp
    have hconj : star (supportState hρ_psd * exp ((α - 1) • supportRelSurprisal hρ_psd σ)).trace =
        (supportState hρ_psd * exp ((α - 1) • supportRelSurprisal hρ_psd σ)).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hE.isHermitian.eq,
        (posDef_supportState hρ_psd).isHermitian.eq, trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  rw [htr_real] at htr_lim
  refine htr_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [pathIntegralSumOfBasis_eq_trace_pow α hρσ hφ hψ hN]
  dsimp only [Function.comp_apply, f, A, B, V]
  rw [smul_smul, smul_neg, smul_smul, one_div_mul_eq_div, ← neg_smul]

/-- Convergence of the rescaled real logarithm
`(α - 1)⁻¹ * log (pathIntegralSumOfBasis α p q φ ψ N).re` to `cuQRenyiReal α ρ σ` as `N → ∞`,
for arbitrary orthonormal eigenbases `(φ, p)` of `ρ` and `(ψ, q)` of `σ`. -/
theorem tendsto_pathIntegralOfBasis_cuQRenyiReal [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q) :
    Tendsto (fun N ↦ (α - 1)⁻¹ * Real.log (pathIntegralSumOfBasis α p q φ ψ N).re)
      atTop (𝓝 (cuQRenyiReal α ρ σ)) := by
  have hre := (Complex.continuous_re.tendsto _).comp (tendsto_pathIntegralSumOfBasis α hρσ hφ hψ)
  have hpos := (cuQGenFun_pos_of_isDensityMatrix hρσ.isDensityMatrix_left σ (α - 1)).ne'
  rw [cuQRenyiReal_def, cuQCGF_def]
  exact ((Real.continuousAt_log hpos).tendsto.comp hre).const_mul (α - 1)⁻¹

/-- Path-integral limit representation of `cuQRenyiReal α ρ σ` for arbitrary orthonormal eigenbases
`(φ, p)` of `ρ` and `(ψ, q)` of `σ`. -/
theorem cuQRenyiReal_eq_pathIntegralOfBasis_lim [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q) :
    cuQRenyiReal α ρ σ =
      (α - 1)⁻¹ * Real.log (limUnder atTop fun N ↦ (pathIntegralSumOfBasis α p q φ ψ N).re) := by
  have hre : Tendsto (fun N ↦ (pathIntegralSumOfBasis α p q φ ψ N).re)
      atTop (𝓝 (cuQGenFun ρ σ (α - 1))) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_pathIntegralSumOfBasis α hρσ hφ hψ)
  rw [hre.limUnder_eq, cuQRenyiReal_def, cuQCGF_def]

/-- Path-integral limit representation of `cuQRenyi α ρ σ` in `EReal` for arbitrary orthonormal
eigenbases `(φ, p)` of `ρ` and `(ψ, q)` of `σ`. -/
theorem cuQRenyi_eq_pathIntegralOfBasis_lim [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφ : IsOrthonormalEigenbasis ρ φ p) (hψ : IsOrthonormalEigenbasis σ ψ q) :
    cuQRenyi α ρ σ =
      (((α - 1)⁻¹ *
        Real.log (limUnder atTop fun N ↦ (pathIntegralSumOfBasis α p q φ ψ N).re) : ℝ) :
        EReal) := by
  rw [cuQRenyi_of_isAdmissiblePair α hρσ, cuQRenyiReal_eq_pathIntegralOfBasis_lim α hρσ hφ hψ]

/-- Canonical-eigenbasis specialization of `pathIntegralSumOfBasis_eq_trace_pow`. -/
theorem pathIntegralSum_eq_trace_pow [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {N : ℕ} (hN : 0 < N) :
    let hρ_psd := hρσ.isDensityMatrix_left.posSemidef
    pathIntegralSum α hρσ.isDensityMatrix_left.isHermitian hρσ.isDensityMatrix_right.isHermitian N =
      (supportState hρ_psd *
        (exp (((α - 1) / (N : ℝ)) • cfc Real.log (supportState hρ_psd)) *
          ((supportIsometry hρ_psd)ᴴ *
            exp (-((α - 1) / (N : ℝ)) • cfc Real.log σ) *
            supportIsometry hρ_psd)) ^ N).trace :=
  pathIntegralSumOfBasis_eq_trace_pow α hρσ
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_left.isHermitian)
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_right.isHermitian) hN

/-- Canonical-eigenbasis specialization of `tendsto_pathIntegralSumOfBasis`. -/
theorem tendsto_pathIntegralSum [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) :
    Tendsto (fun N ↦ pathIntegralSum α hρσ.isDensityMatrix_left.isHermitian
      hρσ.isDensityMatrix_right.isHermitian N) atTop (𝓝 (cuQGenFun ρ σ (α - 1) : ℂ)) :=
  tendsto_pathIntegralSumOfBasis α hρσ
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_left.isHermitian)
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_right.isHermitian)

/-- Canonical-eigenbasis specialization of `tendsto_pathIntegralOfBasis_cuQRenyiReal`. -/
theorem tendsto_pathIntegral_cuQRenyiReal [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) :
    Tendsto (fun N ↦ (α - 1)⁻¹ * Real.log (pathIntegralSum α
        hρσ.isDensityMatrix_left.isHermitian hρσ.isDensityMatrix_right.isHermitian N).re)
      atTop (𝓝 (cuQRenyiReal α ρ σ)) :=
  tendsto_pathIntegralOfBasis_cuQRenyiReal α hρσ
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_left.isHermitian)
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_right.isHermitian)

/-- Canonical-eigenbasis specialization of `cuQRenyiReal_eq_pathIntegralOfBasis_lim`. -/
theorem cuQRenyiReal_eq_pathIntegral_lim [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) :
    cuQRenyiReal α ρ σ = (α - 1)⁻¹ * Real.log (limUnder atTop fun N ↦ (pathIntegralSum α
      hρσ.isDensityMatrix_left.isHermitian hρσ.isDensityMatrix_right.isHermitian N).re) :=
  cuQRenyiReal_eq_pathIntegralOfBasis_lim α hρσ
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_left.isHermitian)
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_right.isHermitian)

/-- Canonical-eigenbasis specialization of `cuQRenyi_eq_pathIntegralOfBasis_lim`. -/
theorem cuQRenyi_eq_pathIntegral_lim [DecidableEq n] (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) :
    cuQRenyi α ρ σ = (((α - 1)⁻¹ * Real.log (limUnder atTop fun N ↦ (pathIntegralSum α
      hρσ.isDensityMatrix_left.isHermitian hρσ.isDensityMatrix_right.isHermitian N).re) : ℝ) :
        EReal) :=
  cuQRenyi_eq_pathIntegralOfBasis_lim α hρσ
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_left.isHermitian)
    (isOrthonormalEigenbasis_eigenvectorBasis hρσ.isDensityMatrix_right.isHermitian)

/-! ### Section 4: Commuting Degeneration of the Path-Integral Representation -/

/-- For any common orthonormal eigenbasis `(φ, p, q)` of an admissible pair `(ρ, σ)`, the cyclic
path-integral sum collapses identically at every Trotter order `N ≥ 1` to the classical Rényi sum
`∑_{p_i > 0} p_i ^ α * q_i ^ (1 - α)`. -/
theorem pathIntegralSumOfBasis_eq_of_common_basis (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφρ : IsOrthonormalEigenbasis ρ φ p) (hφσ : IsOrthonormalEigenbasis σ φ q)
    {N : ℕ} (hN : 0 < N) :
    pathIntegralSumOfBasis α p q φ φ N =
      ((∑ i : n, if 0 < p i then p i ^ α * q i ^ (1 - α) else 0 : ℝ) : ℂ) := by
  classical
  have h1 : ∀ i : n, ⟪φ i, φ i⟫_ℂ = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, φ.norm_eq_one i]; simp
  have hq_of_p : ∀ i : n, 0 < p i → 0 < q i := fun i hp ↦
    lt_of_le_of_ne (hφσ.nonneg_of_posSemidef hρσ.isDensityMatrix_right.posSemidef i) fun h0 ↦
      hp.ne' (hφρ.eigenvalue_eq_zero_of_inner_ne_zero hρσ.isDensityMatrix_left.isHermitian
        hρσ.isDensityMatrix_right.isHermitian hρσ.ker_le hφσ (by rw [h1 i]; exact one_ne_zero)
        h0.symm)
  rw [pathIntegralSumOfBasis_eq_filter_sum α p q φ φ hN, Complex.ofReal_sum]
  simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (i : n) _ ↦ (fun _ : Fin N ↦ i, fun _ : Fin N ↦ i)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    have hp : 0 < p i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ ↦
        ⟨hp, hq_of_p i hp, by rw [h1 i]; exact one_ne_zero, by rw [h1 i]; exact one_ne_zero⟩⟩
  · intro _ _ _ _ h; exact congrFun (Prod.ext_iff.mp h).1 ⟨0, hN⟩
  · intro im him
    have hact := (Finset.mem_filter.mp him).2
    set i₀ : n := im.1 ⟨0, hN⟩
    have him1 : ∀ r : ℕ, (hr : r < N) → im.1 ⟨r, hr⟩ = i₀ := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hstep := overlapPhase_sub_eq_zero_of_basis_eq rfl (hact ⟨r, by omega⟩)
        have hcurr : im.1 ⟨r + 1, hr⟩ = im.2 ⟨r, by omega⟩ := by
          convert hstep.2.1 using 2; ext; exact (Nat.mod_eq_of_lt hr).symm
        rw [hcurr, ← hstep.1, ih (by omega)]
    have hi_const : im.1 = fun _ ↦ i₀ := funext fun β ↦ him1 β.1 β.2
    have hm_const : im.2 = fun _ ↦ i₀ := funext fun β ↦ by
      rw [← (overlapPhase_sub_eq_zero_of_basis_eq rfl (hact β)).1, hi_const]
    have hp0 : 0 < p i₀ := by have h0 := (hact ⟨0, hN⟩).1; rwa [hi_const] at h0
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩, Prod.ext hi_const.symm hm_const.symm⟩
  · intro i hi
    have hp : 0 < p i := (Finset.mem_filter.mp hi).2
    have hq : 0 < q i := hq_of_p i hp
    have hact : effectiveAction α N p q φ φ i i i =
        (((α - 1) / (N : ℝ) * Real.log (p i / q i) : ℝ) : ℂ) := by
      rw [effectiveAction_def, transitionProb_def, h1 i, norm_one, one_pow,
        mul_one, Real.log_one, mul_zero, zero_add, sub_self, Complex.ofReal_zero, mul_zero,
        add_zero]
    rw [Finset.sum_congr rfl fun _ _ ↦ hact, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul]
    congr 1
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only
    rw [show (N : ℝ) * ((α - 1) / (N : ℝ) * Real.log (p i / q i)) =
        (α - 1) * (Real.log (p i) - Real.log (q i)) by
      rw [Real.log_div hp.ne' hq.ne']; field_simp [hNne],
      Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
    conv_rhs => lhs; rw [← Real.exp_log hp]
    rw [← Real.exp_add]; congr 1; ring

/-- For any common orthonormal eigenbasis `(φ, p, q)` of an admissible pair `(ρ, σ)` and any
`α ≠ 0`, `cuQRenyiReal α ρ σ` equals `classicalRenyiDiv α p q`. -/
theorem cuQRenyiReal_eq_classicalRenyiDiv_of_common_basis [DecidableEq n] {α : ℝ} (hα : α ≠ 0)
    {ρ σ : Matrix n n ℂ} (hρσ : IsAdmissiblePair ρ σ)
    {φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)} {p q : n → ℝ}
    (hφρ : IsOrthonormalEigenbasis ρ φ p) (hφσ : IsOrthonormalEigenbasis σ φ q) :
    cuQRenyiReal α ρ σ = classicalRenyiDiv α p q := by
  have hconst : (fun N ↦ (pathIntegralSumOfBasis α p q φ φ N).re) =ᶠ[atTop]
      fun _ ↦ ∑ i : n, p i ^ α * q i ^ (1 - α) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [pathIntegralSumOfBasis_eq_of_common_basis α hρσ hφρ hφσ hN, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hp
    · rfl
    · have hp0 : p i = 0 :=
        le_antisymm (not_lt.mp hp) (hφρ.nonneg_of_posSemidef hρσ.isDensityMatrix_left.posSemidef i)
      rw [hp0, Real.zero_rpow hα, zero_mul]
  rw [cuQRenyiReal_eq_pathIntegralOfBasis_lim α hρσ hφρ hφσ,
    (tendsto_const_nhds.congr' hconst.symm).limUnder_eq, classicalRenyiDiv_def]

/-- Commuting degeneration of the path-integral representation (`section05.tex:166`): whenever
`ρ` and `σ` are admissible and commute (`ρ * σ = σ * ρ`), there exists a simultaneous orthonormal
eigenbasis `(φ, p, q)` of `ρ` and `σ` on which all active phase increments vanish identically,
the finite-`N` path-integral sum collapses to `∑_{p_i > 0} p_i ^ α * q_i ^ (1 - α)` for every
`N ≥ 1`, and `cuQRenyiReal α ρ σ = classicalRenyiDiv α p q` for every `α ≠ 0`. -/
theorem exists_common_basis_pathIntegral_collapse_of_commute [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρσ : IsAdmissiblePair ρ σ) (hcomm : ρ * σ = σ * ρ) :
    ∃ (φ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ),
      IsOrthonormalEigenbasis ρ φ p ∧
      IsOrthonormalEigenbasis σ φ q ∧
      (∀ iPrev iCurr m : n, IsActiveStep p q φ φ iPrev iCurr m →
        iPrev = m ∧ iCurr = m ∧
        overlapPhase (φ iCurr) (φ m) - overlapPhase (φ iPrev) (φ m) = 0) ∧
      (∀ (α : ℝ) {N : ℕ}, 0 < N →
        pathIntegralSumOfBasis α p q φ φ N =
          ((∑ i : n, if 0 < p i then p i ^ α * q i ^ (1 - α) else 0 : ℝ) : ℂ)) ∧
      (∀ {α : ℝ}, α ≠ 0 → cuQRenyiReal α ρ σ = classicalRenyiDiv α p q) := by
  obtain ⟨φ, p, q, hφρ, hφσ⟩ := exists_common_isOrthonormalEigenbasis_of_commute
    hρσ.isDensityMatrix_left.isHermitian hρσ.isDensityMatrix_right.isHermitian hcomm
  exact ⟨φ, p, q, hφρ, hφσ, fun _ _ _ hact ↦ overlapPhase_sub_eq_zero_of_basis_eq rfl hact,
    fun α _ hN ↦ pathIntegralSumOfBasis_eq_of_common_basis α hρσ hφρ hφσ hN,
    fun hα ↦ cuQRenyiReal_eq_classicalRenyiDiv_of_common_basis hα hρσ hφρ hφσ⟩

end PathIntegral

end Papers.arxiv_2606_31205
