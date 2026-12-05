module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Noorizadegan, Sifan Wang, Leevan Ling,
   "Making Gaussian Kolmogorov-Arnold Networks Reliable and Accurate", arXiv:2604.21174 (v3),
   https://arxiv.org/abs/2604.21174, DOI: https://doi.org/10.1016/j.neucom.2026.134771. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BauerHouseholder
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2604_21174.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Conditioning Diagnostics for the First-Layer Feature Matrix

This module formalizes Section 4.1 (Proposition 3, least-squares normal equations, numerical rank
tolerance, and float32 conditioning thresholds) and Appendix C (the SVD proof of Proposition 3)
of Noorizadegan, Wang, and Ling (`arXiv:2604.21174v3`). All results are proved under standard Lean
axioms.

## Main definitions and results

* `leastSquaresObj`, `isMinOn_leastSquaresObj_iff_normalEq`: the least-squares objective
  `L(w) = (1 / 2) * ‖Φ w - y‖₂²` (`eq:least_squares_objective`) and its variational equivalence
  with the normal equations `Φᵀ Φ w = Φᵀ y` (`eq:normal_equations`).
* `gram_isHermitian`, `gram_posSemidef`: symmetry and positive semidefiniteness of the Gram matrix
  `Φᵀ Φ`.
* `sq_singularValue_eq_eigenvalues₀_gram`: Appendix C SVD identity
  `σ_k(Φ)² = λ_k(Φᵀ Φ)` for every column index `k : Fin M`.
* `fullColumnRank_iff_mulVec_injective`, `fullColumnRank_iff_isUnit_gram`,
  `fullColumnRank_iff_posDef_gram`, `rankDeficient_iff_not_isUnit_gram`,
  `rankDeficient_iff_det_gram_eq_zero`: exact full-column-rank and rank-deficiency
  characterizations via `Φᵀ Φ`.
* `spectralCond`, `gramCond`: extended `ℝ≥0∞`-valued spectral condition numbers `κ(Φ)`
  (`eq:condition_number_phi`) and `κ(Φᵀ Φ)` (`eq:condition_number_gram`), together with their
  identification with `Matrix.l2CondNumber` and `Matrix.IsHermitian.spectralCondNumber`.
* `proposition_gram_vs_feature_conditioning`,
  `proposition_gram_vs_feature_conditioning_firstLayer`: Proposition 3
  (`prop:gram_vs_feature_conditioning`), showing `κ(Φᵀ Φ) = κ(Φ)²` at full column rank and
  `κ(Φ) = κ(Φᵀ Φ) = ∞` with singular `Φᵀ Φ` when rank deficient.
* `numRankTol`, `fullColumnRank_of_numericalFullRank`,
  `gramCond_lt_of_spectralCond_lt_float32`: numerical rank tolerance
  (`eq:numerical_rank_tolerance`) and float32 threshold diagnostics
  (`eq:practical_kappa_threshold`, `eq:gram_threshold_float32`,
  `eq:first_layer_diagnostic_criteria`).
* `sampleFullRankMatrix`, `sampleRankDeficientMatrix`: concrete full-column-rank and
  rank-deficient non-vacuity witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21174

open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Least-Squares Objective and Normal Equations -/

/-- Least-squares objective `L(w) = (1 / 2) * ∑ a, ((Φ *ᵥ w) a - y a) ^ 2`
(`eq:least_squares_objective`). -/
def leastSquaresObj {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (w : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin N, ((Φ *ᵥ w) a - y a) ^ 2

/-- Definitional expansion of `leastSquaresObj` as a function of the coefficient vector. -/
theorem leastSquaresObj_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ) :
    leastSquaresObj Φ y =
      fun w ↦ (1 / 2 : ℝ) * ∑ a : Fin N, ((Φ *ᵥ w) a - y a) ^ 2 := by rfl

/-- Evaluation formula for `leastSquaresObj`. -/
@[simp]
theorem leastSquaresObj_apply {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (w : Fin M → ℝ) :
    leastSquaresObj Φ y w = (1 / 2 : ℝ) * ∑ a : Fin N, ((Φ *ᵥ w) a - y a) ^ 2 := by rfl

/-- The least-squares objective is nonnegative. -/
theorem leastSquaresObj_nonneg {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (y : Fin N → ℝ)
    (w : Fin M → ℝ) : 0 ≤ leastSquaresObj Φ y w := by
  rw [leastSquaresObj_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem leastSquaresObj_perturbation {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (y : Fin N → ℝ) (w h : Fin M → ℝ) :
    leastSquaresObj Φ y (w + h) =
      leastSquaresObj Φ y w +
        dotProduct h ((Φᵀ * Φ) *ᵥ w - Φᵀ *ᵥ y) +
        (1 / 2 : ℝ) * ∑ a : Fin N, ((Φ *ᵥ h) a) ^ 2 := by
  have hcross :
      dotProduct h ((Φᵀ * Φ) *ᵥ w - Φᵀ *ᵥ y) =
        ∑ a : Fin N, (Φ *ᵥ h) a * ((Φ *ᵥ w) a - y a) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp [dotProduct, Pi.sub_apply]
  rw [hcross, leastSquaresObj_apply, leastSquaresObj_apply]
  have hterm :
      ∑ a : Fin N, ((Φ *ᵥ (w + h)) a - y a) ^ 2 =
        (∑ a : Fin N, ((Φ *ᵥ w) a - y a) ^ 2) +
          2 * (∑ a : Fin N, (Φ *ᵥ h) a * ((Φ *ᵥ w) a - y a)) +
          ∑ a : Fin N, ((Φ *ᵥ h) a) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  rw [hterm]
  ring

/-- Variational equivalence between global minimizers of the least-squares objective
(`eq:least_squares_objective`) and solutions of the normal equations (`eq:normal_equations`):
`w` minimizes `L(w) = (1 / 2) ‖Φ w - y‖₂²` over `ℝ^M` if and only if `Φᵀ Φ w = Φᵀ y`. -/
theorem isMinOn_leastSquaresObj_iff_normalEq {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (y : Fin N → ℝ) (w : Fin M → ℝ) :
    IsMinOn (leastSquaresObj Φ y) Set.univ w ↔ (Φᵀ * Φ) *ᵥ w = Φᵀ *ᵥ y := by
  constructor
  · intro hmin
    set r : Fin M → ℝ := (Φᵀ * Φ) *ᵥ w - Φᵀ *ᵥ y
    have hr_dot : dotProduct r r = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct r r :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r i)) (Ne.symm hne)
      set q : ℝ := ∑ a : Fin N, ((Φ *ᵥ r) a) ^ 2
      have hq : 0 ≤ q := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
      set t : ℝ := dotProduct r r / (q + 1)
      have ht_pos : 0 < t := div_pos hpos (by linarith)
      have hle : leastSquaresObj Φ y w ≤ leastSquaresObj Φ y (w + (-t) • r) :=
        hmin (Set.mem_univ _)
      rw [leastSquaresObj_perturbation] at hle
      have hdot_smul : dotProduct ((-t) • r) r = -t * dotProduct r r := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      have hsum_smul : ∑ a : Fin N, ((Φ *ᵥ ((-t) • r)) a) ^ 2 = t ^ 2 * q := by
        rw [Matrix.mulVec_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdot_smul, hsum_smul] at hle
      have hquad : t * (dotProduct r r - (1 / 2 : ℝ) * t * q) ≤ 0 := by linarith
      have hbracket : 0 < dotProduct r r - (1 / 2 : ℝ) * t * q := by
        have h1 : t * q < dotProduct r r := by
          have hqlt : q < q + 1 := by linarith
          calc
            t * q = dotProduct r r * (q / (q + 1)) := by dsimp [t]; ring
            _ < dotProduct r r * 1 := by
              apply mul_lt_mul_of_pos_left _ hpos
              exact (div_lt_one (by linarith)).2 hqlt
            _ = dotProduct r r := mul_one _
        nlinarith
      nlinarith
    have hr_zero : r = 0 := by
      ext i
      have hsq : r i * r i = 0 := by
        have hsum0 : ∑ j : Fin M, r j * r j = 0 := hr_dot
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (r j))).mp
          hsum0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq
    exact sub_eq_zero.mp hr_zero
  · intro hne v _
    change leastSquaresObj Φ y w ≤ leastSquaresObj Φ y v
    have hv : v = w + (v - w) := by ext i; simp
    rw [hv, leastSquaresObj_perturbation, hne, sub_self, dotProduct_zero, add_zero]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin N, ((Φ *ᵥ (v - w)) a) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-! ### Gram Matrix Symmetry, Positive Semidefiniteness, and SVD Identity -/

/-- The Gram matrix `Φᵀ * Φ` of any real matrix `Φ` is symmetric (`IsHermitian`). -/
theorem gram_isHermitian {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    (Φᵀ * Φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The Gram matrix `Φᵀ * Φ` of any real matrix `Φ` is positive semidefinite. -/
theorem gram_posSemidef {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    (Φᵀ * Φ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self Φ

private theorem toEuclideanLin_coord {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem adjoint_comp_self_toEuclideanLin {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    LinearMap.adjoint Φ.toEuclideanLin ∘ₗ Φ.toEuclideanLin = (Φᵀ * Φ).toEuclideanLin := by
  have hconj : Φᵀ = Φᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext x i
  change (Φᴴ *ᵥ (Φ *ᵥ x.ofLp)) i = ((Φᴴ * Φ) *ᵥ x.ofLp) i
  rw [Matrix.mulVec_mulVec]

/-- Core SVD / eigenvalue identity from Appendix C: for every real matrix
`Φ : Matrix (Fin N) (Fin M) ℝ` and column index `k : Fin M`,
`σ_k(Φ)² = λ_k(Φᵀ Φ)`. -/
theorem sq_singularValue_eq_eigenvalues₀_gram {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (k : Fin M) :
    (Φ.singularValue k) ^ 2 =
      (gram_isHermitian Φ).eigenvalues₀ (k.cast (Fintype.card_fin M).symm) := by
  rw [Matrix.singularValue_def]
  have hG := gram_isHermitian Φ
  let π : Fin (Fintype.card (Fin M)) ≃ Fin M :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  let e : OrthonormalBasis (Fin (Fintype.card (Fin M))) ℝ (EuclideanSpace ℝ (Fin M)) :=
    hG.eigenvectorBasis.reindex π.symm
  have he : ∀ i : Fin (Fintype.card (Fin M)),
      (LinearMap.adjoint Φ.toEuclideanLin ∘ₗ Φ.toEuclideanLin) (e i) =
        (hG.eigenvalues₀ i : ℝ) • e i := by
    intro i
    rw [adjoint_comp_self_toEuclideanLin]
    ext j
    have hmul := hG.mulVec_eigenvectorBasis (π i)
    have hval := hG.eigenvalues_apply_equivOfCardEq i
    have hei : e i = hG.eigenvectorBasis (π i) := by
      simp [e]
    rw [hei]
    change ((Φᵀ * Φ) *ᵥ (hG.eigenvectorBasis (π i)).ofLp) j =
      hG.eigenvalues₀ i * (hG.eigenvectorBasis (π i)).ofLp j
    rw [hmul, Pi.smul_apply, smul_eq_mul, hval]
  exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    Φ.toEuclideanLin e hG.eigenvalues₀_antitone he (k.cast (Fintype.card_fin M).symm)

/-! ### Full Column Rank and Nonsingularity Equivalences -/

/-- A real matrix `Φ ∈ ℝ^{N × M}` has full column rank `M` if and only if `Φ.mulVec` is
injective. -/
theorem fullColumnRank_iff_mulVec_injective {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    Φ.rank = M ↔ Function.Injective Φ.mulVec := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hinj :
      Function.Injective Φ.toEuclideanLin ↔ Function.Injective Φ.mulVec := by
    constructor
    · intro h x y hxy
      have h' : Φ.toEuclideanLin (WithLp.toLp 2 x) = Φ.toEuclideanLin (WithLp.toLp 2 y) := by
        ext i; exact congrFun hxy i
      exact congrArg WithLp.ofLp (h h')
    · intro h x y hxy
      ext i
      have hxy' : Φ *ᵥ x.ofLp = Φ *ᵥ y.ofLp :=
        funext fun j ↦ congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp j) hxy
      exact congrFun (h hxy') i
  rw [← hinj, ← LinearMap.ker_eq_bot]
  have hdim := LinearMap.finrank_range_add_finrank_ker Φ.toEuclideanLin
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by simp
  rw [hcard] at hdim
  constructor
  · intro hrank
    have hker0 : Module.finrank ℝ (LinearMap.ker Φ.toEuclideanLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  · intro hker
    have hker0 : Module.finrank ℝ (LinearMap.ker Φ.toEuclideanLin) = 0 := by
      rw [hker]; simp
    omega

/-- A real matrix `Φ ∈ ℝ^{N × M}` has full column rank `M` if and only if its Gram matrix
`Φᵀ * Φ` is nonsingular (`IsUnit`). -/
theorem fullColumnRank_iff_isUnit_gram {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    Φ.rank = M ↔ IsUnit (Φᵀ * Φ) := by
  rw [fullColumnRank_iff_mulVec_injective, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj x y hxy
    have hsub : (Φᵀ * Φ) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hdot : dotProduct (Φ *ᵥ (x - y)) (Φ *ᵥ (x - y)) = 0 := by
      calc
        dotProduct (Φ *ᵥ (x - y)) (Φ *ᵥ (x - y))
            = dotProduct (x - y) (Φᵀ *ᵥ (Φ *ᵥ (x - y))) := by
              rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
        _ = dotProduct (x - y) ((Φᵀ * Φ) *ᵥ (x - y)) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub, dotProduct_zero]
    have hΦ : Φ *ᵥ (x - y) = 0 := by
      ext a
      have ha : (Φ *ᵥ (x - y)) a * (Φ *ᵥ (x - y)) a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)).mp hdot a
          (Finset.mem_univ a)
      exact mul_self_eq_zero.mp ha
    have hxy0 : x - y = 0 := hinj (by rw [hΦ, Matrix.mulVec_zero])
    exact sub_eq_zero.mp hxy0
  · intro hinj x y hxy
    apply hinj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- A real matrix `Φ ∈ ℝ^{N × M}` has full column rank `M` if and only if its Gram matrix
`Φᵀ * Φ` is positive definite. -/
theorem fullColumnRank_iff_posDef_gram {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    Φ.rank = M ↔ (Φᵀ * Φ).PosDef := by
  rw [fullColumnRank_iff_isUnit_gram]
  constructor
  · intro hunit
    exact (gram_posSemidef Φ).posDef_iff_isUnit.mpr hunit
  · intro hpd
    exact hpd.isUnit

/-- A real matrix `Φ ∈ ℝ^{N × M}` is rank deficient (`Φ.rank < M`) if and only if its Gram matrix
`Φᵀ * Φ` is singular (`¬ IsUnit (Φᵀ * Φ)`). -/
theorem rankDeficient_iff_not_isUnit_gram {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    Φ.rank < M ↔ ¬ IsUnit (Φᵀ * Φ) := by
  rw [← fullColumnRank_iff_isUnit_gram]
  have hle : Φ.rank ≤ M := by
    simpa using Matrix.rank_le_width Φ
  omega

/-- A real matrix `Φ ∈ ℝ^{N × M}` is rank deficient (`Φ.rank < M`) if and only if
`det (Φᵀ * Φ) = 0`. -/
theorem rankDeficient_iff_det_gram_eq_zero {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    Φ.rank < M ↔ (Φᵀ * Φ).det = 0 := by
  rw [rankDeficient_iff_not_isUnit_gram, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-! ### Extended Spectral Condition Numbers and Connection to `PaperLib` Carriers -/

/-- Extended spectral condition number `κ(Φ) ∈ ℝ≥0∞` (`eq:condition_number_phi`):
`σ_max(Φ) / σ_min(Φ)` when `0 < M` and `Φ` has full column rank `M`, and `⊤` (`∞`) otherwise. -/
def spectralCond {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) : ℝ≥0∞ :=
  if 0 < M ∧ Φ.rank = M then
    ENNReal.ofReal (Φ.singularValue 0 / Φ.singularValue (M - 1))
  else
    ⊤

/-- Definitional expansion of `spectralCond`. -/
theorem spectralCond_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    spectralCond Φ =
      if 0 < M ∧ Φ.rank = M then
        ENNReal.ofReal (Φ.singularValue 0 / Φ.singularValue (M - 1))
      else
        ⊤ := by rfl

/-- Evaluation of `spectralCond` at full column rank. -/
theorem spectralCond_of_fullColumnRank {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) (hfull : Φ.rank = M) :
    spectralCond Φ = ENNReal.ofReal (Φ.singularValue 0 / Φ.singularValue (M - 1)) := by
  rw [spectralCond_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hM, hfull⟩ h

/-- Evaluation of `spectralCond` when `Φ` is rank deficient. -/
theorem spectralCond_of_rankDeficient {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hdef : Φ.rank < M) : spectralCond Φ = ⊤ := by
  rw [spectralCond_def]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Extended spectral condition number of the Gram matrix `κ(Φᵀ Φ) ∈ ℝ≥0∞`
(`eq:condition_number_gram`): `λ_max(Φᵀ Φ) / λ_min(Φᵀ Φ)` when `0 < M` and `Φᵀ Φ` is nonsingular,
and `⊤` (`∞`) otherwise. -/
def gramCond {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (0 < M ∧ IsUnit (Φᵀ * Φ)) (Classical.propDecidable _)
    (fun h ↦
      ENNReal.ofReal
        ((gram_isHermitian Φ).eigenvalues₀ ⟨0, by simpa using h.1⟩ /
          (gram_isHermitian Φ).eigenvalues₀
            ⟨M - 1, by simpa using Nat.sub_lt h.1 Nat.one_pos⟩))
    (fun _ ↦ ⊤)

/-- Definitional expansion of `gramCond`. -/
theorem gramCond_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    gramCond Φ =
      @dite ℝ≥0∞ (0 < M ∧ IsUnit (Φᵀ * Φ)) (Classical.propDecidable _)
        (fun h ↦
          ENNReal.ofReal
            ((gram_isHermitian Φ).eigenvalues₀ ⟨0, by simpa using h.1⟩ /
              (gram_isHermitian Φ).eigenvalues₀
                ⟨M - 1, by simpa using Nat.sub_lt h.1 Nat.one_pos⟩))
        (fun _ ↦ ⊤) := by rfl

/-- Evaluation of `gramCond` when `Φᵀ * Φ` is nonsingular. -/
theorem gramCond_of_isUnit {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) (hunit : IsUnit (Φᵀ * Φ)) :
    gramCond Φ =
      ENNReal.ofReal
        ((gram_isHermitian Φ).eigenvalues₀ ⟨0, by simpa using hM⟩ /
          (gram_isHermitian Φ).eigenvalues₀
            ⟨M - 1, by simpa using Nat.sub_lt hM Nat.one_pos⟩) := by
  rw [gramCond_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hM, hunit⟩ h

/-- Evaluation of `gramCond` when `Φᵀ * Φ` is singular. -/
theorem gramCond_of_not_isUnit {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hsing : ¬ IsUnit (Φᵀ * Φ)) : gramCond Φ = ⊤ := by
  rw [gramCond_def]
  split_ifs with h
  · exact absurd h.2 hsing
  · rfl

private theorem singularValue_gram_eq_eigenvalues₀ {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (k : Fin M) :
    (Φᵀ * Φ).singularValue k =
      (gram_isHermitian Φ).eigenvalues₀ (k.cast (Fintype.card_fin M).symm) := by
  have hG := gram_isHermitian Φ
  have hpsd := gram_posSemidef Φ
  let π : Fin (Fintype.card (Fin M)) ≃ Fin M :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  let e : OrthonormalBasis (Fin (Fintype.card (Fin M))) ℝ (EuclideanSpace ℝ (Fin M)) :=
    hG.eigenvectorBasis.reindex π.symm
  have he_G : ∀ i : Fin (Fintype.card (Fin M)),
      (Φᵀ * Φ).toEuclideanLin (e i) = (hG.eigenvalues₀ i : ℝ) • e i := by
    intro i
    ext j
    have hmul := hG.mulVec_eigenvectorBasis (π i)
    have hval := hG.eigenvalues_apply_equivOfCardEq i
    have hei : e i = hG.eigenvectorBasis (π i) := by
      simp [e]
    rw [hei]
    change ((Φᵀ * Φ) *ᵥ (hG.eigenvectorBasis (π i)).ofLp) j =
      hG.eigenvalues₀ i * (hG.eigenvectorBasis (π i)).ofLp j
    rw [hmul, Pi.smul_apply, smul_eq_mul, hval]
  have he_sq : ∀ i : Fin (Fintype.card (Fin M)),
      (LinearMap.adjoint (Φᵀ * Φ).toEuclideanLin ∘ₗ (Φᵀ * Φ).toEuclideanLin) (e i) =
        ((hG.eigenvalues₀ i ^ 2 : ℝ)) • e i := by
    intro i
    have hadj : LinearMap.adjoint (Φᵀ * Φ).toEuclideanLin = (Φᵀ * Φ).toEuclideanLin := by
      have hconj : (Φᵀ * Φ)ᴴ = Φᵀ * Φ := hG.eq
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
    simp only [LinearMap.comp_apply, hadj, he_G, map_smul, smul_smul, sq]
  have hanti : Antitone fun i : Fin (Fintype.card (Fin M)) ↦ hG.eigenvalues₀ i ^ 2 := by
    intro i j hij
    exact pow_le_pow_left₀ (hpsd.eigenvalues₀_nonneg j) (hG.eigenvalues₀_antitone hij) 2
  have hsq : (Φᵀ * Φ).singularValue k ^ 2 =
      (hG.eigenvalues₀ (k.cast (Fintype.card_fin M).symm)) ^ 2 := by
    rw [Matrix.singularValue_def]
    exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (Φᵀ * Φ).toEuclideanLin e hanti he_sq (k.cast (Fintype.card_fin M).symm)
  have h1 : 0 ≤ (Φᵀ * Φ).singularValue k := Matrix.singularValue_nonneg _ _
  have h2 : 0 ≤ hG.eigenvalues₀ (k.cast (Fintype.card_fin M).symm) :=
    hpsd.eigenvalues₀_nonneg _
  nlinarith

/-- At full column rank, `Matrix.l2CondNumber (Φᵀ * Φ)` equals the extreme eigenvalue ratio
`λ_0(Φᵀ * Φ) / λ_{M - 1}(Φᵀ * Φ)`. -/
theorem l2CondNumber_gram_eq_div_eigenvalues₀ {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) (hfull : Φ.rank = M) :
    (Φᵀ * Φ).l2CondNumber =
      (gram_isHermitian Φ).eigenvalues₀ ⟨0, by simpa using hM⟩ /
        (gram_isHermitian Φ).eigenvalues₀
          ⟨M - 1, by simpa using Nat.sub_lt hM Nat.one_pos⟩ := by
  have hpd : (Φᵀ * Φ).PosDef := (fullColumnRank_iff_posDef_gram Φ).mp hfull
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [Matrix.l2CondNumber_def, hpd.l2_opNorm_mul_l2_opNorm_inv,
    Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  simp

/-- At full column rank, `(gram_isHermitian Φ).spectralCondNumber = (Φᵀ * Φ).l2CondNumber`. -/
theorem spectralCondNumber_gram_eq_l2CondNumber {N M : ℕ} [NeZero M]
    (Φ : Matrix (Fin N) (Fin M) ℝ) (hfull : Φ.rank = M) :
    (gram_isHermitian Φ).spectralCondNumber = (Φᵀ * Φ).l2CondNumber :=
  ((fullColumnRank_iff_posDef_gram Φ).mp hfull).spectralCondNumber_eq_l2CondNumber

/-- At full column rank, `(Φᵀ * Φ).l2CondNumber = (σ_0(Φ) / σ_{M - 1}(Φ)) ^ 2`. -/
theorem l2CondNumber_gram_eq_sq_div_singularValue {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) (hfull : Φ.rank = M) :
    (Φᵀ * Φ).l2CondNumber = (Φ.singularValue 0 / Φ.singularValue (M - 1)) ^ 2 := by
  rw [l2CondNumber_gram_eq_div_eigenvalues₀ Φ hM hfull]
  have h0 := sq_singularValue_eq_eigenvalues₀_gram Φ ⟨0, hM⟩
  have hbot := sq_singularValue_eq_eigenvalues₀_gram Φ ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  have h0' : (Φ.singularValue 0) ^ 2 =
      (gram_isHermitian Φ).eigenvalues₀ ⟨0, by simpa using hM⟩ := h0
  have hbot' : (Φ.singularValue (M - 1)) ^ 2 =
      (gram_isHermitian Φ).eigenvalues₀
        ⟨M - 1, by simpa using Nat.sub_lt hM Nat.one_pos⟩ := hbot
  rw [← h0', ← hbot', div_pow]

/-- At full column rank, `gramCond Φ = ENNReal.ofReal (Φᵀ * Φ).l2CondNumber`. -/
theorem gramCond_eq_ofReal_l2CondNumber {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) (hfull : Φ.rank = M) :
    gramCond Φ = ENNReal.ofReal (Φᵀ * Φ).l2CondNumber := by
  have hunit : IsUnit (Φᵀ * Φ) := (fullColumnRank_iff_isUnit_gram Φ).mp hfull
  rw [gramCond_of_isUnit Φ hM hunit,
    l2CondNumber_gram_eq_div_eigenvalues₀ Φ hM hfull]

/-! ### Proposition 3: Feature-Matrix vs. Gram-Matrix Conditioning -/

/-- **Proposition 3 (Relation between feature-matrix and Gram-matrix conditioning)**
(`prop:gram_vs_feature_conditioning`, `eq:gram_feature_condition_square`,
`eq:gram_feature_condition_infinite`): for `Φ ∈ ℝ^{N × M}` with `M > 0`:
(i) if `Φ` has full column rank `M`, then `Φᵀ * Φ` is nonsingular, `κ(Φᵀ * Φ) = κ(Φ)²`, and
`(Φᵀ * Φ).l2CondNumber = (σ_0(Φ) / σ_{M - 1}(Φ))²`;
(ii) if `Φ` is rank deficient (`Φ.rank < M`), then `Φᵀ * Φ` is singular and
`κ(Φ) = κ(Φᵀ * Φ) = ∞`. -/
theorem proposition_gram_vs_feature_conditioning {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) :
    (Φ.rank = M →
      IsUnit (Φᵀ * Φ) ∧
        gramCond Φ = (spectralCond Φ) ^ 2 ∧
        (Φᵀ * Φ).l2CondNumber = (Φ.singularValue 0 / Φ.singularValue (M - 1)) ^ 2) ∧
    (Φ.rank < M →
      ¬ IsUnit (Φᵀ * Φ) ∧ spectralCond Φ = ⊤ ∧ gramCond Φ = ⊤) := by
  constructor
  · intro hfull
    have hunit : IsUnit (Φᵀ * Φ) := (fullColumnRank_iff_isUnit_gram Φ).mp hfull
    have hsq_real : (Φᵀ * Φ).l2CondNumber = (Φ.singularValue 0 / Φ.singularValue (M - 1)) ^ 2 :=
      l2CondNumber_gram_eq_sq_div_singularValue Φ hM hfull
    have hnn : 0 ≤ Φ.singularValue 0 / Φ.singularValue (M - 1) :=
      div_nonneg (Matrix.singularValue_nonneg Φ 0) (Matrix.singularValue_nonneg Φ (M - 1))
    have hsq_enn : gramCond Φ = (spectralCond Φ) ^ 2 := by
      rw [gramCond_eq_ofReal_l2CondNumber Φ hM hfull,
        spectralCond_of_fullColumnRank Φ hM hfull, hsq_real,
        ENNReal.ofReal_pow hnn]
    exact ⟨hunit, hsq_enn, hsq_real⟩
  · intro hdef
    have hsing : ¬ IsUnit (Φᵀ * Φ) := (rankDeficient_iff_not_isUnit_gram Φ).mp hdef
    exact ⟨hsing, spectralCond_of_rankDeficient Φ hdef, gramCond_of_not_isUnit Φ hsing⟩

/-- Specialization of Proposition 3 (`prop:gram_vs_feature_conditioning`) to the first-layer
feature matrix dimensions `M = d * G` with `0 < d` and `0 < G`. -/
theorem proposition_gram_vs_feature_conditioning_firstLayer {N d G : ℕ}
    (Φ : Matrix (Fin N) (Fin (d * G)) ℝ) (hd : 0 < d) (hG : 0 < G) :
    (Φ.rank = d * G →
      IsUnit (Φᵀ * Φ) ∧
        gramCond Φ = (spectralCond Φ) ^ 2 ∧
        (Φᵀ * Φ).l2CondNumber = (Φ.singularValue 0 / Φ.singularValue (d * G - 1)) ^ 2) ∧
    (Φ.rank < d * G →
      ¬ IsUnit (Φᵀ * Φ) ∧ spectralCond Φ = ⊤ ∧ gramCond Φ = ⊤) :=
  proposition_gram_vs_feature_conditioning Φ (Nat.mul_pos hd hG)

/-! ### Numerical Rank Tolerance and Float32 Diagnostics -/

/-- Floating-point numerical rank tolerance `tol = max(N, M) * σ_max(Φ) * ε_mach`
(`eq:numerical_rank_tolerance`). -/
def numRankTol {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (ε_mach : ℝ) : ℝ :=
  (max N M : ℝ) * Φ.singularValue 0 * ε_mach

/-- Definitional expansion of `numRankTol` as a function of machine epsilon. -/
theorem numRankTol_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) :
    numRankTol Φ = fun ε_mach ↦ (max N M : ℝ) * Φ.singularValue 0 * ε_mach := by rfl

/-- Evaluation formula for `numRankTol`. -/
@[simp]
theorem numRankTol_apply {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (ε_mach : ℝ) :
    numRankTol Φ ε_mach = (max N M : ℝ) * Φ.singularValue 0 * ε_mach := by rfl

/-- `numRankTol Φ ε_mach` is nonnegative whenever `0 ≤ ε_mach`. -/
theorem numRankTol_nonneg {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) {ε_mach : ℝ}
    (hε : 0 ≤ ε_mach) : 0 ≤ numRankTol Φ ε_mach := by
  rw [numRankTol_apply]
  have hmax : (0 : ℝ) ≤ (max N M : ℝ) := le_max_of_le_left (Nat.cast_nonneg N)
  exact mul_nonneg (mul_nonneg hmax (Matrix.singularValue_nonneg Φ 0)) hε

/-- If `Φ` satisfies the numerical full-rank criterion `σ_min(Φ) > tol`
(`eq:numerical_full_rank_condition`) with `0 < M` and `0 ≤ ε_mach`, then `Φ` has exact full column
rank `M` and its Gram matrix `Φᵀ * Φ` is nonsingular. -/
theorem fullColumnRank_of_numericalFullRank {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    {ε_mach : ℝ} (hM : 0 < M) (hε : 0 ≤ ε_mach)
    (hnum : numRankTol Φ ε_mach < Φ.singularValue (M - 1)) :
    Φ.rank = M ∧ IsUnit (Φᵀ * Φ) := by
  have hpos : 0 < Φ.singularValue (M - 1) := lt_of_le_of_lt (numRankTol_nonneg Φ hε) hnum
  have hlt : M - 1 < Φ.rank := (Matrix.singularValue_pos_iff Φ (M - 1)).mp hpos
  have hle : Φ.rank ≤ M := by simpa using Matrix.rank_le_width Φ
  have hfull : Φ.rank = M := by omega
  exact ⟨hfull, (fullColumnRank_iff_isUnit_gram Φ).mp hfull⟩

/-- Float32 conditioning diagnostic (`eq:practical_kappa_threshold`, `eq:gram_threshold_float32`):
if `0 < M` and `κ(Φ) < 3 × 10³`, then `Φ` has full column rank `M`, `Φᵀ * Φ` is nonsingular, and
`κ(Φᵀ * Φ) < 9 × 10⁶`. -/
theorem gramCond_lt_of_spectralCond_lt_float32 {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (hM : 0 < M) (hκ : spectralCond Φ < ENNReal.ofReal (3 * 10 ^ 3)) :
    Φ.rank = M ∧ IsUnit (Φᵀ * Φ) ∧ gramCond Φ < ENNReal.ofReal (9 * 10 ^ 6) := by
  have hne_top : spectralCond Φ ≠ ⊤ := ne_top_of_lt (lt_trans hκ ENNReal.ofReal_lt_top)
  have hle : Φ.rank ≤ M := by simpa using Matrix.rank_le_width Φ
  have hfull : Φ.rank = M := by
    by_contra hne
    have hdef : Φ.rank < M := by omega
    exact hne_top (spectralCond_of_rankDeficient Φ hdef)
  have hprop := (proposition_gram_vs_feature_conditioning Φ hM).1 hfull
  refine ⟨hfull, hprop.1, ?_⟩
  rw [spectralCond_of_fullColumnRank Φ hM hfull] at hκ
  rw [hprop.2.1, spectralCond_of_fullColumnRank Φ hM hfull]
  have hnn : 0 ≤ Φ.singularValue 0 / Φ.singularValue (M - 1) :=
    div_nonneg (Matrix.singularValue_nonneg Φ 0) (Matrix.singularValue_nonneg Φ (M - 1))
  have hreal_lt : Φ.singularValue 0 / Φ.singularValue (M - 1) < 3 * 10 ^ 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hκ
  have hsq_lt : (Φ.singularValue 0 / Φ.singularValue (M - 1)) ^ 2 < 9 * 10 ^ 6 := by
    nlinarith
  rw [← ENNReal.ofReal_pow hnn]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsq_lt

/-- Combined first-layer diagnostic criteria (`eq:first_layer_diagnostic_criteria`):
`σ_min(Φ) > tol` and `κ(Φ) < 3 × 10³`. -/
def satisfiesFirstLayerDiagnostics {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (ε_mach : ℝ) : Prop :=
  0 < M ∧ numRankTol Φ ε_mach < Φ.singularValue (M - 1) ∧
    spectralCond Φ < ENNReal.ofReal (3 * 10 ^ 3)

/-- Definitional expansion of `satisfiesFirstLayerDiagnostics`. -/
theorem satisfiesFirstLayerDiagnostics_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (ε_mach : ℝ) :
    satisfiesFirstLayerDiagnostics Φ ε_mach ↔
      0 < M ∧ numRankTol Φ ε_mach < Φ.singularValue (M - 1) ∧
        spectralCond Φ < ENNReal.ofReal (3 * 10 ^ 3) := by rfl

/-- Any feature matrix satisfying the combined first-layer diagnostic criteria
(`eq:first_layer_diagnostic_criteria`) has full column rank `M`, nonsingular Gram matrix
`Φᵀ * Φ`, and `κ(Φᵀ * Φ) < 9 × 10⁶`. -/
theorem fullColumnRank_and_gramCond_lt_of_diagnostics {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    {ε_mach : ℝ} (hdiag : satisfiesFirstLayerDiagnostics Φ ε_mach) :
    Φ.rank = M ∧ IsUnit (Φᵀ * Φ) ∧ gramCond Φ < ENNReal.ofReal (9 * 10 ^ 6) :=
  gramCond_lt_of_spectralCond_lt_float32 Φ hdiag.1 hdiag.2.2

/-! ### Non-Vacuity Witnesses -/

/-- Concrete full-column-rank `3 × 2` feature matrix with singular values `2` and `1`. -/
def sampleFullRankMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  !![2, 0; 0, 1; 0, 0]

/-- Concrete rank-deficient `2 × 2` all-ones feature matrix. -/
def sampleRankDeficientMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, 1]

/-- Non-vacuity witness for Proposition 3(i): `sampleFullRankMatrix` has full column rank `2`,
nonsingular Gram matrix, `κ(Φ) = 2`, and `κ(Φᵀ Φ) = 4`. -/
theorem sampleFullRankMatrix_conditioning :
    sampleFullRankMatrix.rank = 2 ∧
      IsUnit (sampleFullRankMatrixᵀ * sampleFullRankMatrix) ∧
      spectralCond sampleFullRankMatrix = ENNReal.ofReal 2 ∧
      gramCond sampleFullRankMatrix = ENNReal.ofReal 4 := by
  have hgram : sampleFullRankMatrixᵀ * sampleFullRankMatrix = Matrix.diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sampleFullRankMatrix, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hfull : sampleFullRankMatrix.rank = 2 := by
    rw [fullColumnRank_iff_isUnit_gram, hgram, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_two]
  have hunit : IsUnit (sampleFullRankMatrixᵀ * sampleFullRankMatrix) :=
    (fullColumnRank_iff_isUnit_gram _).mp hfull
  have hdiag_eig : ∀ k : Fin 2,
      (gram_isHermitian sampleFullRankMatrix).eigenvalues₀
        (k.cast (Fintype.card_fin 2).symm) = (![4, 1] : Fin 2 → ℝ) k := by
    intro k
    have hsq := sq_singularValue_eq_eigenvalues₀_gram sampleFullRankMatrix k
    have heig : ∀ i : Fin 2,
        (LinearMap.adjoint sampleFullRankMatrix.toEuclideanLin ∘ₗ
          sampleFullRankMatrix.toEuclideanLin)
            (EuclideanSpace.basisFun (Fin 2) ℝ i) =
          ((![4, 1] : Fin 2 → ℝ) i : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ i := by
      intro i
      rw [adjoint_comp_self_toEuclideanLin, hgram]
      ext j
      change ((Matrix.diagonal ![4, 1]) *ᵥ (EuclideanSpace.basisFun (Fin 2) ℝ i).ofLp) j =
        (![4, 1] : Fin 2 → ℝ) i * (EuclideanSpace.basisFun (Fin 2) ℝ i).ofLp j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mulVec, dotProduct]
    have hanti : Antitone (![4, 1] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hsv := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      sampleFullRankMatrix.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℝ) hanti heig k
    rw [← hsq, Matrix.singularValue_def]
    exact hsv
  have hsv0 : sampleFullRankMatrix.singularValue 0 = 2 := by
    have hsq : sampleFullRankMatrix.singularValue 0 ^ 2 = 4 := by
      simpa using (sq_singularValue_eq_eigenvalues₀_gram sampleFullRankMatrix 0).trans (hdiag_eig 0)
    have hnn : 0 ≤ sampleFullRankMatrix.singularValue 0 := Matrix.singularValue_nonneg _ _
    nlinarith
  have hsv1 : sampleFullRankMatrix.singularValue 1 = 1 := by
    have hsq : sampleFullRankMatrix.singularValue 1 ^ 2 = 1 := by
      simpa using (sq_singularValue_eq_eigenvalues₀_gram sampleFullRankMatrix 1).trans (hdiag_eig 1)
    have hnn : 0 ≤ sampleFullRankMatrix.singularValue 1 := Matrix.singularValue_nonneg _ _
    nlinarith
  have hκ : spectralCond sampleFullRankMatrix = ENNReal.ofReal 2 := by
    rw [spectralCond_of_fullColumnRank _ (by omega) hfull]
    change ENNReal.ofReal
      (sampleFullRankMatrix.singularValue 0 / sampleFullRankMatrix.singularValue 1) = _
    rw [hsv0, hsv1]
    norm_num
  have hκG : gramCond sampleFullRankMatrix = ENNReal.ofReal 4 := by
    rw [(proposition_gram_vs_feature_conditioning _ (by omega)).1 hfull |>.2.1, hκ,
      ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  exact ⟨hfull, hunit, hκ, hκG⟩

/-- Non-vacuity witness for Proposition 3(ii): `sampleRankDeficientMatrix` is rank deficient,
has singular Gram matrix, and satisfies `κ(Φ) = κ(Φᵀ Φ) = ∞`. -/
theorem sampleRankDeficientMatrix_conditioning :
    sampleRankDeficientMatrix.rank < 2 ∧
      ¬ IsUnit (sampleRankDeficientMatrixᵀ * sampleRankDeficientMatrix) ∧
      spectralCond sampleRankDeficientMatrix = ⊤ ∧
      gramCond sampleRankDeficientMatrix = ⊤ := by
  have hdet : (sampleRankDeficientMatrixᵀ * sampleRankDeficientMatrix).det = 0 := by
    have hgram : sampleRankDeficientMatrixᵀ * sampleRankDeficientMatrix = !![2, 2; 2, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sampleRankDeficientMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hgram, Matrix.det_fin_two]
    norm_num
  have hdef : sampleRankDeficientMatrix.rank < 2 :=
    (rankDeficient_iff_det_gram_eq_zero _).mpr hdet
  have hprop := (proposition_gram_vs_feature_conditioning sampleRankDeficientMatrix (by omega)).2
    hdef
  exact ⟨hdef, hprop.1, hprop.2.1, hprop.2.2⟩

end Papers.arxiv_2604_21174

end
