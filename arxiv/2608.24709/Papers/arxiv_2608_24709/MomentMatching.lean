module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2608_24709.PolynomialFeatures

import Mathlib.Analysis.Matrix.PosDef

/-!
# Quadratic Moment Characterization and Polynomial Moment-Matching Guarantees

This module formalizes Propositions 2 and 3 of Section IV.B and the $\ell_1$ scale normalization of
Section V.C in Martinelli et al. (`arXiv:2608.24709v1`):

1. **Proposition 2 (`\label{prop2}`, lines 323–330)**: for quadratic features
   $\mathcal{S}^{\text{quad}}$ ($d = 1$), the data-driven LP `\eqref{data-driven_LP}` admits a
   finite solution if and only if there exists $\lambda \in \mathbb{R}^N_+ \setminus \{0\}$ with
   $\mathrm{mat}(\mathbf{\Phi} \lambda) \succeq 0$ (proved constructively on
   $\mathbb{R}^{n+m}$ via the Schur complement covariance and spectral square-root Dirac atoms).
2. **Proposition 3 (`\label{proppoly}`, lines 336–351)**: given auxiliary samples
   $y_1, \ldots, y_M \in \mathbf{Z}$ and auxiliary data matrix $\mathbf{\Phi}_A$, if
   $\mathrm{mat}(\mathbf{\Phi} \lambda) = \mathrm{mat}(\mathbf{\Phi}_A \mu)$ for some
   $\lambda \in \mathbb{R}^N_+ \setminus \{0\}$ and $\mu \in \mathbb{R}^M_+ \setminus \{0\}$, then
   choosing the discrete Dirac mixture $c = \sum_{i=1}^M \mu_i \delta_{y_i}$ guarantees a finite
   solution to `\eqref{data-driven_LP}`, and implies $\mathrm{mat}(\mathbf{\Phi} \lambda)
   \succeq 0$.
3. **Scale normalization (Section V.C, line 590)**: normalizing $\lambda \in \mathbb{R}^N_+
   \setminus \{0\}$ to $\|\tilde{\lambda}\|_1 = 1$ while preserving the moment-matching equation.

## Main declarations

- `quadBasisVec`, `quadFeatureMap`, `quadFeatureMapFin`, `quadMatMulVec`,
  `quadDataLP_posSemidef_of_bounded`, `quadDataLP_bounded_of_posSemidef`,
  `quadDataLP_bounded_iff_exists_posSemidef`.
- `auxDataMatrix`, `unvecMat_auxDataMatrix_mulVec`, `posSemidef_unvecMat_auxDataMatrix`,
  `polyDataLP_bounded_of_momentMatching`, `l1_normalize_momentMatching`.

## Source correspondence

In `L-CSS_Final_Version.tex`:
- Section IV.B, Proposition 2 (`\label{prop2}`, `\eqref{iffcond}`, lines 323–330):
  `quadBasisVec`, `quadFeatureMap`, `quadFeatureMapFin`, `quadMatMulVec`,
  `quadDataLP_posSemidef_of_bounded`, `quadDataLP_bounded_of_posSemidef`,
  `quadDataLP_bounded_iff_exists_posSemidef`.
- Section IV.B, Proposition 3 (`\label{proppoly}`, `\eqref{ifcond}`, lines 336–351):
  `auxDataMatrix`, `unvecMat_auxDataMatrix_mulVec`, `posSemidef_unvecMat_auxDataMatrix`,
  `polyDataLP_bounded_of_momentMatching`.
- Section V.C (line 590): `l1_normalize_momentMatching`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2608_24709

section Proposition2

variable {k N : ℕ}

/-- Degree-1 monomial vector `p(z) = [1; z] : Option (Fin k) → ℝ` (`none ↦ 1`, `some j ↦ z j`)
for quadratic value/Q-function approximation `𝒮^{quad}` (Section IV.B, line 322). -/
def quadBasisVec (z : Fin k → ℝ) : Option (Fin k) → ℝ
  | none => 1
  | some j => z j

@[simp, grind =]
lemma quadBasisVec_none (z : Fin k → ℝ) : quadBasisVec z none = 1 := rfl

@[simp, grind =]
lemma quadBasisVec_some (z : Fin k → ℝ) (j : Fin k) : quadBasisVec z (some j) = z j := rfl

/-- Quadratic feature map `φ(z) = vec([1; z] [1; z]ᵀ)` indexed by `Option (Fin k) × Option (Fin k)`
for `𝒮^{quad}` (Section IV.B, line 322). -/
def quadFeatureMap (z : Fin k → ℝ) : Option (Fin k) × Option (Fin k) → ℝ :=
  matVec (Matrix.vecMulVec (quadBasisVec z) (quadBasisVec z))

/-- Equivalently indexed quadratic feature map `φ(z) : Fin ((k + 1)^2) → ℝ`. -/
noncomputable def quadFeatureMapFin (z : Fin k → ℝ) :
    Fin (Fintype.card (Option (Fin k) × Option (Fin k))) → ℝ :=
  quadFeatureMap z ∘ (Fintype.equivFin (Option (Fin k) × Option (Fin k))).symm

/-- Matricized combination `mat(Φ λ)` for quadratic features `quadFeatureMapFin`. -/
noncomputable def quadMatMulVec (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ) :
    Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  unvecMat
    ((dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam) ∘
      Fintype.equivFin (Option (Fin k) × Option (Fin k)))

lemma quadMatMulVec_apply (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ)
    (a b : Option (Fin k)) :
    quadMatMulVec γ z zPlus lam a b =
      ∑ i : Fin N, lam i *
        (quadBasisVec (z i) a * quadBasisVec (z i) b -
          γ * (quadBasisVec (zPlus i) a * quadBasisVec (zPlus i) b)) := by
  simp only [quadMatMulVec, unvecMat_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
    dataMatrix_apply, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap, matVec_apply,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Top-left entry `(mat(Φ λ))_{0,0} = (1 - γ) ∑_i λ_i`. -/
theorem quadMatMulVec_none_none (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ) :
    quadMatMulVec γ z zPlus lam none none = (1 - γ) * ∑ i : Fin N, lam i := by
  rw [quadMatMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quadBasisVec_none, mul_one]
  ring

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] (c : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) c) :
    Integrable (fun w ↦ ∑ i ∈ s, g i w) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun w ↦ ∑ i ∈ insert a s, g i w) = (fun w ↦ g a w + ∑ i ∈ s, g i w) := by
      funext w
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact h1.add h2

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α] (c : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) c) :
    ∫ w, (∑ i ∈ s, g i w) ∂c = ∑ i ∈ s, ∫ w, g i w ∂c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_fn c s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- **Proposition 2, Necessity (`\label{prop2}`, line 324)**: if `q ∈ 𝒮^{quad}` and the
data-driven LP `\eqref{data-driven_LP}` is bounded for a positive finite measure `c` with
second moments, then there exists `λ ∈ ℝ^N_+ \ {0}` such that `mat(Φ λ) ⪰ 0`. -/
theorem quadDataLP_posSemidef_of_bounded
    (c : Measure (Fin k → ℝ)) [IsFiniteMeasure c] (hc_pos : 0 < c Set.univ)
    (hc_int : ∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c)
    (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (hbdd : IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
      (featureMomentVec c quadFeatureMapFin)) :
    ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      (quadMatMulVec γ z zPlus lam).PosSemidef := by
  obtain ⟨lam, hlam, hmul⟩ := (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mp hbdd
  let e := Fintype.equivFin (Option (Fin k) × Option (Fin k))
  have hmat_entry : ∀ a b : Option (Fin k),
      quadMatMulVec γ z zPlus lam a b = ∫ w, quadBasisVec w a * quadBasisVec w b ∂c := by
    intro a b
    have hj := congrFun hmul (e (a, b))
    dsimp only [e] at hj
    simpa [quadMatMulVec, unvecMat_apply, Function.comp_apply, featureMomentVec_def,
      quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap, matVec_apply,
      Matrix.vecMulVec_apply] using hj
  have hsymm : (quadMatMulVec γ z zPlus lam).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, hmat_entry]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ mul_comm _ _)
  have hpsd : (quadMatMulVec γ z zPlus lam).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
    simp only [star_trivial]
    have hquad_eq : v ⬝ᵥ (quadMatMulVec γ z zPlus lam *ᵥ v) =
        ∫ w, (v ⬝ᵥ quadBasisVec w) ^ 2 ∂c := by
      have hpoint : ∀ w : Fin k → ℝ,
          (∑ a : Option (Fin k), ∑ b : Option (Fin k),
            v a * (quadBasisVec w a * quadBasisVec w b * v b)) =
          (v ⬝ᵥ quadBasisVec w) ^ 2 := by
        intro w
        simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have hint_ab : ∀ a b : Option (Fin k),
          Integrable (fun w ↦ v a * (quadBasisVec w a * quadBasisVec w b * v b)) c := by
        intro a b
        have h1 := ((hc_int a b).const_mul (v a)).mul_const (v b)
        simpa [mul_assoc] using h1
      simp only [dotProduct, Matrix.mulVec, hmat_entry, Finset.mul_sum]
      have hinner : ∀ a : Option (Fin k),
          (∑ b : Option (Fin k), v a * ((∫ w, quadBasisVec w a * quadBasisVec w b ∂c) * v b)) =
            ∫ w, (∑ b : Option (Fin k), v a * (quadBasisVec w a * quadBasisVec w b * v b)) ∂c := by
        intro a
        rw [integral_finset_sum_fn c Finset.univ _ fun b _ ↦ hint_ab a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
        simp only [mul_assoc]
      simp_rw [hinner]
      rw [← integral_finset_sum_fn c Finset.univ _ fun a _ ↦
        integrable_finset_sum_fn c Finset.univ _ fun b _ ↦ hint_ab a b]
      exact integral_congr_ae (Eventually.of_forall hpoint)
    rw [hquad_eq]
    exact integral_nonneg fun w ↦ sq_nonneg _
  have hne : lam ≠ 0 := by
    intro hzero
    have h00 := hmat_entry none none
    rw [quadMatMulVec_none_none, hzero] at h00
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, quadBasisVec_none, mul_one,
      integral_const, smul_eq_mul, Measure.real] at h00
    have hfin : c Set.univ ≠ ⊤ := measure_ne_top c Set.univ
    have hpos : 0 < (c Set.univ).toReal := ENNReal.toReal_pos hc_pos.ne' hfin
    linarith
  exact ⟨lam, hlam, hne, hpsd⟩

/-- Schur complement covariance matrix `Cov = m₀⁻¹ M_{11} - μ μᵀ` for a positive semidefinite
quadratic moment matrix `M` with `m₀ = M none none > 0`. -/
private noncomputable def schurCovMatrix (M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  let m₀ := M none none
  let μ : Fin k → ℝ := fun j ↦ m₀⁻¹ * M (some j) none
  Matrix.of fun i j ↦ m₀⁻¹ * M (some i) (some j) - μ i * μ j

private theorem posSemidef_schurCovMatrix
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none) :
    (schurCovMatrix M).PosSemidef := by
  have hsymmM : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hsymmCov : (schurCovMatrix M).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, schurCovMatrix, Matrix.of_apply]
    have hij : M (some j) (some i) = M (some i) (some j) :=
      congrFun (congrFun hsymmM (some i)) (some j)
    rw [hij]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymmCov) fun v ↦ ?_
  simp only [star_trivial]
  let m₀ := M none none
  let μ : Fin k → ℝ := fun j ↦ m₀⁻¹ * M (some j) none
  let w : Option (Fin k) → ℝ := fun o ↦ Option.elim o (-(v ⬝ᵥ μ)) v
  have hw_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa using hM.dotProduct_mulVec_nonneg w
  have hrow_symm : ∀ j : Fin k, M none (some j) = M (some j) none := fun j ↦
    congrFun (congrFun hsymmM (some j)) none
  have hquad_id : w ⬝ᵥ (M *ᵥ w) = m₀ * (v ⬝ᵥ (schurCovMatrix M *ᵥ v)) := by
    have hm₀_ne : m₀ ≠ 0 := hm₀.ne'
    have hm₀_mul : m₀ * m₀⁻¹ = 1 := mul_inv_cancel₀ hm₀_ne
    simp only [w, dotProduct, Matrix.mulVec, Fintype.sum_option, Option.elim_none, Option.elim_some,
      schurCovMatrix, Matrix.of_apply, hrow_symm]
    change (-(v ⬝ᵥ μ)) * (m₀ * (-(v ⬝ᵥ μ)) + ∑ x : Fin k, M (some x) none * v x) +
        ∑ x : Fin k, v x * (M (some x) none * (-(v ⬝ᵥ μ)) +
          ∑ y : Fin k, M (some x) (some y) * v y) =
      m₀ * ∑ x : Fin k, v x * ∑ y : Fin k, (m₀⁻¹ * M (some x) (some y) - μ x * μ y) * v y
    have h1 : (∑ x : Fin k, M (some x) none * v x) = m₀ * (v ⬝ᵥ μ) := by
      simp only [μ, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc M (some x) none * v x = (m₀ * m₀⁻¹) * M (some x) none * v x := by
            rw [hm₀_mul, one_mul]
        _ = m₀ * (v x * (m₀⁻¹ * M (some x) none)) := by ring
    have h2 : (∑ x : Fin k, v x * (-(v ⬝ᵥ μ) * M (some x) none)) =
        -(m₀ * (v ⬝ᵥ μ) ^ 2) := by
      have hsum : (∑ x : Fin k, v x * M (some x) none) = m₀ * (v ⬝ᵥ μ) := by
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      calc (∑ x : Fin k, v x * (-(v ⬝ᵥ μ) * M (some x) none))
          = -(v ⬝ᵥ μ) * ∑ x : Fin k, v x * M (some x) none := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = -(v ⬝ᵥ μ) * (m₀ * (v ⬝ᵥ μ)) := by rw [hsum]
        _ = -(m₀ * (v ⬝ᵥ μ) ^ 2) := by ring
    have h3 : (∑ x : Fin k, v x * ∑ y : Fin k,
          (m₀⁻¹ * M (some x) (some y) - μ x * μ y) * v y) =
        m₀⁻¹ * (∑ x : Fin k, v x * ∑ y : Fin k, M (some x) (some y) * v y) -
          (v ⬝ᵥ μ) ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      · simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    have hexpand : ∑ x : Fin k, v x * (M (some x) none * (-(v ⬝ᵥ μ)) +
          ∑ y : Fin k, M (some x) (some y) * v y) =
        (∑ x : Fin k, v x * (-(v ⬝ᵥ μ) * M (some x) none)) +
          ∑ x : Fin k, v x * ∑ y : Fin k, M (some x) (some y) * v y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hexpand, h1, h2, h3]
    have hzero_term : -(v ⬝ᵥ μ) * (m₀ * -(v ⬝ᵥ μ) + m₀ * (v ⬝ᵥ μ)) = 0 := by ring
    have hcancel : m₀ * (m₀⁻¹ * ∑ x : Fin k, v x * ∑ y : Fin k,
        M (some x) (some y) * v y) =
        ∑ x : Fin k, v x * ∑ y : Fin k, M (some x) (some y) * v y := by
      rw [← mul_assoc, hm₀_mul, one_mul]
    linarith
  rw [hquad_id] at hw_nonneg
  exact nonneg_of_mul_nonneg_right hw_nonneg hm₀

/-- Spectral square-root columns `b_r(i) = √(λ_r) U_{i,r}` of a positive semidefinite matrix `Cov`
satisfying `∑_r b_r(i) b_r(j) = Cov_{i,j}`. -/
private noncomputable def psdFactorCols {Cov : Matrix (Fin k) (Fin k) ℝ} (hCov : Cov.PosSemidef)
    (r : Fin k) : Fin k → ℝ :=
  fun i ↦ Real.sqrt (hCov.isHermitian.eigenvalues r) *
    (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r

private theorem sum_psdFactorCols_mul {Cov : Matrix (Fin k) (Fin k) ℝ} (hCov : Cov.PosSemidef)
    (i j : Fin k) :
    ∑ r : Fin k, psdFactorCols hCov r i * psdFactorCols hCov r j = Cov i j := by
  have hspec := hCov.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hij := congrFun (congrFun hspec i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq, star_trivial, mul_ite, mul_zero] at hij
  rw [hij]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hev : 0 ≤ hCov.isHermitian.eigenvalues r := hCov.eigenvalues_nonneg r
  dsimp [psdFactorCols]
  have hsq : Real.sqrt (hCov.isHermitian.eigenvalues r) *
      Real.sqrt (hCov.isHermitian.eigenvalues r) = hCov.isHermitian.eigenvalues r :=
    Real.mul_self_sqrt hev
  calc Real.sqrt (hCov.isHermitian.eigenvalues r) *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r *
        (Real.sqrt (hCov.isHermitian.eigenvalues r) *
          (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) j r)
      = (Real.sqrt (hCov.isHermitian.eigenvalues r) *
          Real.sqrt (hCov.isHermitian.eigenvalues r)) *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) j r := by ring
    _ = (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r *
        hCov.isHermitian.eigenvalues r *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) j r := by rw [hsq]; ring

private lemma integrable_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α)
    (hfin : ∀ j ∈ s, IsFiniteMeasure (μ j)) (f : α → ℝ) (hf : ∀ j ∈ s, Integrable f (μ j)) :
    Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    exact h1.add_measure h2

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α)
    (hfin : ∀ j ∈ s, IsFiniteMeasure (μ j)) (f : α → ℝ) (hf : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_dirac s μ
      (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj)) f
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_measure h1 h2,
      ih (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Explicit finitely supported Dirac measure matching any positive semidefinite degree-2 moment
matrix `M` with `M none none > 0` on `ℝ^k`. -/
private noncomputable def quadMomentMeasure {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ}
    (hM : M.PosSemidef) (hm₀ : 0 < M none none) : Measure (Fin k → ℝ) :=
  if _ : k = 0 then
    ENNReal.ofReal (M none none) • Measure.dirac 0
  else
    let m₀ := M none none
    let μ : Fin k → ℝ := fun j ↦ m₀⁻¹ * M (some j) none
    let b := psdFactorCols (posSemidef_schurCovMatrix hM hm₀)
    ∑ r : Fin k, ENNReal.ofReal (m₀ / (2 * (k : ℝ))) •
      (Measure.dirac (μ + Real.sqrt k • b r) + Measure.dirac (μ - Real.sqrt k • b r))

private theorem quadMomentMeasure_isFiniteMeasure
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none) :
    IsFiniteMeasure (quadMomentMeasure hM hm₀) := by
  dsimp [quadMomentMeasure]
  split_ifs
  · exact ⟨by simp⟩
  · exact ⟨by simp [ENNReal.mul_lt_top]⟩

private theorem quadMomentMeasure_integral_quadBasis
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none)
    (a b : Option (Fin k)) :
    ∫ w, quadBasisVec w a * quadBasisVec w b ∂(quadMomentMeasure hM hm₀) = M a b := by
  have hsymmM : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  dsimp [quadMomentMeasure]
  split_ifs with hk
  · subst hk
    cases a with
    | none =>
      cases b with
      | none =>
        rw [integral_smul_measure, integral_dirac]
        simp [ENNReal.toReal_ofReal hm₀.le]
      | some j => exact Fin.elim0 j
    | some i => exact Fin.elim0 i
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hw_nonneg : 0 ≤ M none none / (2 * (k : ℝ)) := by positivity
    rw [integral_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _ fun r _ ↦ ?_]
    · have hterm : ∀ r : Fin k,
          ∫ w, quadBasisVec w a * quadBasisVec w b ∂
            (ENNReal.ofReal (M none none / (2 * (k : ℝ))) •
              (Measure.dirac (fun j ↦ (M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
               Measure.dirac (fun j ↦ (M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j))) =
          (M none none / (2 * (k : ℝ))) *
            ((quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) a *
              quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) b) +
             (quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) a *
              quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) b)) := by
        intro r
        rw [integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac,
          smul_eq_mul, ENNReal.toReal_ofReal hw_nonneg]
        · exact integrable_dirac (eNorm_lt_top)
        · exact integrable_dirac (eNorm_lt_top)
      refine (Finset.sum_congr rfl fun r _ ↦ hterm r).trans ?_
      cases a with
      | none =>
        cases b with
        | none =>
          simp only [quadBasisVec_none, mul_one]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
          ring
        | some j =>
          simp only [quadBasisVec_none, quadBasisVec_some, one_mul]
          have hpair : ∀ r : Fin k,
              ((M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
              ((M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) =
              2 * ((M none none)⁻¹ * M (some j) none) := fun _ ↦ by ring
          simp_rw [hpair]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hm₀_ne : M none none ≠ 0 := hm₀.ne'
          have hsym : M none (some j) = M (some j) none := congrFun (congrFun hsymmM (some j)) none
          rw [hsym]
          field_simp
      | some i =>
        cases b with
        | none =>
          simp only [quadBasisVec_some, quadBasisVec_none, mul_one]
          have hpair : ∀ r : Fin k,
              ((M none none)⁻¹ * M (some i) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) +
              ((M none none)⁻¹ * M (some i) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) =
              2 * ((M none none)⁻¹ * M (some i) none) := fun _ ↦ by ring
          simp_rw [hpair]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hm₀_ne : M none none ≠ 0 := hm₀.ne'
          field_simp
        | some j =>
          simp only [quadBasisVec_some]
          let μi := (M none none)⁻¹ * M (some i) none
          let μj := (M none none)⁻¹ * M (some j) none
          have hpair : ∀ r : Fin k,
              (μi + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                (μj + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
              (μi - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                (μj - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) =
              2 * (μi * μj) + 2 * (k : ℝ) *
                (psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i *
                  psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) := by
            intro r
            have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
            calc (μi + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                  (μj + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
                (μi - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                  (μj - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j)
                = 2 * (μi * μj) + 2 * (Real.sqrt k * Real.sqrt k) *
                  (psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i *
                    psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) := by ring
              _ = 2 * (μi * μj) + 2 * (k : ℝ) *
                  (psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i *
                    psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) := by rw [hsq]
          refine (Finset.sum_congr rfl fun r _ ↦ by rw [hpair r]).trans ?_
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_psdFactorCols_mul (posSemidef_schurCovMatrix hM hm₀) i j]
          simp only [schurCovMatrix, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hm₀_ne : M none none ≠ 0 := hm₀.ne'
          dsimp [μi, μj]
          field_simp
          ring
    · exact ((integrable_dirac (eNorm_lt_top)).add_measure
        (integrable_dirac (eNorm_lt_top))).smul_measure ENNReal.ofReal_ne_top

private theorem quadMomentMeasure_integrable_quadBasis
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none)
    (a b : Option (Fin k)) :
    Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) (quadMomentMeasure hM hm₀) := by
  dsimp [quadMomentMeasure]
  split_ifs
  · exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  · exact integrable_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _ fun _ _ ↦
      ((integrable_dirac (eNorm_lt_top)).add_measure
        (integrable_dirac (eNorm_lt_top))).smul_measure ENNReal.ofReal_ne_top

/-- **Proposition 2, Sufficiency (`\label{prop2}`, lines 324–330)**: on `Z = ℝ^k` with `0 ≤ γ < 1`
and `0 ≤ ℓVec`, if there exists `λ ∈ ℝ^N_+ \ {0}` such that `mat(Φ λ) ⪰ 0` (`\eqref{iffcond}`),
then there exists a positive finite measure `c` on `ℝ^k` whose moment vector equals `Φ λ` and for
which the data-driven LP `\eqref{data-driven_LP}` admits a finite optimal solution. -/
theorem quadDataLP_bounded_of_posSemidef
    {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    (hpsd : (quadMatMulVec γ z zPlus lam).PosSemidef) :
    ∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧
      (∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
      featureMomentVec c quadFeatureMapFin = dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam ∧
      IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadFeatureMapFin) := by
  have hm₀ : 0 < quadMatMulVec γ z zPlus lam none none := by
    rw [quadMatMulVec_none_none]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hsum_pos : 0 < ∑ i : Fin N, lam i := by
      have hne_i : ∃ i : Fin N, lam i ≠ 0 := Function.ne_iff.mp hne
      obtain ⟨i₀, hi₀⟩ := hne_i
      have hpos_i₀ : 0 < lam i₀ := lt_of_le_of_ne (hlam i₀) hi₀.symm
      exact Finset.sum_pos' (fun i _ ↦ hlam i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
    exact mul_pos h1γ hsum_pos
  let c := quadMomentMeasure hpsd hm₀
  have hfin : IsFiniteMeasure c := quadMomentMeasure_isFiniteMeasure hpsd hm₀
  have hmom :
      featureMomentVec c quadFeatureMapFin = dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam := by
    let e := Fintype.equivFin (Option (Fin k) × Option (Fin k))
    ext j
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
    have heq := quadMomentMeasure_integral_quadBasis hpsd hm₀ a b
    dsimp only [e, c]
    simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
      matVec_apply, Matrix.vecMulVec_apply, quadMatMulVec, unvecMat_apply] using heq
  have hc_pos : 0 < c Set.univ := by
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hc_zero : quadMomentMeasure hpsd hm₀ = 0 := Measure.measure_univ_eq_zero.mp hzero
    have h00 := quadMomentMeasure_integral_quadBasis hpsd hm₀ none none
    rw [hc_zero, integral_zero_measure] at h00
    linarith
  refine ⟨c, hfin, hc_pos, quadMomentMeasure_integrable_quadBasis hpsd hm₀, hmom, ?_⟩
  rw [hmom]
  exact (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mpr ⟨lam, hlam, rfl⟩

/-- **Proposition 2 (`\label{prop2}`, lines 323–330)**: for quadratic features `q ∈ 𝒮^{quad}` on
`ℝ^k` (`γ < 1`, `0 ≤ ℓVec`), there exists a positive finite measure `c` with finite second moments
for which the data-driven LP `\eqref{data-driven_LP}` is bounded if and only if there exists
`λ ∈ ℝ^N_+ \ {0}` such that `mat(Φ λ) ⪰ 0` (`\eqref{iffcond}`). -/
theorem quadDataLP_bounded_iff_exists_posSemidef
    {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    (∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧
        (∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
        IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
          (featureMomentVec c quadFeatureMapFin)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
        (quadMatMulVec γ z zPlus lam).PosSemidef := by
  constructor
  · rintro ⟨c, hfin, hc_pos, hc_int, hbdd⟩
    exact quadDataLP_posSemidef_of_bounded c hc_pos hc_int γ z zPlus ℓVec hℓ hbdd
  · rintro ⟨lam, hlam, hne, hpsd⟩
    obtain ⟨c, hfin, hc_pos, hc_int, _, hbdd⟩ :=
      quadDataLP_bounded_of_posSemidef hγ₁ z zPlus ℓVec hℓ hlam hne hpsd
    exact ⟨c, hfin, hc_pos, hc_int, hbdd⟩

end Proposition2

section Proposition3

variable {k N M : ℕ}

/-- Auxiliary data matrix `Φ_A` whose `j`-th column is `φ(y_j)` for auxiliary state-action samples
`y_1, ..., y_M ∈ Z` (Section IV.B, line 332). -/
def auxDataMatrix {r : ℕ} (φ : (Fin k → ℝ) → (Fin r → ℝ))
    (y : Fin M → (Fin k → ℝ)) : Matrix (Fin r) (Fin M) ℝ :=
  Matrix.of fun p j ↦ φ (y j) p

@[simp, grind =]
lemma auxDataMatrix_apply {r : ℕ} (φ : (Fin k → ℝ) → (Fin r → ℝ))
    (y : Fin M → (Fin k → ℝ)) (p : Fin r) (j : Fin M) :
    auxDataMatrix φ y p j = φ (y j) p := rfl

/-- Explicit matrix formula `mat(Φ_A μ) = ∑_{j=1}^M μ_j p(y_j) p(y_j)ᵀ`
(Proposition 3, `\eqref{ifcond}`, line 341). -/
theorem unvecMat_auxDataMatrix_mulVec (d : ℕ) (y : Fin M → (Fin k → ℝ)) (mu : Fin M → ℝ) :
    unvecMat
        ((auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)) =
      ∑ j : Fin M, mu j • Matrix.vecMulVec (monomialVec d (y j)) (monomialVec d (y j)) := by
  ext a b
  simp only [unvecMat_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
    auxDataMatrix_apply, polyFeatureMapFin_apply, Equiv.symm_apply_apply, polyFeatureMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive semidefiniteness `mat(Φ_A μ) ⪰ 0` for any `μ ≥ 0` (Section IV.B, line 349). -/
theorem posSemidef_unvecMat_auxDataMatrix (d : ℕ) (y : Fin M → (Fin k → ℝ))
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j) :
    (unvecMat
      ((auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu) ∘
        Fintype.equivFin (MonomialIdx k d × MonomialIdx k d))).PosSemidef := by
  rw [unvecMat_auxDataMatrix_mulVec]
  have hsymm : (∑ j : Fin M, mu j •
      Matrix.vecMulVec (monomialVec d (y j)) (monomialVec d (y j))).IsSymm := by
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  have hquad_sum :
      (∑ idx : Fin M, mu idx * (v ⬝ᵥ monomialVec d (y idx)) ^ 2) =
        star v ⬝ᵥ ((∑ idx : Fin M, mu idx •
          Matrix.vecMulVec (monomialVec d (y idx)) (monomialVec d (y idx))) *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  rw [← hquad_sum]
  exact Finset.sum_nonneg fun idx _ ↦ mul_nonneg (hmu idx) (sq_nonneg _)

/-- **Proposition 3** of Martinelli et al. (`arXiv:2608.24709v1`,
lines 336–348): for polynomial features `q ∈ 𝒮^{poly}` and auxiliary points `y_1, ..., y_M ∈ Z`,
if there exist `λ ∈ ℝ^N_+ \ {0}` and `μ ∈ ℝ^M_+ \ {0}` such that `mat(Φ λ) = mat(Φ_A μ)`
(`\eqref{ifcond}`), then selecting the discrete Dirac measure `c = ∑_{j=1}^M μ_j δ_{y_j}` yields
`c(Z) > 0`, `∫ φ(z) c(dz) = Φ λ = Φ_A μ`, and a finite optimal value for the data-driven LP
`\eqref{data-driven_LP}`. -/
theorem polyDataLP_bounded_of_momentMatching
    {Z : Set (Fin k → ℝ)} (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (y : Fin M → (Fin k → ℝ)) (hy : ∀ j : Fin M, y j ∈ Z)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i)
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j) (hmu_ne : mu ≠ 0)
    (hmatch : unvecMat
        ((dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)) =
      unvecMat
        ((auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d))) :
    let c : Measure (Fin k → ℝ) := ∑ j : Fin M, ENNReal.ofReal (mu j) • Measure.dirac (y j)
    IsFiniteMeasure c ∧ 0 < c Z ∧
      featureMomentVec c (polyFeatureMapFin d) = dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam ∧
      featureMomentVec c (polyFeatureMapFin d) = auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu ∧
      IsDataLPBounded (dataMatrix (polyFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polyFeatureMapFin d)) := by
  intro c
  have hfin : IsFiniteMeasure c := by
    change IsFiniteMeasure (∑ j : Fin M, ENNReal.ofReal (mu j) • Measure.dirac (y j))
    exact ⟨by simp⟩
  have hcZ : 0 < c Z := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hmu_ne
    have hpos_j₀ : 0 < mu j₀ := lt_of_le_of_ne (hmu j₀) hj₀.symm
    have hle : (ENNReal.ofReal (mu j₀) • Measure.dirac (y j₀)) Z ≤ c Z := by
      dsimp only [c]
      rw [← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
      exact Finset.single_le_sum
        (f := fun j : Fin M ↦ (ENNReal.ofReal (mu j) • Measure.dirac (y j)) Z)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
    have hdir : (ENNReal.ofReal (mu j₀) • Measure.dirac (y j₀)) Z = ENNReal.ofReal (mu j₀) := by
      simp [Measure.dirac_apply_of_mem (hy j₀)]
    rw [hdir] at hle
    exact (ENNReal.ofReal_pos.mpr hpos_j₀).trans_le hle
  have hmom_aux : featureMomentVec c (polyFeatureMapFin d) =
      auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu := by
    ext p
    dsimp only [c]
    rw [featureMomentVec_def,
      integral_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _
        fun _ _ ↦ (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top]
    simp only [integral_smul_measure, integral_dirac, Matrix.mulVec, dotProduct,
      auxDataMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hmu j), smul_eq_mul, mul_comm]
  have hvec_eq : auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu =
      dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam := by
    let e := Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)
    ext p
    obtain ⟨ab, rfl⟩ := e.surjective p
    have hab := congrFun (congrFun hmatch ab.1) ab.2
    dsimp only [e]
    simpa [unvecMat_apply, Function.comp_apply, Equiv.symm_apply_apply] using hab.symm
  have hmom_data : featureMomentVec c (polyFeatureMapFin d) =
      dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam :=
    hmom_aux.trans hvec_eq
  refine ⟨hfin, hcZ, hmom_data, hmom_aux, ?_⟩
  rw [hmom_data]
  exact (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mpr ⟨lam, hlam, rfl⟩

/-- **Scale normalization** (Section V.C, line 590): any nontrivial nonnegative solution
`(λ, μ)` to the moment-matching system `\eqref{ifcond}` normalizes to `λ̃ = (‖λ‖_1)⁻¹ λ` with
`‖λ̃‖_1 = ∑_i λ̃_i = 1` and `μ̃ = (‖λ‖_1)⁻¹ μ`, preserving `mat(Φ λ̃) = mat(Φ_A μ̃)`. -/
theorem l1_normalize_momentMatching {r : ℕ}
    (Φ : Matrix (Fin r) (Fin N) ℝ) (Φ_A : Matrix (Fin r) (Fin M) ℝ)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j)
    (hmatch : Φ *ᵥ lam = Φ_A *ᵥ mu) :
    let s : ℝ := ∑ i : Fin N, lam i
    let lamNorm : Fin N → ℝ := s⁻¹ • lam
    let muNorm : Fin M → ℝ := s⁻¹ • mu
    (∀ i : Fin N, 0 ≤ lamNorm i) ∧
      (∑ i : Fin N, lamNorm i) = 1 ∧
      (∀ j : Fin M, 0 ≤ muNorm j) ∧
      Φ *ᵥ lamNorm = Φ_A *ᵥ muNorm := by
  intro s lamNorm muNorm
  have hs_pos : 0 < s := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hpos_i₀ : 0 < lam i₀ := lt_of_le_of_ne (hlam i₀) hi₀.symm
    exact Finset.sum_pos' (fun i _ ↦ hlam i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hlam i), ?_,
    fun j ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hmu j), ?_⟩
  · dsimp only [lamNorm]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  · dsimp only [lamNorm, muNorm]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmatch]

end Proposition3

end Papers.arxiv_2608_24709
