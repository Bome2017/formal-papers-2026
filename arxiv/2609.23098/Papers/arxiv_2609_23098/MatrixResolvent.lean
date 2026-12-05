module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.LiftedMulOperators
public import Papers.arxiv_2609_23098.ScalarResolvent

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Matrix One-Step Resolvent Bound on `L²(π; S₂^d)`

Formalization of the matrix one-step operator bound (`\label{lem:matrix-one-step}`) from
Section 3 of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov
chains"* (`arXiv:2609.23098v1`), proved under standard Lean axioms.

## Main declarations

* `posSemidef_sub_smul_iff_le`, `posSemidef_smul_sub_iff_le`, `posSemidef_re_dotProduct_bounds`,
  `norm_le_max_abs_of_loewner`: Loewner order equivalences and entrywise norm bounds.
* `hsMatrix_integral_eq_zero_of_entrywise`, `integral_symAnticommOp_eq_zero`: transfer of
  entrywise `π`-mean zero `𝔼_π[F] = 0` to `HSMatrix d` and `T_{F,φ}(Z)`.
* `symAnticommEig`, `symAnticommFunc`: spectral functional calculus `g(T_{F,φ})` on `HSMatrix d`.
* `matrix_resolvent_criterion`: lifted Schur-complement resolvent criterion (`\label{eq:op-iff}`).
* `matrix_one_step_bound`, `matrix_one_step_bound_seq`: the matrix one-step operator bound
  (`\label{lem:matrix-one-step}`).

## Source correspondence

* Section 3, matrix one-step operator bound (`\label{lem:matrix-one-step}`,
  `main.tex`, lines 803–884, `\label{eq:finite-rank-decom}`,
  `\label{eq:op-iff}`):
  `posSemidef_sub_smul_iff_le`, `posSemidef_smul_sub_iff_le`, `posSemidef_re_dotProduct_bounds`,
  `norm_le_max_abs_of_loewner`, `hsMatrix_integral_eq_zero_of_entrywise`,
  `integral_symAnticommOp_eq_zero`, `symAnticommFunc`, `matrix_resolvent_criterion`,
  `matrix_one_step_bound`, `matrix_one_step_bound_seq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProduct Matrix MatrixOrder ComplexOrder Matrix.Norms.Elementwise

section MatrixResolvent

/-- Local rational normed-algebra structure on complex continuous endomorphisms. -/
local instance instNormedAlgebraRatCLMRes (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Loewner order and entrywise Bochner expectation helpers -/

/-- `(F - a I_d).PosSemidef` is equivalent to `(a : ℂ) • 1 ≤ F` in the Loewner order. -/
theorem posSemidef_sub_smul_iff_le {d : Type*} [DecidableEq d]
    (F : Matrix d d ℂ) (a : ℝ) :
    (F - (a : ℂ) • (1 : Matrix d d ℂ)).PosSemidef ↔ (a : ℂ) • (1 : Matrix d d ℂ) ≤ F :=
  Matrix.le_iff.symm

/-- `(b I_d - F).PosSemidef` is equivalent to `F ≤ (b : ℂ) • 1` in the Loewner order. -/
theorem posSemidef_smul_sub_iff_le {d : Type*} [DecidableEq d]
    (F : Matrix d d ℂ) (b : ℝ) :
    ((b : ℂ) • (1 : Matrix d d ℂ) - F).PosSemidef ↔ F ≤ (b : ℂ) • (1 : Matrix d d ℂ) :=
  Matrix.le_iff.symm

/-- Quadratic-form Loewner sandwich: `(F - a I_d).PosSemidef` and `(b I_d - F).PosSemidef`
imply `a * Re(vᴴ v) ≤ Re(vᴴ F v) ≤ b * Re(vᴴ v)` for every `v : d → ℂ`. -/
theorem posSemidef_re_dotProduct_bounds {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} {a b : ℝ}
    (ha : (F - (a : ℂ) • (1 : Matrix d d ℂ)).PosSemidef)
    (hb : ((b : ℂ) • (1 : Matrix d d ℂ) - F).PosSemidef) (v : d → ℂ) :
    a * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (F *ᵥ v)).re ∧
      (star v ⬝ᵥ (F *ᵥ v)).re ≤ b * (star v ⬝ᵥ v).re := by
  have h1 := ha.re_dotProduct_nonneg v; have h2 := hb.re_dotProduct_nonneg v
  rw [RCLike.re_eq_complex_re, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1 h2
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

private lemma hermitian_eigenvalues_bounds {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {a b : ℝ}
    (ha : (a : ℂ) • (1 : Matrix d d ℂ) ≤ F) (hb : F ≤ (b : ℂ) • (1 : Matrix d d ℂ)) (i : d) :
    a ≤ hF.eigenvalues i ∧ hF.eigenvalues i ≤ b := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hspec : Uᴴ * F * U = Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᴴ) * U = _
    calc Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᴴ) * U
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hdiag_quad (M : Matrix d d ℂ) (hM : M.PosSemidef) : 0 ≤ ((Uᴴ * M * U) i i).re := by
    have hq := (Complex.nonneg_iff.mp ((hM.conjTranspose_mul_mul_same U).2 (Finsupp.single i 1))).1
    simpa [Finsupp.single_apply] using hq
  have ha_entry : ((Uᴴ * (F - (a : ℂ) • 1) * U) i i).re = hF.eigenvalues i - a := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hspec, hUU]; simp
  have hb_entry : ((Uᴴ * ((b : ℂ) • 1 - F) * U) i i).re = b - hF.eigenvalues i := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hspec, hUU]; simp
  have h1 := hdiag_quad (F - (a : ℂ) • 1) ha; have h2 := hdiag_quad ((b : ℂ) • 1 - F) hb
  rw [ha_entry] at h1; rw [hb_entry] at h2; exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

omit [MeasurableSpace 𝒳] in
/-- Entrywise matrix norm bound `‖F‖ ≤ max |a| |b|` for a Hermitian matrix satisfying
`a I_d ⪯ F ⪯ b I_d`. -/
theorem norm_le_max_abs_of_loewner {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {a b : ℝ}
    (ha : (a : ℂ) • (1 : Matrix d d ℂ) ≤ F) (hb : F ≤ (b : ℂ) • (1 : Matrix d d ℂ)) :
    ‖F‖ ≤ max |a| |b| := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues)
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  have hspec : F = U * D * Uᴴ := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [U, D, Matrix.star_eq_conjTranspose]
  have hrow_sq (r : d) : ∑ k : d, ‖U r k‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hUU' r) r)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hentry : F i j = ∑ k : d, U i k * (hF.eigenvalues k : ℂ) * star (U j k) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [D, Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.conjTranspose_apply, RCLike.star_def, mul_assoc]
  rw [hentry]
  calc ‖∑ k : d, U i k * (hF.eigenvalues k : ℂ) * star (U j k)‖
    _ ≤ ∑ k : d, ‖U i k * (hF.eigenvalues k : ℂ) * star (U j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : d, max |a| |b| * ((‖U i k‖ ^ 2 + ‖U j k‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
        have heig_le : |hF.eigenvalues k| ≤ max |a| |b| := by
          obtain ⟨hlo, hhi⟩ := hermitian_eigenvalues_bounds hF ha hb k
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
            by linarith [le_abs_self b, le_max_right |a| |b|]⟩
        have hamgm : ‖U i k‖ * ‖U j k‖ ≤ (‖U i k‖ ^ 2 + ‖U j k‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖U i k‖ - ‖U j k‖)]
        calc ‖U i k‖ * |hF.eigenvalues k| * ‖U j k‖
          _ = |hF.eigenvalues k| * (‖U i k‖ * ‖U j k‖) := by ring
          _ ≤ max |a| |b| * ((‖U i k‖ ^ 2 + ‖U j k‖ ^ 2) / 2) :=
              mul_le_mul heig_le hamgm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = max |a| |b| * ((∑ k : d, ‖U i k‖ ^ 2 + ∑ k : d, ‖U j k‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = max |a| |b| := by rw [hrow_sq i, hrow_sq j]; ring

/-- Entrywise `π`-mean zero implies `∫ x, (⟨F x⟩ : HSMatrix d) ∂π = 0`. -/
theorem hsMatrix_integral_eq_zero_of_entrywise {d : Type*} [Fintype d] (π : Measure 𝒳)
    {F : 𝒳 → Matrix d d ℂ} (hint : Integrable (fun x ↦ (⟨F x⟩ : HSMatrix d)) π)
    (hmean : ∀ i j, ∫ x, F x i j ∂π = 0) :
    ∫ x, (⟨F x⟩ : HSMatrix d) ∂π = 0 := by
  apply HSMatrix.ext; ext i j
  rw [HSMatrix.toMatrix_zero, Matrix.zero_apply, ← entryCLM_apply,
    ← (entryCLM d i j).integral_comp_comm hint]
  simp only [entryCLM_apply]; exact hmean i j

/-- If `∫ x, (⟨F x⟩ : HSMatrix d) ∂π = 0` and `x ↦ ⟨F x⟩` is integrable, then the Bochner
expectation `∫ x, symAnticommOp (F x) φ Z ∂π` vanishes for every `φ : ℝ` and `Z : HSMatrix d`. -/
theorem integral_symAnticommOp_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) {F : 𝒳 → Matrix d d ℂ}
    (hint : Integrable (fun x ↦ (⟨F x⟩ : HSMatrix d)) π)
    (hmean : ∫ x, (⟨F x⟩ : HSMatrix d) ∂π = 0) (φ : ℝ) (Z : HSMatrix d) :
    ∫ x, symAnticommOp (F x) φ Z ∂π = 0 := by
  let L : HSMatrix d →L[ℂ] HSMatrix d :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ ((Real.cos φ / 2 : ℝ) : ℂ) • (A * Z + Z * A)
        map_add' := fun _ _ ↦ by simp only [add_mul, mul_add, smul_add]; abel
        map_smul' := fun _ _ ↦ by
          simp only [RingHom.id_apply, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul]
          ring_nf }
      (|Real.cos φ / 2| * (2 * ‖Z‖)) fun A ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hmul : ‖A * Z + Z * A‖ ≤ 2 * ‖Z‖ * ‖A‖ :=
          (norm_add_le _ _).trans (by linarith [norm_mul_le A Z, norm_mul_le Z A])
        exact (mul_le_mul_of_nonneg_left hmul (abs_nonneg _)).trans_eq (by ring)
  have heq : (fun x ↦ symAnticommOp (F x) φ Z) =
      fun x ↦ (L.restrictScalars ℝ) (⟨F x⟩ : HSMatrix d) := by
    ext x; rw [symAnticommOp_apply]; rfl
  rw [heq, (L.restrictScalars ℝ).integral_comp_comm hint, hmean, map_zero]

/-! ### Spectral functional calculus for `symAnticommOp` on `HSMatrix d` -/

/-- Eigenvalue `(cos φ / 2) * (μ_i + μ_j)` of `symAnticommOp F φ` on the `(i, j)` outer-product
eigenmode `v_i v_jᴴ` of a Hermitian matrix `F`. -/
def symAnticommEig {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (i j : d) : ℝ :=
  Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2)

/-- Definition lemma for `symAnticommEig`. -/
theorem symAnticommEig_def {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (i j : d) :
    symAnticommEig hF φ i j = Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2) := (rfl)

private lemma trace_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hUU : Uᴴ * U = 1) (A B : Matrix d d ℂ) :
    Matrix.trace (U * (A * (Uᴴ * (U * (B * Uᴴ))))) = Matrix.trace (A * B) := by
  calc Matrix.trace (U * (A * (Uᴴ * (U * (B * Uᴴ)))))
    _ = Matrix.trace ((A * (Uᴴ * (U * (B * Uᴴ)))) * U) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (A * ((Uᴴ * U) * B * (Uᴴ * U))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A * B) := by simp only [hUU, Matrix.one_mul, Matrix.mul_one]

/-- Spectral functional calculus `g(T_{F,φ})` on `HSMatrix d` for a Hermitian matrix `F` and
real function `g : ℝ → ℝ`, acting by `g((cos φ / 2)(μ_i + μ_j))` on each outer-product
eigenmode `v_i v_jᴴ`. -/
def symAnticommFunc {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) :
    HSMatrix d →L[ℂ] HSMatrix d :=
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  let M_op : HSMatrix d →ₗ[ℂ] HSMatrix d :=
    { toFun := fun Z ↦
        ⟨U * (Matrix.of fun i j ↦
          ((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j) * Uᴴ⟩
      map_add' := fun Z₁ Z₂ ↦ by
        apply HSMatrix.ext; dsimp only
        rw [HSMatrix.toMatrix_add, HSMatrix.toMatrix_add, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; simp [Matrix.add_mul, mul_add]
      map_smul' := fun c Z ↦ by
        apply HSMatrix.ext; dsimp only
        rw [RingHom.id_apply, HSMatrix.toMatrix_smul, HSMatrix.toMatrix_smul,
          ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; simp [smul_eq_mul]; ring }
  LinearMap.mkContinuous M_op
    (∑ i : d, ∑ j : d, |g (symAnticommEig hF φ i j)|) fun Z ↦ by
      have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
      have hunit_norm (A : Matrix d d ℂ) :
          ‖(⟨U * A * Uᴴ⟩ : HSMatrix d)‖ = ‖(⟨A⟩ : HSMatrix d)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [HSMatrix.norm_sq_eq_re_trace, HSMatrix.norm_sq_eq_re_trace]; dsimp only
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [trace_conj_unitary (Unitary.coe_star_mul_self hF.eigenvectorUnitary) Aᴴ A]
      have hnorm_W : ‖(⟨Uᴴ * Z.toMatrix * U⟩ : HSMatrix d)‖ = ‖Z‖ := by
        rw [← hunit_norm (Uᴴ * Z.toMatrix * U)]; congr 2
        calc U * (Uᴴ * Z.toMatrix * U) * Uᴴ = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Z.toMatrix := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      let M : Matrix d d ℂ := Matrix.of fun i j ↦
        ((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j
      set C : ℝ := ∑ i : d, ∑ j : d, |g (symAnticommEig hF φ i j)|
      have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hM_le : ‖(⟨M⟩ : HSMatrix d)‖ ≤ C * ‖(⟨Uᴴ * Z.toMatrix * U⟩ : HSMatrix d)‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp ?_
        rw [mul_pow, HSMatrix.norm_sq_eq_sum, HSMatrix.norm_sq_eq_sum]
        calc ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2
          _ = ∑ i : d, ∑ j : d,
                |g (symAnticommEig hF φ i j)| ^ 2 * ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [M]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          _ ≤ ∑ i : d, ∑ j : d, C ^ 2 * ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hle : |g (symAnticommEig hF φ i j)| ≤ C :=
                (Finset.single_le_sum (f := fun j' : d ↦ |g (symAnticommEig hF φ i j')|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
                  (Finset.single_le_sum
                    (f := fun i' : d ↦ ∑ j' : d, |g (symAnticommEig hF φ i' j')|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
              gcongr
          _ = C ^ 2 * ∑ i : d, ∑ j : d, ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 := by
              simp_rw [← Finset.mul_sum]
      change ‖(⟨U * M * Uᴴ⟩ : HSMatrix d)‖ ≤ C * ‖Z‖
      rw [hunit_norm M, ← hnorm_W]; exact hM_le

/-- Pointwise evaluation of `symAnticommFunc`. -/
@[simp]
theorem symAnticommFunc_apply {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) (Z : HSMatrix d) :
    let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
    symAnticommFunc hF φ g Z =
      ⟨U * (Matrix.of fun i j ↦
        ((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j) * Uᴴ⟩ :=
  (rfl)

/-- Congruence of `symAnticommFunc` when `g₁` and `g₂` agree on all eigenvalues
`symAnticommEig hF φ i j`. -/
theorem symAnticommFunc_congr {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg : ∀ i j, g₁ (symAnticommEig hF φ i j) = g₂ (symAnticommEig hF φ i j)) :
    symAnticommFunc hF φ g₁ = symAnticommFunc hF φ g₂ := by
  ext Z : 1; simp only [symAnticommFunc_apply, hg]

/-- `symAnticommFunc` of the constant function `1` is the identity operator `1`. -/
@[simp]
theorem symAnticommFunc_one {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) :
    symAnticommFunc hF φ (fun _ ↦ 1) = 1 := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  ext Z : 1; apply HSMatrix.ext; rw [symAnticommFunc_apply]
  have hmat : (Matrix.of fun i j ↦ ((1 : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j) =
      Uᴴ * Z.toMatrix * U := by ext i j; simp
  change U * (Matrix.of fun i j ↦ ((1 : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j) * Uᴴ = Z.toMatrix
  rw [hmat]
  calc U * (Uᴴ * Z.toMatrix * U) * Uᴴ = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = Z.toMatrix := by rw [hUU', Matrix.one_mul, Matrix.mul_one]

/-- `symAnticommFunc` of `id` equals `symAnticommOp F φ`. -/
@[simp]
theorem symAnticommFunc_id {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) :
    symAnticommFunc hF φ id = symAnticommOp F φ := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  have hspec : F = U * D * Uᴴ := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [U, D, Matrix.star_eq_conjTranspose]
  ext Z : 1; apply HSMatrix.ext
  rw [symAnticommFunc_apply, symAnticommOp_apply, HSMatrix.toMatrix_smul, HSMatrix.toMatrix_add,
    HSMatrix.toMatrix_mul, HSMatrix.toMatrix_mul]
  set W : Matrix d d ℂ := Uᴴ * Z.toMatrix * U
  have hZW : Z.toMatrix = U * W * Uᴴ := by
    calc Z.toMatrix = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * W * Uᴴ := by simp only [W, Matrix.mul_assoc]
  have hFZ : F * Z.toMatrix = U * (D * W) * Uᴴ := by
    rw [hspec, hZW]
    calc U * D * Uᴴ * (U * W * Uᴴ) = U * D * (Uᴴ * U) * W * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * W) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hZF : Z.toMatrix * F = U * (W * D) * Uᴴ := by
    rw [hspec, hZW]
    calc U * W * Uᴴ * (U * D * Uᴴ) = U * W * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (W * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hmat : (Matrix.of fun i j ↦ ((symAnticommEig hF φ i j : ℝ) : ℂ) * W i j) =
      ((Real.cos φ / 2 : ℝ) : ℂ) • (D * W + W * D) := by
    ext i j
    simp only [symAnticommEig_def, D, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
    push_cast; ring
  change U * (Matrix.of fun i j ↦ ((symAnticommEig hF φ i j : ℝ) : ℂ) * W i j) * Uᴴ =
    ((Real.cos φ / 2 : ℝ) : ℂ) • (F * Z.toMatrix + Z.toMatrix * F)
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← hFZ, ← hZF]

/-- Additivity of `symAnticommFunc` in the scalar symbol. -/
theorem symAnticommFunc_add {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    symAnticommFunc hF φ (fun s ↦ g₁ s + g₂ s) =
      symAnticommFunc hF φ g₁ + symAnticommFunc hF φ g₂ := by
  ext Z : 1; apply HSMatrix.ext
  rw [add_apply, HSMatrix.toMatrix_add, symAnticommFunc_apply, symAnticommFunc_apply,
    symAnticommFunc_apply]; dsimp only
  rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext i j; simp [add_mul]

/-- Subtraction of `symAnticommFunc` in the scalar symbol. -/
theorem symAnticommFunc_sub {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    symAnticommFunc hF φ (fun s ↦ g₁ s - g₂ s) =
      symAnticommFunc hF φ g₁ - symAnticommFunc hF φ g₂ := by
  ext Z : 1; apply HSMatrix.ext
  rw [sub_apply, HSMatrix.toMatrix_sub, symAnticommFunc_apply, symAnticommFunc_apply,
    symAnticommFunc_apply]; dsimp only
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j; simp [sub_mul]

/-- Real scalar multiplication of `symAnticommFunc`. -/
theorem symAnticommFunc_smul {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (c : ℝ) (g : ℝ → ℝ) :
    symAnticommFunc hF φ (fun s ↦ c * g s) = (c : ℂ) • symAnticommFunc hF φ g := by
  ext Z : 1; apply HSMatrix.ext
  rw [smul_apply, HSMatrix.toMatrix_smul, symAnticommFunc_apply, symAnticommFunc_apply]; dsimp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j; simp [smul_eq_mul, mul_assoc]

/-- Multiplicativity of `symAnticommFunc`:
`symAnticommFunc hF φ (g₁ * g₂) = symAnticommFunc hF φ g₁ * symAnticommFunc hF φ g₂`. -/
theorem symAnticommFunc_mul {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    symAnticommFunc hF φ (fun s ↦ g₁ s * g₂ s) =
      symAnticommFunc hF φ g₁ * symAnticommFunc hF φ g₂ := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  ext Z : 1; apply HSMatrix.ext
  change (symAnticommFunc hF φ (fun s ↦ g₁ s * g₂ s) Z).toMatrix =
    (symAnticommFunc hF φ g₁ (symAnticommFunc hF φ g₂ Z)).toMatrix
  rw [symAnticommFunc_apply, symAnticommFunc_apply, symAnticommFunc_apply]
  set M₂ : Matrix d d ℂ := Matrix.of fun i j ↦
    ((g₂ (symAnticommEig hF φ i j) : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j
  have hconj : Uᴴ * (U * M₂ * Uᴴ) * U = M₂ := by
    calc Uᴴ * (U * M₂ * Uᴴ) * U = (Uᴴ * U) * M₂ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M₂ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  change U * (Matrix.of fun i j ↦
      ((g₁ (symAnticommEig hF φ i j) * g₂ (symAnticommEig hF φ i j) : ℝ) : ℂ) *
        (Uᴴ * Z.toMatrix * U) i j) * Uᴴ =
    U * (Matrix.of fun i j ↦
      ((g₁ (symAnticommEig hF φ i j) : ℝ) : ℂ) * (Uᴴ * (U * M₂ * Uᴴ) * U) i j) * Uᴴ
  rw [hconj]; congr 2; ext i j
  simp only [M₂, Matrix.of_apply, Complex.ofReal_mul, mul_assoc]

/-- Natural-number powers of `symAnticommFunc`. -/
theorem symAnticommFunc_pow {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    symAnticommFunc hF φ (fun s ↦ g s ^ n) = (symAnticommFunc hF φ g) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact symAnticommFunc_one hF φ
  | succ n ih => simp only [pow_succ, ← ih]; exact symAnticommFunc_mul hF φ (fun s ↦ g s ^ n) g

private lemma clm_exp_of_pow {E₁ E₂ : Type*} [NormedRing E₁] [NormedAlgebra ℂ E₁] [CompleteSpace E₁]
    [NormedRing E₂] [NormedAlgebra ℂ E₂]
    (φ : E₁ →L[ℂ] E₂) (A : E₁) (hpow : ∀ k : ℕ, φ (A ^ k) = (φ A) ^ k) :
    NormedSpace.exp (φ A) = φ (NormedSpace.exp A) := by
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ,
    ContinuousLinearMap.map_tsum φ (NormedSpace.expSeries_summable' (𝕂 := ℂ) A)]
  exact tsum_congr fun k ↦ by rw [map_smul, hpow]

/-- Exponential bridge: `symAnticommFunc hF φ (fun s ↦ Real.exp (θ * s))` equals
`NormedSpace.exp ((θ : ℂ) • symAnticommOp F φ)`. -/
theorem symAnticommFunc_exp {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ θ : ℝ) :
    symAnticommFunc hF φ (fun s ↦ Real.exp (θ * s)) =
      NormedSpace.exp ((θ : ℂ) • symAnticommOp F φ) := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  have hspec : F = U * D * Uᴴ := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [U, D, Matrix.star_eq_conjTranspose]
  set α : ℂ := ((θ * Real.cos φ / 2 : ℝ) : ℂ)
  have hconj_exp :
      (NormedSpace.exp (α • (⟨F⟩ : HSMatrix d))).toMatrix =
        U * (NormedSpace.exp (α • (⟨D⟩ : HSMatrix d))).toMatrix * Uᴴ := by
    have hαF : α • (⟨F⟩ : HSMatrix d) = (⟨U⟩ : HSMatrix d) * (α • (⟨D⟩ : HSMatrix d)) * ⟨Uᴴ⟩ := by
      apply HSMatrix.ext
      simp only [HSMatrix.toMatrix_smul, HSMatrix.toMatrix_mul, hspec, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hαF]
    let conjCLM : HSMatrix d →L[ℂ] HSMatrix d :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ (⟨U⟩ : HSMatrix d) * A * ⟨Uᴴ⟩
          map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
          map_smul' := fun _ _ ↦ by simp }
        (‖(⟨U⟩ : HSMatrix d)‖ * ‖(⟨Uᴴ⟩ : HSMatrix d)‖) fun A ↦
          (norm_mul_le ((⟨U⟩ : HSMatrix d) * A) ⟨Uᴴ⟩).trans
            ((mul_le_mul_of_nonneg_right (norm_mul_le (⟨U⟩ : HSMatrix d) A)
              (norm_nonneg (⟨Uᴴ⟩ : HSMatrix d))).trans_eq (by ring))
    have hpow : ∀ n : ℕ, conjCLM ((α • (⟨D⟩ : HSMatrix d)) ^ n) =
        (conjCLM (α • (⟨D⟩ : HSMatrix d))) ^ n := by
      intro n
      have hUU_hs : (⟨Uᴴ⟩ : HSMatrix d) * ⟨U⟩ = 1 := by
        apply HSMatrix.ext; rw [HSMatrix.toMatrix_mul, hUU]; rfl
      induction n with
      | zero =>
        apply HSMatrix.ext; rw [pow_zero, pow_zero]
        change U * (1 : HSMatrix d).toMatrix * Uᴴ = (1 : HSMatrix d).toMatrix
        rw [HSMatrix.toMatrix_one, Matrix.mul_one, hUU']
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        change (⟨U⟩ : HSMatrix d) * ((α • (⟨D⟩ : HSMatrix d)) ^ n * (α • (⟨D⟩ : HSMatrix d))) *
            ⟨Uᴴ⟩ =
          (⟨U⟩ : HSMatrix d) * ((α • (⟨D⟩ : HSMatrix d)) ^ n) * ⟨Uᴴ⟩ *
            ((⟨U⟩ : HSMatrix d) * (α • (⟨D⟩ : HSMatrix d)) * ⟨Uᴴ⟩)
        calc (⟨U⟩ : HSMatrix d) * ((α • (⟨D⟩ : HSMatrix d)) ^ n * (α • (⟨D⟩ : HSMatrix d))) *
              ⟨Uᴴ⟩ =
            (⟨U⟩ : HSMatrix d) * ((α • (⟨D⟩ : HSMatrix d)) ^ n) *
              ((⟨Uᴴ⟩ : HSMatrix d) * ⟨U⟩) * (α • (⟨D⟩ : HSMatrix d)) * ⟨Uᴴ⟩ := by
              rw [hUU_hs, mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
    change (NormedSpace.exp (conjCLM (α • (⟨D⟩ : HSMatrix d)))).toMatrix = _
    rw [clm_exp_of_pow conjCLM _ hpow]; rfl
  have hdiag_exp : (NormedSpace.exp (α • (⟨D⟩ : HSMatrix d))).toMatrix =
      Matrix.diagonal (fun i ↦ Complex.exp (α * (hF.eigenvalues i : ℂ))) := by
    have hαD : α • (⟨D⟩ : HSMatrix d) = ⟨Matrix.diagonal (fun i ↦ α * (hF.eigenvalues i : ℂ))⟩ := by
      apply HSMatrix.ext; ext i j; by_cases hij : i = j <;> simp [D, hij]
    have hdiag_pow : ∀ n : ℕ,
        ((⟨Matrix.diagonal (fun k ↦ α * (hF.eigenvalues k : ℂ))⟩ : HSMatrix d) ^ n).toMatrix =
          Matrix.diagonal (fun k ↦ α * (hF.eigenvalues k : ℂ)) ^ n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, HSMatrix.toMatrix_mul, ih]
    rw [hαD, NormedSpace.exp_eq_tsum ℂ]; ext i j
    rw [← entryCLM_apply,
      ContinuousLinearMap.map_tsum (entryCLM d i j) (NormedSpace.expSeries_summable' (𝕂 := ℂ) _)]
    simp_rw [entryCLM_apply, HSMatrix.toMatrix_smul, hdiag_pow]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_pow, Pi.pow_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    · simp only [Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij, smul_zero,
        tsum_zero]
  have hexp_op (Z : HSMatrix d) :
      (NormedSpace.exp ((θ : ℂ) • symAnticommOp F φ) Z).toMatrix =
        (NormedSpace.exp (α • (⟨F⟩ : HSMatrix d))).toMatrix * Z.toMatrix *
          (NormedSpace.exp (α • (⟨F⟩ : HSMatrix d))).toMatrix := by
    have hsplit : (θ : ℂ) • symAnticommOp F φ =
        twoSidedMulCLM (α • (⟨F⟩ : HSMatrix d)) 1 + twoSidedMulCLM 1 (α • (⟨F⟩ : HSMatrix d)) := by
      ext Y : 1
      simp only [smul_apply, symAnticommOp_apply, add_apply, twoSidedMulCLM_apply,
        one_mul, mul_one, α, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      push_cast; ring_nf
    have hcomm : Commute (twoSidedMulCLM (α • (⟨F⟩ : HSMatrix d)) 1)
        (twoSidedMulCLM 1 (α • (⟨F⟩ : HSMatrix d))) := by
      ext Y : 1
      change twoSidedMulCLM (α • (⟨F⟩ : HSMatrix d)) 1
          (twoSidedMulCLM 1 (α • (⟨F⟩ : HSMatrix d)) Y) =
        twoSidedMulCLM 1 (α • (⟨F⟩ : HSMatrix d))
          (twoSidedMulCLM (α • (⟨F⟩ : HSMatrix d)) 1 Y)
      simp only [twoSidedMulCLM_apply, one_mul, mul_one, mul_assoc]
    have hexpL (A : HSMatrix d) :
        NormedSpace.exp (twoSidedMulCLM A 1) = twoSidedMulCLM (NormedSpace.exp A) 1 := by
      let L : HSMatrix d →L[ℂ] (HSMatrix d →L[ℂ] HSMatrix d) := (twoSidedMulBilin d).flip 1
      have hL_eq (X : HSMatrix d) : L X = twoSidedMulCLM X 1 := by
        ext Y : 1; simp [L, twoSidedMulBilin_apply]
      have hp : ∀ k : ℕ, L (A ^ k) = (L A) ^ k := fun k ↦ by
        induction k with
        | zero => ext Y : 1; simp [hL_eq, twoSidedMulCLM_apply]
        | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext Y : 1; simp [hL_eq, mul_assoc]
      rw [← hL_eq, ← hL_eq]; exact clm_exp_of_pow L A hp
    have hexpR (B : HSMatrix d) :
        NormedSpace.exp (twoSidedMulCLM 1 B) = twoSidedMulCLM 1 (NormedSpace.exp B) := by
      let R : HSMatrix d →L[ℂ] (HSMatrix d →L[ℂ] HSMatrix d) := twoSidedMulBilin d 1
      have hR_eq (X : HSMatrix d) : R X = twoSidedMulCLM 1 X := by
        ext Y : 1; simp [R, twoSidedMulBilin_apply]
      have hp : ∀ k : ℕ, R (B ^ k) = (R B) ^ k := fun k ↦ by
        induction k with
        | zero => ext Y : 1; simp [hR_eq, twoSidedMulCLM_apply]
        | succ k ih => rw [pow_succ', pow_succ, ← ih]; ext Y : 1; simp [hR_eq, mul_assoc]
      rw [← hR_eq, ← hR_eq]; exact clm_exp_of_pow R B hp
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm, hexpL, hexpR]
    change (twoSidedMulCLM (NormedSpace.exp (α • (⟨F⟩ : HSMatrix d))) 1
      (twoSidedMulCLM 1 (NormedSpace.exp (α • (⟨F⟩ : HSMatrix d))) Z)).toMatrix = _
    simp only [twoSidedMulCLM_apply, one_mul, mul_one, mul_assoc, HSMatrix.toMatrix_mul]
  ext Z : 1; apply HSMatrix.ext
  rw [symAnticommFunc_apply, hexp_op, hconj_exp, hdiag_exp]
  set E : Matrix d d ℂ := Matrix.diagonal (fun i ↦ Complex.exp (α * (hF.eigenvalues i : ℂ)))
  have hprod : (U * E * Uᴴ) * Z.toMatrix * (U * E * Uᴴ) =
      U * (E * (Uᴴ * Z.toMatrix * U) * E) * Uᴴ := by simp only [Matrix.mul_assoc]
  change U * (Matrix.of fun i j ↦
      ((Real.exp (θ * symAnticommEig hF φ i j) : ℝ) : ℂ) * (Uᴴ * Z.toMatrix * U) i j) * Uᴴ =
    (U * E * Uᴴ) * Z.toMatrix * (U * E * Uᴴ)
  rw [hprod]; congr 2; ext i j
  simp only [E, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, symAnticommEig_def, α]
  have hexp_eq : ((Real.exp (θ * (Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2))) : ℝ) :
      ℂ) = Complex.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) * (hF.eigenvalues i : ℂ)) *
        Complex.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) * (hF.eigenvalues j : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp_eq]; ring

/-- `symAnticommFunc hF φ g` is self-adjoint on `HSMatrix d` for every `g : ℝ → ℝ`. -/
theorem isSelfAdjoint_symAnticommFunc {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) :
    IsSelfAdjoint (symAnticommFunc hF φ g) := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro Y Z
  simp only [ContinuousLinearMap.coe_coe, symAnticommFunc_apply, HSMatrix.inner_eq_trace]
  set WY : Matrix d d ℂ := Uᴴ * Y.toMatrix * U; set WZ : Matrix d d ℂ := Uᴴ * Z.toMatrix * U
  have hYW : Y.toMatrix = U * WY * Uᴴ := by
    calc Y.toMatrix = (U * Uᴴ) * Y.toMatrix * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * WY * Uᴴ := by simp only [WY, Matrix.mul_assoc]
  have hZW : Z.toMatrix = U * WZ * Uᴴ := by
    calc Z.toMatrix = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * WZ * Uᴴ := by simp only [WZ, Matrix.mul_assoc]
  set MY : Matrix d d ℂ := Matrix.of fun i j ↦ ((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * WY i j
  set MZ : Matrix d d ℂ := Matrix.of fun i j ↦ ((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * WZ i j
  have h1 : Matrix.trace ((U * MY * Uᴴ)ᴴ * Z.toMatrix) = Matrix.trace (MYᴴ * WZ) := by
    rw [hZW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    exact trace_conj_unitary (Unitary.coe_star_mul_self hF.eigenvectorUnitary) MYᴴ WZ
  have h2 : Matrix.trace (Y.toMatrixᴴ * (U * MZ * Uᴴ)) = Matrix.trace (WYᴴ * MZ) := by
    rw [hYW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    exact trace_conj_unitary (Unitary.coe_star_mul_self hF.eigenvectorUnitary) WYᴴ MZ
  change Matrix.trace ((U * MY * Uᴴ)ᴴ * Z.toMatrix) = Matrix.trace (Y.toMatrixᴴ * (U * MZ * Uᴴ))
  rw [h1, h2, HSMatrix.trace_conjTranspose_mul_eq_sum ⟨MY⟩ ⟨WZ⟩,
    HSMatrix.trace_conjTranspose_mul_eq_sum ⟨WY⟩ ⟨MZ⟩]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [MY, MZ]; rw [map_mul, Complex.conj_ofReal]; ring

/-- Quadratic form of `symAnticommFunc hF φ g` in the `hF.eigenvectorUnitary` basis. -/
theorem re_inner_symAnticommFunc {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) (Z : HSMatrix d) :
    let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
    (inner ℂ Z (symAnticommFunc hF φ g Z)).re =
      ∑ i : d, ∑ j : d, g (symAnticommEig hF φ i j) * ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 := by
  intro U
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  set W : Matrix d d ℂ := Uᴴ * Z.toMatrix * U
  have hZW : Z.toMatrix = U * W * Uᴴ := by
    calc Z.toMatrix = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * W * Uᴴ := by simp only [W, Matrix.mul_assoc]
  set M : Matrix d d ℂ := Matrix.of fun i j ↦ ((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * W i j
  rw [symAnticommFunc_apply, HSMatrix.inner_eq_trace]
  change (Matrix.trace (Z.toMatrixᴴ * (U * M * Uᴴ))).re = _
  rw [hZW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_conj_unitary (Unitary.coe_star_mul_self hF.eigenvectorUnitary) Wᴴ M,
    HSMatrix.trace_conjTranspose_mul_eq_sum ⟨W⟩ ⟨M⟩, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [M]
  have hconj : star (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    change starRingEnd ℂ (W i j) * W i j = _; rw [RCLike.conj_mul]; norm_cast
  calc (star (W i j) * (((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * W i j)).re
    _ = (((g (symAnticommEig hF φ i j) : ℝ) : ℂ) * (star (W i j) * W i j)).re := by congr 1; ring
    _ = (((g (symAnticommEig hF φ i j) * ‖W i j‖ ^ 2 : ℝ) : ℂ)).re := by
        rw [hconj]; push_cast; rfl
    _ = g (symAnticommEig hF φ i j) * ‖W i j‖ ^ 2 := Complex.ofReal_re _

/-- Squared Hilbert–Schmidt norm of `symAnticommFunc hF φ g Z`:
`‖g(T_{F,φ}) Z‖^2 = Re ⟪Z, g^2(T_{F,φ}) Z⟫`. -/
theorem norm_symAnticommFunc_sq {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) (Z : HSMatrix d) :
    ‖symAnticommFunc hF φ g Z‖ ^ 2 =
      (inner ℂ Z (symAnticommFunc hF φ (fun s ↦ g s ^ 2) Z)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, ← ContinuousLinearMap.adjoint_inner_right,
    (isSelfAdjoint_symAnticommFunc hF φ g).adjoint_eq, ← mul_apply_eq_comp,
    ← symAnticommFunc_mul]
  simp only [sq]

/-- Operator norm bound `‖symAnticommFunc hF φ g‖ ≤ C` when `0 ≤ C` and `|g(λ_{ij})| ≤ C` on
all eigenvalues `λ_{ij} = symAnticommEig hF φ i j`. -/
theorem norm_symAnticommFunc_le {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (g : ℝ → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hg : ∀ i j, |g (symAnticommEig hF φ i j)| ≤ C) :
    ‖symAnticommFunc hF φ g‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun Z ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp ?_
  rw [norm_symAnticommFunc_sq, re_inner_symAnticommFunc, mul_pow,
    show ‖Z‖ ^ 2 = (inner ℂ Z (symAnticommFunc hF φ (fun _ ↦ 1) Z)).re by
      rw [symAnticommFunc_one, one_apply_eq_self, norm_sq_eq_re_inner (𝕜 := ℂ),
        RCLike.re_to_complex],
    re_inner_symAnticommFunc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [one_mul]
  have hsq : g (symAnticommEig hF φ i j) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) hC0 |>.mpr (hg i j)
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Quadratic-form monotonicity of `symAnticommFunc` when `g₁ ≤ g₂` on all eigenvalues
`symAnticommEig hF φ i j`. -/
theorem re_inner_symAnticommFunc_mono {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg : ∀ i j, g₁ (symAnticommEig hF φ i j) ≤ g₂ (symAnticommEig hF φ i j)) (Z : HSMatrix d) :
    (inner ℂ Z (symAnticommFunc hF φ g₁ Z)).re ≤
      (inner ℂ Z (symAnticommFunc hF φ g₂ Z)).re := by
  rw [re_inner_symAnticommFunc, re_inner_symAnticommFunc]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hg i j) (sq_nonneg _)

private lemma symAnticommEig_mem_Icc_of_loewner {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {φ a' b' : ℝ}
    (ha' : ((a' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) ≤ symAnticommOp F φ)
    (hb' : symAnticommOp F φ ≤ ((b' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d)) (i j : d) :
    symAnticommEig hF φ i j ∈ Set.Icc a' b' := by
  obtain ⟨hnorm, _, heig⟩ := symAnticommOp_eigenvector_unitary hF φ i j
  set Eij : HSMatrix d :=
    ⟨Matrix.vecMulVec (fun a ↦ (hF.eigenvectorUnitary : Matrix d d ℂ) a i)
      (star fun b ↦ (hF.eigenvectorUnitary : Matrix d d ℂ) b j)⟩
  have h1 := ((ContinuousLinearMap.le_def.mp ha').re_inner_nonneg_left Eij)
  have h2 := ((ContinuousLinearMap.le_def.mp hb').re_inner_nonneg_left Eij)
  have heig' : symAnticommOp F φ Eij = ((symAnticommEig hF φ i j : ℝ) : ℂ) • Eij := by
    rw [symAnticommEig_def]; convert heig using 3; ring
  have hinner_Eij : inner ℂ Eij Eij = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm]; norm_num
  rw [sub_apply, smul_apply, one_apply_eq_self, heig', inner_sub_left, inner_smul_left,
    inner_smul_left, hinner_Eij, Complex.conj_ofReal, Complex.conj_ofReal, mul_one, mul_one,
    RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h1 h2
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

private lemma aestronglyMeasurable_symAnticommOp {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) {F : 𝒳 → Matrix d d ℂ} (hF : ∀ i j, Measurable (fun x ↦ F x i j)) (φ : ℝ) :
    AEStronglyMeasurable (fun x ↦ symAnticommOp (F x) φ) π := by
  let L : HSMatrix d →L[ℂ] (HSMatrix d →L[ℂ] HSMatrix d) :=
    ((Real.cos φ / 2 : ℝ) : ℂ) • (twoSidedMulBilin d).flip 1 +
      ((Real.cos φ / 2 : ℝ) : ℂ) • twoSidedMulBilin d 1
  have heq : (fun x ↦ symAnticommOp (F x) φ) = fun x ↦ L (⟨F x⟩ : HSMatrix d) := by
    ext x Z : 2; simp [L, symAnticommOp_apply, twoSidedMulBilin_apply, twoSidedMulCLM_apply]
  rw [heq]
  exact L.continuous.comp_aestronglyMeasurable (HSMatrix.measurable_mk hF).aestronglyMeasurable

private lemma symAnticommFunc_polynomial {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (p : Polynomial ℝ) :
    symAnticommFunc hF φ (fun s ↦ p.eval s) =
      Polynomial.aeval (symAnticommOp F φ) (Polynomial.map (algebraMap ℝ ℂ) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, Polynomial.map_add, map_add, ← ihp, ← ihq]
    exact symAnticommFunc_add hF φ _ _
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, symAnticommFunc_smul,
      symAnticommFunc_pow]
    rw [show (fun s : ℝ ↦ s) = id from rfl, symAnticommFunc_id, smul_assoc, one_smul]; rfl

private lemma continuous_aeval_clm {d : Type*} [Fintype d] [DecidableEq d] (q : Polynomial ℂ) :
    Continuous (fun T : HSMatrix d →L[ℂ] HSMatrix d ↦ Polynomial.aeval T q) := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    have heq : (fun T : HSMatrix d →L[ℂ] HSMatrix d ↦ Polynomial.aeval T (p + r)) =
        fun T ↦ Polynomial.aeval T p + Polynomial.aeval T r := funext fun T ↦ map_add _ _ _
    rw [heq]; exact ihp.add ihr
  | monomial n c =>
    have heq : (fun T : HSMatrix d →L[ℂ] HSMatrix d ↦
        Polynomial.aeval T (Polynomial.monomial n c)) = fun T ↦ c • T ^ n :=
      funext fun T ↦ by
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul]
    rw [heq]; exact (continuous_pow n).const_smul c

private lemma aestronglyMeasurable_exp_smul_symAnticommOp {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) {F : 𝒳 → Matrix d d ℂ} (hF : ∀ i j, Measurable (fun x ↦ F x i j))
    (φ θ : ℝ) :
    AEStronglyMeasurable (fun x ↦ NormedSpace.exp ((θ : ℂ) • symAnticommOp (F x) φ)) π :=
  (NormedSpace.exp_continuous.comp (continuous_id.const_smul (θ : ℂ))).comp_aestronglyMeasurable
    (aestronglyMeasurable_symAnticommOp π hF φ)

/-- Strong measurability of `x ↦ symAnticommFunc (hF_herm x) φ g` for any continuous `g` on
`[a', b']` via Weierstrass polynomial approximation. -/
theorem aestronglyMeasurable_symAnticommFunc_of_continuousOn
    {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) {F : 𝒳 → Matrix d d ℂ} (hF_meas : ∀ i j, Measurable (fun x ↦ F x i j))
    (hF_herm : ∀ x, (F x).IsHermitian) {φ a' b' : ℝ}
    (ha' : ∀ x, ((a' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) ≤ symAnticommOp (F x) φ)
    (hb' : ∀ x, symAnticommOp (F x) φ ≤ ((b' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a' b')) :
    AEStronglyMeasurable (fun x ↦ symAnticommFunc (hF_herm x) φ g) π := by
  choose p hp using fun n : ℕ ↦
    exists_polynomial_near_of_continuousOn a' b' g hg ((n + 1 : ℝ))⁻¹ (by positivity)
  have haes_poly : ∀ n : ℕ,
      AEStronglyMeasurable (fun x ↦ symAnticommFunc (hF_herm x) φ (p n).eval) π := fun n ↦ by
    rw [show (fun x ↦ symAnticommFunc (hF_herm x) φ (p n).eval) =
        fun x ↦ Polynomial.aeval (symAnticommOp (F x) φ)
          (Polynomial.map (algebraMap ℝ ℂ) (p n)) from
      funext fun x ↦ symAnticommFunc_polynomial (hF_herm x) φ (p n)]
    exact (continuous_aeval_clm (d := d)
        (Polynomial.map (algebraMap ℝ ℂ) (p n))).comp_aestronglyMeasurable
      (aestronglyMeasurable_symAnticommOp π hF_meas φ)
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop haes_poly (Eventually.of_forall fun x ↦ ?_)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_eq_norm, ← symAnticommFunc_sub]
  have hle : ‖symAnticommFunc (hF_herm x) φ (fun s ↦ (p n).eval s - g s)‖ ≤ ((n + 1 : ℝ))⁻¹ :=
    norm_symAnticommFunc_le (hF_herm x) φ _ (by positivity) fun i j ↦
      (hp n _ (symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j)).le
  have hlt : ((n + 1 : ℝ))⁻¹ < ε := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [inv_lt_comm₀ (by positivity) hε]; linarith
  exact hle.trans_lt hlt

/-! ### Lifted Schur-complement resolvent criterion (`eq:op-iff`) -/

private lemma opNorm_le_of_isSelfAdjoint_re_inner_le_lifted
    {d : Type*} [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    {B : LiftedL2 d π →L[ℂ] LiftedL2 d π} (hsa : IsSelfAdjoint B)
    {r : ℝ} (hr0 : 0 ≤ r) (hpos : ∀ G : LiftedL2 d π, 0 ≤ (inner ℂ G (B G)).re)
    (hle : ∀ G : LiftedL2 d π, (inner ℂ G (B G)).re ≤ r * ‖G‖ ^ 2) : ‖B‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun y ↦ ?_
  by_cases hy : y = 0; · simp [hy]
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hBy : B y = 0; · simp [hBy, mul_nonneg hr0 hy_norm.le]
  have hBy_norm : 0 < ‖B y‖ := norm_pos_iff.mpr hBy
  set u : LiftedL2 d π := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  set v : LiftedL2 d π := ((‖B y‖⁻¹ : ℝ) : ℂ) • B y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm.le),
      inv_mul_cancel₀ (ne_of_gt hy_norm)]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hBy_norm.le),
      inv_mul_cancel₀ (ne_of_gt hBy_norm)]
  have hpol : 4 * (inner ℂ v (B u)).re ≤ 4 * r := by
    have hadj : inner ℂ u (B v) = starRingEnd ℂ (inner ℂ v (B u)) := by
      conv_lhs => rw [← hsa.adjoint_eq]
      rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    have hsum_id : inner ℂ (v + u) (B (v + u)) - inner ℂ (v - u) (B (v - u)) =
        2 * (inner ℂ v (B u) + inner ℂ u (B v)) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    have hre_id : (inner ℂ (v + u) (B (v + u))).re - (inner ℂ (v - u) (B (v - u))).re =
        4 * (inner ℂ v (B u)).re := by
      have h := congrArg Complex.re hsum_id
      rw [Complex.sub_re, Complex.mul_re, Complex.add_re, hadj, Complex.conj_re,
        Complex.re_ofNat, Complex.im_ofNat] at h
      simp only [map_add, map_sub] at h ⊢; linarith
    have hnorm_sum : ‖v + u‖ ^ 2 ≤ 4 :=
      ((sq_le_sq' (by linarith [norm_nonneg (v + u)]) (norm_add_le v u)).trans_eq
        (by rw [hv_norm, hu_norm]; norm_num))
    calc 4 * (inner ℂ v (B u)).re
      _ = (inner ℂ (v + u) (B (v + u))).re - (inner ℂ (v - u) (B (v - u))).re := hre_id.symm
      _ ≤ (inner ℂ (v + u) (B (v + u))).re - 0 := sub_le_sub_left (hpos (v - u)) _
      _ ≤ r * ‖v + u‖ ^ 2 := (sub_zero _).trans_le (hle (v + u))
      _ ≤ 4 * r := (mul_le_mul_of_nonneg_left hnorm_sum hr0).trans_eq (by ring)
  have hvu : (inner ℂ v (B u)).re = ‖B y‖ * ‖y‖⁻¹ := by
    change (inner ℂ (((‖B y‖⁻¹ : ℝ) : ℂ) • B y) (B (((‖y‖⁻¹ : ℝ) : ℂ) • y))).re = _
    rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.conj_ofReal]
    have hcast : ((‖B y‖⁻¹ : ℝ) : ℂ) * (((‖y‖⁻¹ : ℝ) : ℂ) * (RCLike.ofReal ‖B y‖) ^ 2) =
        ((‖B y‖⁻¹ * (‖y‖⁻¹ * ‖B y‖ ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]; have hBy0 : ‖B y‖ ≠ 0 := ne_of_gt hBy_norm; field_simp
  rw [hvu] at hpol; exact (mul_inv_le_iff₀ hy_norm).mp (by linarith)

private lemma l2_norm_sq_eq_integral_norm_sq {d : Type*} [Fintype d] (π : Measure 𝒳)
    (G : LiftedL2 d π) : ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂π := by
  have hae : (fun x ↦ inner ℂ (G x) (G x)) =ᵐ[π] fun x ↦ ((‖G x‖ ^ 2 : ℝ) : ℂ) :=
    Eventually.of_forall fun x ↦ by
      dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  exact Complex.ofReal_injective (by
    rw [integral_complex_ofReal.symm, ← integral_congr_ae hae, ← L2.inner_def,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl)

/-- Lifted Schur-complement resolvent criterion (`\label{eq:op-iff}`): if
`r - λ e^{θ s} > 0` on `[a', b']` and
`(1 - λ) ∫ x, Re ⟪Z, ψ_r(T_{F(x),φ}) Z⟫_{HS} ∂π ≤ ‖Z‖_{HS}^2` for every `Z : HSMatrix d`, then
`‖M_{t,φ}(θ)^{1/2} Q_λ M_{t,φ}(θ)^{1/2}‖ ≤ r`. -/
theorem matrix_resolvent_criterion {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a' b' : ℝ} (hab' : a' ≤ b') {F : 𝒳 → Matrix d d ℂ}
    (hF_meas : ∀ i j, Measurable (fun x ↦ F x i j))
    (hF_herm : ∀ x, (F x).IsHermitian)
    (hF_bound : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C)
    {φ : ℝ}
    (ha' : ∀ x, ((a' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) ≤ symAnticommOp (F x) φ)
    (hb' : ∀ x, symAnticommOp (F x) φ ≤ ((b' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d))
    {lam r : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hr : 0 < r) (θ : ℝ)
    (hadm : ∀ s ∈ Set.Icc a' b', 0 < r - lam * Real.exp (θ * s))
    (hsec : ∀ Z : HSMatrix d,
      (1 - lam) *
        ∫ x, (inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re ∂π ≤
        ‖Z‖ ^ 2) :
    let F_seq : ℕ → 𝒳 → Matrix d d ℂ := fun _ ↦ F
    have hF_seq_meas : ∀ s i j, Measurable (fun x ↦ F_seq s x i j) := fun _ ↦ hF_meas
    have hF_seq_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F_seq s x‖ ≤ C := fun _ ↦ hF_bound
    ‖stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound) *
        liftedLeonPerronOp d π lam *
        stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound)‖ ≤
      r := by
  intro F_seq hF_seq_meas hF_seq_bound
  set M_half :=
    stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound)
  set M_full :=
    stepExpMulOp d π F_seq 0 φ θ (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound)
  have hM_sq : M_half * M_half = M_full := stepExpMulOp_half_mul_self d π F_seq 0 φ θ
  have hM_half_sa : IsSelfAdjoint M_half :=
    isSelfAdjoint_stepExpMulOp d π F_seq 0 φ (θ / 2) hF_herm
  have hB_sa : IsSelfAdjoint (M_half * liftedLeonPerronOp d π lam * M_half) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      hM_half_sa.adjoint_eq, (isSelfAdjoint_liftedLeonPerronOp d π lam).adjoint_eq, mul_assoc]
  have hquad_eq (G : LiftedL2 d π) :
      (inner ℂ G ((M_half * liftedLeonPerronOp d π lam * M_half) G)).re =
        lam * (inner ℂ G (M_full G)).re +
          (1 - lam) * ‖ContinuousLinearMap.adjoint (liftedEmbed d π) (M_half G)‖ ^ 2 := by
    have hadj : inner ℂ G ((M_half * liftedLeonPerronOp d π lam * M_half) G) =
        inner ℂ (M_half G) (liftedLeonPerronOp d π lam (M_half G)) := by
      change inner ℂ G (M_half (liftedLeonPerronOp d π lam (M_half G))) = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hM_half_sa.adjoint_eq]
    have hM_inner : inner ℂ (M_half G) (M_half G) = inner ℂ G (M_full G) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hM_half_sa.adjoint_eq, ← hM_sq]; rfl
    have hPi_inner :
        inner ℂ (M_half G) (liftedConstProj d π (M_half G)) =
          ((‖ContinuousLinearMap.adjoint (liftedEmbed d π) (M_half G)‖ ^ 2 : ℝ) : ℂ) := by
      rw [liftedConstProj_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hadj, liftedLeonPerronOp_def, add_apply, smul_apply, sub_apply, one_apply_eq_self,
      inner_add_right, inner_smul_right, inner_sub_right, hM_inner, hPi_inner]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    ring
  have habs_s_le (x : 𝒳) (i j : d) : |symAnticommEig (hF_herm x) φ i j| ≤ max |a'| |b'| := by
    have hs := symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j
    rw [abs_le]
    exact ⟨by linarith [hs.1, neg_abs_le a', le_max_left |a'| |b'|],
      by linarith [hs.2, le_abs_self b', le_max_right |a'| |b'|]⟩
  have hθs_le (x : 𝒳) (i j : d) :
      θ * symAnticommEig (hF_herm x) φ i j ≤ |θ| * max |a'| |b'| :=
    (le_abs_self (θ * symAnticommEig (hF_herm x) φ i j)).trans
      ((abs_mul θ (symAnticommEig (hF_herm x) φ i j)).symm ▸
        mul_le_mul_of_nonneg_left (habs_s_le x i j) (abs_nonneg θ))
  have hint_exp_inner (G : LiftedL2 d π) :
      Integrable (fun x ↦ inner ℂ (G x)
        (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x))) π := by
    set B_exp : ℝ := Real.exp (|θ| * max |a'| |b'|)
    have hB (x : 𝒳) : ‖NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ)‖ ≤ B_exp := by
      change ‖NormedSpace.exp ((θ : ℂ) • symAnticommOp (F x) φ)‖ ≤ B_exp
      rw [← symAnticommFunc_exp (hF_herm x) φ θ]
      refine norm_symAnticommFunc_le (hF_herm x) φ _ (Real.exp_nonneg _) fun i j ↦ ?_
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hθs_le x i j)
    refine ((Lp.memLp G).norm.integrable_sq.const_mul B_exp).mono' ?_
      (Eventually.of_forall fun x ↦ ?_)
    · exact (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable G).prodMk
          ((ContinuousLinearMap.id ℂ (HSMatrix d →L[ℂ] HSMatrix d)).aestronglyMeasurable_comp₂
            (aestronglyMeasurable_exp_smul_symAnticommOp π (hF_seq_meas 0) φ θ)
            (Lp.aestronglyMeasurable G)))
    · calc ‖inner ℂ (G x) (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x))‖
        _ ≤ ‖G x‖ * ‖NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖G x‖ * (B_exp * ‖G x‖) := mul_le_mul_of_nonneg_left
            ((NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ)).le_opNorm (G x) |>.trans
              (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))) (norm_nonneg _)
        _ = B_exp * ‖G x‖ ^ 2 := by ring
  have hM_full_inner (G : LiftedL2 d π) :
      (inner ℂ G (M_full G)).re =
        ∫ x, (inner ℂ (G x)
          (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x))).re ∂π := by
    rw [L2.inner_def]
    have hcongr : ∫ x, inner ℂ (G x) ((M_full G) x) ∂π =
        ∫ x, inner ℂ (G x) (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x)) ∂π :=
      integral_congr_ae (by
        filter_upwards [stepExpMulOp_ae_eq d π F_seq 0 φ θ G] with x hx; rw [hx])
    rw [hcongr, ← Complex.reCLM_apply]
    exact (Complex.reCLM.integral_comp_comm (hint_exp_inner G)).symm
  have hM_full_nonneg (G : LiftedL2 d π) : 0 ≤ (inner ℂ G (M_full G)).re := by
    rw [hM_full_inner]; refine integral_nonneg fun x ↦ ?_
    change 0 ≤ (inner ℂ (G x) (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F x) φ) (G x))).re
    rw [← symAnticommFunc_exp (hF_herm x) φ θ, re_inner_symAnticommFunc]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hpos (G : LiftedL2 d π) :
      0 ≤ (inner ℂ G ((M_half * liftedLeonPerronOp d π lam * M_half) G)).re := by
    rw [hquad_eq]; exact add_nonneg (mul_nonneg hlam0 (hM_full_nonneg G))
      (mul_nonneg (sub_nonneg.mpr hlam1.le) (sq_nonneg _))
  have hcont_w : ContinuousOn (fun s : ℝ ↦ r - lam * Real.exp (θ * s)) (Set.Icc a' b') := by
    fun_prop
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab') hcont_w
  set δ : ℝ := r - lam * Real.exp (θ * s₀)
  have hδ : 0 < δ := hadm s₀ hs₀_mem
  let fA : ℝ → ℝ := fun s ↦ Real.exp (θ * s / 2) / Real.sqrt (r - lam * Real.exp (θ * s))
  let fB : ℝ → ℝ := fun s ↦ Real.sqrt (r - lam * Real.exp (θ * s))
  have hfA_cont : ContinuousOn fA (Set.Icc a' b') :=
    (Continuous.continuousOn (by fun_prop)).div hcont_w.sqrt
      fun s hs ↦ ne_of_gt (Real.sqrt_pos.mpr (hadm s hs))
  have hopA_bdd : ∃ C : ℝ, ∀ x, ‖symAnticommFunc (hF_herm x) φ fA‖ ≤ C := by
    refine ⟨Real.exp (|θ| * max |a'| |b'| / 2) / Real.sqrt δ, fun x ↦ ?_⟩
    refine norm_symAnticommFunc_le (hF_herm x) φ fA (by positivity) fun i j ↦ ?_
    have hs := symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j
    dsimp [fA]; rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))]
    exact div_le_div₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hθs_le x i j) zero_le_two))
      (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (hs₀_min hs))
  have hopB_bdd : ∃ C : ℝ, ∀ x, ‖symAnticommFunc (hF_herm x) φ fB‖ ≤ C := by
    refine ⟨Real.sqrt r, fun x ↦ norm_symAnticommFunc_le (hF_herm x) φ fB (Real.sqrt_nonneg _)
      fun i j ↦ ?_⟩
    dsimp [fB]; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnonneg := mul_nonneg hlam0 (Real.exp_nonneg (θ * symAnticommEig (hF_herm x) φ i j))
    exact Real.sqrt_le_sqrt (by linarith)
  set L_A := liftedMulOp d π (fun x ↦ symAnticommFunc (hF_herm x) φ fA)
    (hA := aestronglyMeasurable_symAnticommFunc_of_continuousOn π hF_meas hF_herm ha' hb' hfA_cont)
    (hb := hopA_bdd)
  set L_B := liftedMulOp d π (fun x ↦ symAnticommFunc (hF_herm x) φ fB)
    (hA := aestronglyMeasurable_symAnticommFunc_of_continuousOn π hF_meas hF_herm ha' hb'
      hcont_w.sqrt)
    (hb := hopB_bdd)
  have hL_A_sa : IsSelfAdjoint L_A :=
    isSelfAdjoint_liftedMulOp d π _ fun x ↦ isSelfAdjoint_symAnticommFunc (hF_herm x) φ fA
  have hL_AB (G : LiftedL2 d π) : L_A (L_B G) = M_half G := by
    apply Lp.ext
    filter_upwards [liftedMulOp_ae_eq d π (fun x ↦ symAnticommFunc (hF_herm x) φ fA) (L_B G),
      liftedMulOp_ae_eq d π (fun x ↦ symAnticommFunc (hF_herm x) φ fB) G,
      stepExpMulOp_ae_eq d π F_seq 0 φ (θ / 2) G] with x hxA hxB hxM
    rw [hxA, hxB, hxM, ← mul_apply_eq_comp, ← symAnticommFunc_mul,
      ← symAnticommFunc_exp (hF_herm x) φ (θ / 2)]
    congr 1; refine symAnticommFunc_congr (hF_herm x) φ fun i j ↦ ?_
    have hs := symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j
    dsimp [fA, fB]; rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (hadm _ hs)))]
    congr 1; ring
  have hL_A_norm_sq (Z : HSMatrix d) :
      ‖L_A (liftedEmbed d π Z)‖ ^ 2 =
        ∫ x, (inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re ∂π := by
    rw [l2_norm_sq_eq_integral_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [liftedMulOp_ae_eq d π (fun x ↦ symAnticommFunc (hF_herm x) φ fA)
        (liftedEmbed d π Z), liftedEmbed_ae_eq d π Z] with x hxA hxZ
    rw [hxA, hxZ, norm_symAnticommFunc_sq]; congr 3
    refine symAnticommFunc_congr (hF_herm x) φ fun i j ↦ ?_
    have hs := symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j
    dsimp [fA]; rw [psiResolvent_def, div_pow, ← Real.exp_nat_mul, Real.sq_sqrt (hadm _ hs).le]
    congr 2; ring
  have hL_B_norm_sq (G : LiftedL2 d π) :
      ‖L_B G‖ ^ 2 = r * ‖G‖ ^ 2 - lam * (inner ℂ G (M_full G)).re := by
    rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq, hM_full_inner]
    have hae : (fun x ↦ ‖(L_B G) x‖ ^ 2) =ᵐ[π]
        fun x ↦ r * ‖G x‖ ^ 2 - lam *
          (inner ℂ (G x) (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x))).re := by
      filter_upwards [liftedMulOp_ae_eq d π (fun x ↦ symAnticommFunc (hF_herm x) φ fB) G] with x hxB
      rw [hxB, norm_symAnticommFunc_sq, ← symAnticommFunc_exp (hF_herm x) φ θ]
      have hfn : symAnticommFunc (hF_herm x) φ (fun s ↦ fB s ^ 2) =
          symAnticommFunc (hF_herm x) φ (fun s ↦ r - lam * Real.exp (θ * s)) :=
        symAnticommFunc_congr (hF_herm x) φ fun i j ↦ Real.sq_sqrt
          (hadm _ (symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j)).le
      have hr_fn : symAnticommFunc (hF_herm x) φ (fun _ ↦ r) =
          ((r : ℝ) : ℂ) • symAnticommFunc (hF_herm x) φ (fun _ ↦ 1) := by
        rw [← symAnticommFunc_smul]; congr 1; ext _; ring
      rw [hfn, symAnticommFunc_sub, symAnticommFunc_smul, hr_fn, symAnticommFunc_one,
        sub_apply, smul_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; norm_cast
    have hint_re : Integrable (fun x ↦
        (inner ℂ (G x) (NormedSpace.exp ((θ : ℂ) • symAnticommOp (F_seq 0 x) φ) (G x))).re) π :=
      Complex.reCLM.integrable_comp (hint_exp_inner G)
    rw [integral_congr_ae hae,
      integral_sub ((Lp.memLp G).norm.integrable_sq.const_mul r) (hint_re.const_mul lam),
      integral_const_mul, integral_const_mul]
  refine opNorm_le_of_isSelfAdjoint_re_inner_le_lifted π hB_sa hr.le hpos fun G ↦ ?_
  set Y : HSMatrix d := ContinuousLinearMap.adjoint (liftedEmbed d π) (M_half G)
  have hY_sq : ‖Y‖ ^ 2 = (inner ℂ (L_A (liftedEmbed d π Y)) (L_B G)).re := by
    have h1 : inner ℂ Y Y = starRingEnd ℂ (inner ℂ (L_A (liftedEmbed d π Y)) (L_B G)) := by
      calc inner ℂ Y Y = inner ℂ (M_half G) (liftedEmbed d π Y) :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = starRingEnd ℂ (inner ℂ (liftedEmbed d π Y) (L_A (L_B G))) := by
            rw [hL_AB G, ← inner_conj_symm]
        _ = starRingEnd ℂ (inner ℂ (L_A (liftedEmbed d π Y)) (L_B G)) := by
            rw [← ContinuousLinearMap.adjoint_inner_left, hL_A_sa.adjoint_eq]
    have h2 := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.conj_re] at h2; norm_cast at h2
  have hY_le : ‖Y‖ ^ 2 ≤ ‖L_A (liftedEmbed d π Y)‖ * ‖L_B G‖ :=
    hY_sq ▸ (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  have hY_mul : ‖Y‖ ^ 2 * ((1 - lam) * ‖Y‖ ^ 2) ≤ ‖Y‖ ^ 2 * ‖L_B G‖ ^ 2 := by
    have hsq4 := pow_le_pow_left₀ (sq_nonneg _) hY_le 2; rw [mul_pow] at hsq4
    calc ‖Y‖ ^ 2 * ((1 - lam) * ‖Y‖ ^ 2) = (1 - lam) * (‖Y‖ ^ 2) ^ 2 := by ring
      _ ≤ ((1 - lam) * ‖L_A (liftedEmbed d π Y)‖ ^ 2) * ‖L_B G‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hsq4 h1lam]
      _ ≤ ‖Y‖ ^ 2 * ‖L_B G‖ ^ 2 := by
          rw [hL_A_norm_sq Y]; exact mul_le_mul_of_nonneg_right (hsec Y) (sq_nonneg _)
  have hY_bound : (1 - lam) * ‖Y‖ ^ 2 ≤ ‖L_B G‖ ^ 2 := by
    by_cases hY0 : Y = 0
    · simp [hY0]
    · exact le_of_mul_le_mul_left hY_mul (sq_pos_of_pos (norm_pos_iff.mpr hY0))
  rw [hquad_eq G]; have hLB := hL_B_norm_sq G; linarith

private lemma bernoulli_hoeffding_two_point_mat {a b p : ℝ} (hab : a ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    (1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b) ≤
      Real.exp (θ * ((1 - p) * a + p * b) + θ ^ 2 * (b - a) ^ 2 / 8) := by
  let ν : Measure Bool :=
    ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩
  set m : ℝ := (1 - p) * a + p * b
  let Y : Bool → ℝ := fun z ↦ (if z then b else a) - m
  have hY_int : ∫ z, Y z ∂ν = 0 := by
    dsimp [ν, Y]; rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, smul_eq_mul]
    dsimp [m]; ring
  have hmgf := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := a - m) (b := b - m)
    (Measurable.aemeasurable (by fun_prop))
    (Eventually.of_forall fun z : Bool ↦ by
      cases z <;> simp only [Y, m, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith)
    hY_int).mgf_le θ
  have hmgf_val : mgf Y ν θ =
      Real.exp (-θ * m) * ((1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b)) := by
    dsimp [mgf, ν, Y]; rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, smul_eq_mul,
      mul_sub, Real.exp_sub]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]; ring
  have hnn_eq : (((‖(b - m) - (a - m)‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) * θ ^ 2 / 2 =
      θ ^ 2 * (b - a) ^ 2 / 8 := by
    have hsub : (b - m) - (a - m) = b - a := by ring
    push_cast; rw [hsub, Real.norm_of_nonneg (sub_nonneg.mpr hab)]; ring
  rw [hmgf_val, hnn_eq] at hmgf
  calc (1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b)
    _ = Real.exp (θ * m) *
          (Real.exp (-θ * m) * ((1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b))) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (θ * m) * Real.exp (θ ^ 2 * (b - a) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (θ * m + θ ^ 2 * (b - a) ^ 2 / 8) := (Real.exp_add _ _).symm

/-- Matrix one-step resolvent bound (`\label{lem:matrix-one-step}`): for a centered Hermitian
matrix-valued random variable `F` satisfying `a I_d ⪯ F ⪯ b I_d` (`a < b`), `λ ∈ [0, 1)`,
`θ ∈ ℝ`, and `φ ∈ [-π/2, π/2]`,
`‖M_{t,φ}(θ)^{1/2} Q_λ M_{t,φ}(θ)^{1/2}‖ ≤ exp(((1 + λ)/(1 - λ)) θ^2 (b - a)^2 / 8)`. -/
theorem matrix_one_step_bound {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a b : ℝ} (hab : a < b) {F : 𝒳 → Matrix d d ℂ}
    (hF_meas : ∀ i j, Measurable (fun x ↦ F x i j))
    (hF_herm : ∀ x, (F x).IsHermitian)
    (hF_mean : ∀ i j, ∫ x, F x i j ∂π = 0)
    (ha : ∀ x, ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F x)
    (hb : ∀ x, F x ≤ ((b : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    let F_seq : ℕ → 𝒳 → Matrix d d ℂ := fun _ ↦ F
    have hF_seq_meas : ∀ s i j, Measurable (fun x ↦ F_seq s x i j) := fun _ ↦ hF_meas
    have hF_seq_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F_seq s x‖ ≤ C := fun _ ↦
      ⟨max |a| |b|, fun x ↦ norm_le_max_abs_of_loewner (hF_herm x) (ha x) (hb x)⟩
    ‖stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound) *
        liftedLeonPerronOp d π lam *
        stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound)‖ ≤
      Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 * (b - a) ^ 2 / 8)) := by
  intro F_seq hF_seq_meas hF_seq_bound
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1; have h1plam : 0 < 1 + lam := by linarith
  by_cases hd : IsEmpty d
  · have hop0 :
        stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound) *
          liftedLeonPerronOp d π lam *
          stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound) =
          0 := by
      ext G : 1; apply Lp.ext
      exact Eventually.of_forall fun x ↦ HSMatrix.ext (Matrix.ext fun i _ ↦ hd.elim i)
    rw [hop0, norm_zero]; exact Real.exp_nonneg _
  have : Nonempty d := not_isEmpty_iff.mp hd
  set c : ℝ := Real.cos φ
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc hφ; have hc1 : c ≤ 1 := Real.cos_le_one φ
  by_cases hc_eq : c = 0
  · have hM_one :
        stepExpMulOp d π F_seq 0 φ (θ / 2) (hF_meas := hF_seq_meas) (hF_bound := hF_seq_bound) =
          1 := by
      ext G : 1; apply Lp.ext
      filter_upwards [stepExpMulOp_ae_eq d π F_seq 0 φ (θ / 2) G] with x hx
      have hT0 : ((θ / 2 : ℝ) : ℂ) • symAnticommOp (F_seq 0 x) φ = 0 := by
        ext Z : 1; apply HSMatrix.ext
        rw [smul_apply, symAnticommOp_apply, zero_apply, HSMatrix.toMatrix_smul,
          HSMatrix.toMatrix_zero]
        change ((θ / 2 : ℝ) : ℂ) •
          (((c / 2 : ℝ) : ℂ) • (F_seq 0 x * Z.toMatrix + Z.toMatrix * F_seq 0 x)) = 0
        simp [hc_eq]
      rw [hx, hT0, NormedSpace.exp_zero]; rfl
    have hQ_le : ‖liftedLeonPerronOp d π lam‖ ≤ 1 := by
      refine opNorm_le_of_isSelfAdjoint_re_inner_le_lifted π
        (isSelfAdjoint_liftedLeonPerronOp d π lam) zero_le_one (fun G ↦ ?_) (fun G ↦ ?_)
      all_goals
        set u := liftedConstProj d π G; set v := (1 - liftedConstProj d π) G
        have huv : u + v = G := by simp [u, v]
        have horth : inner ℂ u v = 0 := by
          have hadj : ContinuousLinearMap.adjoint (liftedConstProj d π) v = 0 := by
            rw [(isSelfAdjoint_liftedConstProj d π).adjoint_eq]
            change (liftedConstProj d π * (1 - liftedConstProj d π)) G = 0
            rw [mul_sub, mul_one, liftedConstProj_mul_liftedConstProj, sub_self, zero_apply]
          rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
        have horth' : inner ℂ v u = 0 := by rw [← inner_conj_symm, horth, map_zero]
        have hG_sq : ‖G‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
          rw [← huv, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, horth, Complex.zero_re]; ring
        have hQG : liftedLeonPerronOp d π lam G = u + ((lam : ℝ) : ℂ) • v := by
          rw [liftedLeonPerronOp_def, add_apply, smul_apply]
        have hre : (inner ℂ G (liftedLeonPerronOp d π lam G)).re = ‖u‖ ^ 2 + lam * ‖v‖ ^ 2 := by
          rw [hQG]
          simp only [← huv, inner_add_left, inner_add_right, inner_smul_right,
            horth, horth', add_zero, zero_add, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
            RCLike.ofReal_eq_complex_ofReal]
          norm_cast
        rw [hre]
      · positivity
      · rw [one_mul, hG_sq]; nlinarith [sq_nonneg ‖v‖]
    rw [hM_one, one_mul, mul_one]; exact hQ_le.trans (Real.one_le_exp (by positivity))
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
  set a' : ℝ := c * a; set b' : ℝ := c * b
  have hab' : a' < b' := mul_lt_mul_of_pos_left hab hc_pos
  have ha' (x : 𝒳) : ((a' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) ≤ symAnticommOp (F x) φ :=
    (symAnticommOp_loewner_bounds (hF_herm x) (ha x) (hb x) hc0).1
  have hb' (x : 𝒳) : symAnticommOp (F x) φ ≤ ((b' : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) :=
    (symAnticommOp_loewner_bounds (hF_herm x) (ha x) (hb x) hc0).2
  have hint_F : Integrable (fun x ↦ (⟨F x⟩ : HSMatrix d)) π :=
    Integrable.of_bound (HSMatrix.measurable_mk hF_meas).aestronglyMeasurable
      ((Fintype.card d : ℝ) * max |a| |b|) (Eventually.of_forall fun x ↦
        (HSMatrix.norm_mk_le_card_mul (F x)).trans
          (mul_le_mul_of_nonneg_left (norm_le_max_abs_of_loewner (hF_herm x) (ha x) (hb x))
            (Nat.cast_nonneg _)))
  have hTop_norm (x : 𝒳) : ‖symAnticommOp (F x) φ‖ ≤ max |a'| |b'| := by
    rw [← symAnticommFunc_id (hF_herm x) φ]
    refine norm_symAnticommFunc_le (hF_herm x) φ id (by positivity) fun i j ↦ ?_
    have hs := symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j
    rw [id_eq, abs_le]; exact ⟨by linarith [hs.1, neg_abs_le a', le_max_left |a'| |b'|],
      by linarith [hs.2, le_abs_self b', le_max_right |a'| |b'|]⟩
  have hint_T (Z : HSMatrix d) : Integrable (fun x ↦ symAnticommOp (F x) φ Z) π :=
    Integrable.of_bound
      ((aestronglyMeasurable_symAnticommOp π hF_meas φ).apply_continuousLinearMap Z)
      (max |a'| |b'| * ‖Z‖) (Eventually.of_forall fun x ↦
        ((symAnticommOp (F x) φ).le_opNorm Z).trans
          (mul_le_mul_of_nonneg_right (hTop_norm x) (norm_nonneg _)))
  have hint_re_T (Z : HSMatrix d) :
      Integrable (fun x ↦ (inner ℂ Z (symAnticommOp (F x) φ Z)).re) π :=
    Complex.reCLM.integrable_comp (((innerSL ℂ Z).restrictScalars ℝ).integrable_comp (hint_T Z))
  have hint_re_T_eq (Z : HSMatrix d) :
      ∫ x, (inner ℂ Z (symAnticommOp (F x) φ Z)).re ∂π = 0 := by
    let L_in : HSMatrix d →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ Z).restrictScalars ℝ)
    change ∫ x, L_in (symAnticommOp (F x) φ Z) ∂π = 0
    rw [L_in.integral_comp_comm (hint_T Z), integral_symAnticommOp_eq_zero π hint_F
      (hsMatrix_integral_eq_zero_of_entrywise π hint_F hF_mean) φ Z, map_zero]
  have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have ha'0 : a' ≤ 0 := by
    have hpt (x : 𝒳) : a' * (Fintype.card d : ℝ) ≤
        (inner ℂ (1 : HSMatrix d) (symAnticommOp (F x) φ 1)).re := by
      have h1 := ((ContinuousLinearMap.le_def.mp (ha' x)).re_inner_nonneg_left (1 : HSMatrix d))
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_conj_symm,
        show (RCLike.ofReal ‖(1 : HSMatrix d)‖ : ℂ) ^ 2 = ((Fintype.card d : ℝ) : ℂ) by
          simp only [RCLike.ofReal_eq_complex_ofReal]; norm_cast; exact HSMatrix.norm_one_sq] at h1
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at h1; linarith
    have hint := integral_mono (integrable_const _) (hint_re_T 1) hpt
    rw [integral_const, probReal_univ, one_smul, hint_re_T_eq 1] at hint; nlinarith
  have hb'0 : 0 ≤ b' := by
    have hpt (x : 𝒳) : (inner ℂ (1 : HSMatrix d) (symAnticommOp (F x) φ 1)).re ≤
        b' * (Fintype.card d : ℝ) := by
      have h2 := ((ContinuousLinearMap.le_def.mp (hb' x)).re_inner_nonneg_left (1 : HSMatrix d))
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_conj_symm,
        show (RCLike.ofReal ‖(1 : HSMatrix d)‖ : ℂ) ^ 2 = ((Fintype.card d : ℝ) : ℂ) by
          simp only [RCLike.ofReal_eq_complex_ofReal]; norm_cast; exact HSMatrix.norm_one_sq] at h2
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at h2; linarith
    have hint := integral_mono (hint_re_T 1) (integrable_const _) hpt
    rw [integral_const, probReal_univ, one_smul, hint_re_T_eq 1] at hint; nlinarith
  set r : ℝ := Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 * (b' - a') ^ 2 / 8))
  have hr : 0 < r := Real.exp_pos _
  have hadm : ∀ s ∈ Set.Icc a' b', 0 < r - lam * Real.exp (θ * s) := by
    rw [show r = scalarResolventTarget π a' b' (fun _ ↦ 0) lam θ by
      rw [scalarResolventTarget_def, integral_zero, mul_zero, zero_add]]
    exact fun s hs ↦ scalar_resolvent_denominator_pos π hab' measurable_const
      (fun _ ↦ ⟨ha'0, hb'0⟩) hlam0 hlam1 θ hs
  have hcrit := matrix_resolvent_criterion π hab'.le hF_meas hF_herm
    (hF_seq_bound 0) ha' hb' hlam0 hlam1 hr θ hadm fun Z ↦ ?_
  · refine hcrit.trans (Real.exp_le_exp.mpr ?_)
    have hdiff : b' - a' = c * (b - a) := by dsimp [a', b']; ring
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith
    have hsq_le : (b' - a') ^ 2 ≤ (b - a) ^ 2 := by
      rw [hdiff, mul_pow]; nlinarith [sq_nonneg (b - a)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg θ)) (by norm_num))
      (div_nonneg h1plam.le h1lam.le)
  · set ψa : ℝ := psiResolvent lam θ r a'; set ψb : ℝ := psiResolvent lam θ r b'
    set μ : ℝ := -a' / (b' - a'); have hba' : 0 < b' - a' := sub_pos.mpr hab'
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hba'.le
    have hμ1 : μ ≤ 1 := (div_le_one hba').mpr (by linarith)
    set c₀ : ℝ := (1 - μ) * ψa + μ * ψb; set c₁ : ℝ := (ψb - ψa) / (b' - a')
    let g_lin : ℝ → ℝ := fun s ↦ ((b' - s) / (b' - a')) * ψa + ((s - a') / (b' - a')) * ψb
    have hpt (x : 𝒳) :
        (inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re ≤
          c₀ * ‖Z‖ ^ 2 + c₁ * (inner ℂ Z (symAnticommOp (F x) φ Z)).re := by
      have hmono := re_inner_symAnticommFunc_mono (hF_herm x) φ
        (g₁ := psiResolvent lam θ r) (g₂ := g_lin)
        (fun i j ↦ psiResolvent_le_endpoint_interp hab' hlam0 hr hadm
          (symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j)) Z
      have hfn_eq : symAnticommFunc (hF_herm x) φ g_lin =
          ((c₀ : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) +
            ((c₁ : ℝ) : ℂ) • symAnticommOp (F x) φ := by
        have h1 : symAnticommFunc (hF_herm x) φ g_lin =
            symAnticommFunc (hF_herm x) φ (fun s ↦ c₀ * 1 + c₁ * s) :=
          symAnticommFunc_congr (hF_herm x) φ fun i j ↦ by
            dsimp [g_lin, c₀, c₁, μ]; have hba0 : b' - a' ≠ 0 := ne_of_gt hba'; field_simp; ring
        rw [h1, symAnticommFunc_add, symAnticommFunc_smul, symAnticommFunc_smul,
          symAnticommFunc_one, show (fun s : ℝ ↦ s) = id from rfl, symAnticommFunc_id]
      rw [hfn_eq, add_apply, smul_apply, smul_apply, one_apply_eq_self, inner_add_right,
        inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hmono
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hmono
      exact_mod_cast hmono
    have hint_lhs : Integrable (fun x ↦
        (inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re) π := by
      have hcont_psi : ContinuousOn (psiResolvent lam θ r) (Set.Icc a' b') := by
        rw [show psiResolvent lam θ r = fun s ↦ Real.exp (θ * s) / (r - lam * Real.exp (θ * s)) from
          funext fun s ↦ psiResolvent_def lam θ r s]
        exact (Continuous.continuousOn (by fun_prop)).div (by fun_prop)
          fun s hs ↦ ne_of_gt (hadm s hs)
      have hbound (x : 𝒳) :
          ‖(inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re‖ ≤
            (max ψa ψb + |c₁| * max |a'| |b'|) * ‖Z‖ ^ 2 := by
        have hnonneg :
            0 ≤ (inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re := by
          rw [re_inner_symAnticommFunc]
          exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
            (psiResolvent_nonneg (hadm _
              (symAnticommEig_mem_Icc_of_loewner (hF_herm x) (ha' x) (hb' x) i j))) (sq_nonneg _)
        have hc₀_le_max : c₀ ≤ max ψa ψb :=
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ψa ψb) (sub_nonneg.mpr hμ1))
            (mul_le_mul_of_nonneg_left (le_max_right ψa ψb) hμ0)).trans_eq (by ring)
        have hT_abs : |(inner ℂ Z (symAnticommOp (F x) φ Z)).re| ≤ max |a'| |b'| * ‖Z‖ ^ 2 :=
          (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
            (by nlinarith [norm_nonneg Z, (symAnticommOp (F x) φ).le_opNorm Z, hTop_norm x]))
        have hlin_le : c₁ * (inner ℂ Z (symAnticommOp (F x) φ Z)).re ≤
            |c₁| * (max |a'| |b'| * ‖Z‖ ^ 2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT_abs (abs_nonneg c₁)
        rw [Real.norm_of_nonneg hnonneg]
        have h1 := mul_le_mul_of_nonneg_right hc₀_le_max (sq_nonneg ‖Z‖)
        exact (hpt x).trans (by nlinarith)
      exact Integrable.of_bound
        (Complex.reCLM.continuous.comp_aestronglyMeasurable
          (((innerSL ℂ Z).restrictScalars ℝ).continuous.comp_aestronglyMeasurable
            ((aestronglyMeasurable_symAnticommFunc_of_continuousOn π hF_meas hF_herm ha' hb'
              hcont_psi).apply_continuousLinearMap Z)))
        ((max ψa ψb + |c₁| * max |a'| |b'|) * ‖Z‖ ^ 2) (Eventually.of_forall hbound)
    have hint_bound :
        ∫ x, (inner ℂ Z (symAnticommFunc (hF_herm x) φ (psiResolvent lam θ r) Z)).re ∂π ≤
          c₀ * ‖Z‖ ^ 2 := by
      have hint_rhs : Integrable (fun x ↦
          c₀ * ‖Z‖ ^ 2 + c₁ * (inner ℂ Z (symAnticommOp (F x) φ Z)).re) π :=
        (integrable_const _).add ((hint_re_T Z).const_mul c₁)
      refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
      rw [integral_add (integrable_const _) ((hint_re_T Z).const_mul c₁),
        integral_const, probReal_univ, one_smul, integral_const_mul, hint_re_T_eq Z]; ring
    set A : ℝ := Real.exp (θ * a'); set B : ℝ := Real.exp (θ * b')
    set p : ℝ := effectiveBernoulliParam lam μ
    have h1plam_ne : lam ≠ -1 := by linarith
    have hp_mem : p ∈ Set.Icc 0 1 := effectiveBernoulliParam_mem_Icc hlam0 hlam1 hμ0 hμ1
    have hrA : 0 < r - lam * A := hadm a' (Set.left_mem_Icc.mpr hab'.le)
    have hrB : 0 < r - lam * B := hadm b' (Set.right_mem_Icc.mpr hab'.le)
    have hamgm : (1 - p) * A + p * B ≤ (r + lam * A * B / r) / (1 + lam) := by
      have hAB_pos : 0 < A * B / r := div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hr
      have h1p0 : 1 + lam ≠ 0 := ne_of_gt h1plam; have h1m0 : 1 - lam ≠ 0 := ne_of_gt h1lam
      have hrpow : r ^ (1 / (1 + lam)) * (A * B / r) ^ (lam / (1 + lam)) =
          Real.exp (θ * ((1 - p) * a' + p * b') + θ ^ 2 * (b' - a') ^ 2 / 8) := by
        rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hAB_pos, ← Real.exp_add]; congr 1
        have hlog_AB : Real.log (A * B / r) = θ * (a' + b') - Real.log r := by
          dsimp [A, B]; rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
            (ne_of_gt hr), Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
            Real.log_exp, Real.log_exp]; ring
        have hlog_r : Real.log r =
            θ * ((1 - μ) * a' + μ * b') + (1 + lam) / (1 - lam) * (θ ^ 2 * (b' - a') ^ 2 / 8) := by
          dsimp [r]; rw [Real.log_exp]; dsimp [μ]; field_simp; ring
        have hp_mean : (1 - p) * a' + p * b' =
            ((1 - lam) * ((1 - μ) * a' + μ * b') + lam * (a' + b')) / (1 + lam) := by
          dsimp [p]; rw [effectiveBernoulliParam_def]; field_simp; ring
        rw [hlog_AB, hlog_r, hp_mean]; field_simp; ring
      calc (1 - p) * A + p * B
        _ ≤ Real.exp (θ * ((1 - p) * a' + p * b') + θ ^ 2 * (b' - a') ^ 2 / 8) :=
            bernoulli_hoeffding_two_point_mat hab'.le hp_mem.1 hp_mem.2 θ
        _ = r ^ (1 / (1 + lam)) * (A * B / r) ^ (lam / (1 + lam)) := hrpow.symm
        _ ≤ 1 / (1 + lam) * r + lam / (1 + lam) * (A * B / r) :=
            Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1plam.le)
              (div_nonneg hlam0 h1plam.le) hr.le hAB_pos.le (by field_simp)
        _ = (r + lam * A * B / r) / (1 + lam) := by field_simp
    have hstep2 : r * ((1 + lam) * ((1 - p) * A + p * B)) ≤ r * (r + lam * A * B / r) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀' h1plam).mp hamgm) hr.le
    have hcomb : (1 + lam) * ((1 - p) * A + p * B) =
        lam * (A + B) + (1 - lam) * ((1 - μ) * A + μ * B) := by
      have h1p0 : 1 + lam ≠ 0 := ne_of_gt h1plam
      dsimp [p]; rw [effectiveBernoulliParam_def]; field_simp; ring
    rw [hcomb] at hstep2
    have hstep3 : (1 - lam) * ((1 - μ) * A * (r - lam * B) + μ * B * (r - lam * A)) ≤
        (r - lam * A) * (r - lam * B) := by
      have hr0 : r ≠ 0 := ne_of_gt hr
      rw [show r * (r + lam * A * B / r) = r ^ 2 + lam * A * B by field_simp] at hstep2; nlinarith
    have hc₀_le : (1 - lam) * c₀ ≤ 1 := by
      dsimp [c₀, ψa, ψb]; rw [psiResolvent_def, psiResolvent_def]
      have hrA0 : r - lam * A ≠ 0 := ne_of_gt hrA; have hrB0 : r - lam * B ≠ 0 := ne_of_gt hrB
      have hdiv : (1 - lam) * ((1 - μ) * (A / (r - lam * A)) + μ * (B / (r - lam * B))) =
          ((1 - lam) * ((1 - μ) * A * (r - lam * B) + μ * B * (r - lam * A))) /
            ((r - lam * A) * (r - lam * B)) := by field_simp
      rw [hdiv, div_le_one (mul_pos hrA hrB)]; exact hstep3
    nlinarith [mul_le_mul_of_nonneg_left hint_bound h1lam.le,
      mul_le_mul_of_nonneg_right hc₀_le (sq_nonneg ‖Z‖)]

/-- Sequence-indexed matrix one-step resolvent bound (`\label{lem:matrix-one-step}` at step `t`). -/
theorem matrix_one_step_bound_seq {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a b : ℕ → ℝ} (hab : ∀ t, a t < b t) {F : ℕ → 𝒳 → Matrix d d ℂ}
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F t x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F t x i j ∂π = 0)
    (ha : ∀ t x, ((a t : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F t x)
    (hb : ∀ t x, F t x ≤ ((b t : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    (hF_bound : ∀ t, ∃ C : ℝ, ∀ x, ‖F t x‖ ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (t : ℕ) :
    ‖stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) *
        liftedLeonPerronOp d π lam *
        stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound)‖ ≤
      Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 * (b t - a t) ^ 2 / 8)) := by
  have hstep_eq :
      stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) =
        stepExpMulOp d π (fun _ ↦ F t) 0 φ (θ / 2) (hF_meas := fun _ ↦ hF_meas t)
          (hF_bound := fun _ ↦ ⟨max |a t| |b t|,
            fun x ↦ norm_le_max_abs_of_loewner (hF_herm t x) (ha t x) (hb t x)⟩) := by
    ext G : 1; apply Lp.ext
    filter_upwards [stepExpMulOp_ae_eq d π F t φ (θ / 2) G,
      stepExpMulOp_ae_eq d π (fun _ ↦ F t) 0 φ (θ / 2) G] with x hx1 hx2; rw [hx1, hx2]
  rw [hstep_eq]
  exact matrix_one_step_bound π (hab t) (hF_meas t) (hF_herm t) (hF_mean t)
    (ha t) (hb t) hlam0 hlam1 θ hφ

end MatrixResolvent

end

end Papers.arxiv_2609_23098
