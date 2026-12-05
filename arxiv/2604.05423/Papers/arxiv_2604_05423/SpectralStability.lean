module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranali Roy Chowdhury, Soumyendu Raha, "A
   graph based advection framework for climate-driven species distribution", arXiv:2604.05423,
   https://arxiv.org/abs/2604.05423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal Eigenvalue, Metzler Positivity, and Linear Spectral Stability

Formalization of Definition 2.4 (`principal eigenvalue`) and the linear spectral stability and
comparison foundations underlying Theorem 3.1 of Pranali Roy Chowdhury and Soumyendu Raha,
*A graph based advection framework for climate-driven species distribution* (`arXiv:2604.05423`):

1. **Principal eigenvalue (`principalEigenvalue`, Definition 2.4)**:
   defines `principalEigenvalue M := sSup (Complex.re '' spectrum ℂ (M.map Complex.ofReal))`,
   proves finiteness and nonemptiness of the complex spectrum on nonempty finite vertex sets,
   attainment by an actual complex eigenvalue and eigenvector, upper-bound property, and real
   eigenvector realization for symmetric matrices.
2. **Metzler matrices and positivity of `NormedSpace.exp (t • M)` (`IsMetzler`)**:
   proves entrywise nonnegativity of `NormedSpace.exp (t • M)` for `0 ≤ t` whenever all
   off-diagonal entries of `M` are nonnegative, via the shift decomposition
   `M = (M + c • 1) - c • 1`.
3. **Hurwitz exponential decay (`principalEigenvalue M < 0`) and instability
   (`0 < principalEigenvalue M`)**:
   constructs a dual-flag quadratic Lyapunov function over `ℂ` to prove exponential decay
   `‖NormedSpace.exp (t • M) *ᵥ v‖ ≤ C * Real.exp (-η * t) * ‖v‖` when
   `principalEigenvalue M < 0`, and exhibits an exponentially growing linear trajectory when
   `0 < principalEigenvalue M`.

## Main declarations

- `principalEigenvalue`, `IsMetzler`
- `spectrum_map_ofReal_finite`, `spectrum_map_ofReal_nonempty`,
  `exists_mem_spectrum_re_eq_principalEigenvalue`, `re_le_principalEigenvalue_of_mem_spectrum`,
  `exists_eigenvector_principalEigenvalue`, `exists_real_eigenvector_principalEigenvalue_of_isSymm`
- `exp_smul_nonneg_of_isMetzler`, `exp_smul_mulVec_le_of_isMetzler`
- `exists_exp_smul_norm_le_of_principalEigenvalue_neg`,
  `exists_linear_orbit_unbounded_of_principalEigenvalue_pos`

## Source correspondence

- `Main_Manuscript.tex`:
  - Section 2, Definition 2.4 (lines 172–180): `principalEigenvalue`,
    `exists_mem_spectrum_re_eq_principalEigenvalue`, `re_le_principalEigenvalue_of_mem_spectrum`.
  - Section 3.1, Theorem 3.1 linearization & stability mechanism (lines 387–409):
    `exists_eigenvector_principalEigenvalue`, `IsMetzler`, `exp_smul_nonneg_of_isMetzler`,
    `exists_exp_smul_norm_le_of_principalEigenvalue_neg`,
    `exists_linear_orbit_unbounded_of_principalEigenvalue_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix NormedSpace

namespace Papers.arxiv_2604_05423

section PrincipalEigenvalue

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Definition 2.4 (Principal eigenvalue / spectral abscissa)**:
`λ₁(M) = max { Re(λ) : λ ∈ σ(M) }`, defined as the supremum of real parts of eigenvalues in the
complex spectrum `spectrum ℂ (M.map Complex.ofReal)`. -/
noncomputable def principalEigenvalue (M : Matrix V V ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (M.map Complex.ofReal))

/-- Definitional unfolding of `principalEigenvalue`. -/
lemma principalEigenvalue_def (M : Matrix V V ℝ) :
    principalEigenvalue M = sSup (Complex.re '' spectrum ℂ (M.map Complex.ofReal)) := rfl

/-- The complex spectrum of a finite real matrix is finite. -/
theorem spectrum_map_ofReal_finite (M : Matrix V V ℝ) :
    (spectrum ℂ (M.map Complex.ofReal)).Finite := by
  let A : Matrix V V ℂ := M.map Complex.ofReal
  have hsub : spectrum ℂ A ⊆ (A.charpoly.roots.toFinset : Set ℂ) := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero]
    exact hμ
  exact (A.charpoly.roots.toFinset.finite_toSet).subset hsub

/-- On a nonempty finite vertex set, the complex spectrum of any real matrix is nonempty. -/
theorem spectrum_map_ofReal_nonempty [Nonempty V] (M : Matrix V V ℝ) :
    (spectrum ℂ (M.map Complex.ofReal)).Nonempty := by
  let A : Matrix V V ℂ := M.map Complex.ofReal
  have hdeg : A.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly hdeg
  exact ⟨μ, (Matrix.mem_spectrum_iff_isRoot_charpoly).mpr hμ⟩

/-- **Definition 2.4 (Attainment)**: on a nonempty finite vertex set, `principalEigenvalue M` is
attained as `μ.re` for some eigenvalue `μ ∈ spectrum ℂ (M.map Complex.ofReal)`. -/
theorem exists_mem_spectrum_re_eq_principalEigenvalue [Nonempty V] (M : Matrix V V ℝ) :
    ∃ μ ∈ spectrum ℂ (M.map Complex.ofReal), μ.re = principalEigenvalue M := by
  have hfin : (Complex.re '' spectrum ℂ (M.map Complex.ofReal)).Finite :=
    (spectrum_map_ofReal_finite M).image Complex.re
  have hne : (Complex.re '' spectrum ℂ (M.map Complex.ofReal)).Nonempty :=
    (spectrum_map_ofReal_nonempty M).image Complex.re
  exact hfin.isCompact.sSup_mem hne

/-- Every eigenvalue `μ ∈ spectrum ℂ (M.map Complex.ofReal)` satisfies
`μ.re ≤ principalEigenvalue M`. -/
theorem re_le_principalEigenvalue_of_mem_spectrum {M : Matrix V V ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) :
    μ.re ≤ principalEigenvalue M := by
  have hbdd : BddAbove (Complex.re '' spectrum ℂ (M.map Complex.ofReal)) :=
    ((spectrum_map_ofReal_finite M).image Complex.re).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem Complex.re hμ)

/-- Complex eigenpair realization of `principalEigenvalue M`: there exist `μ : ℂ` and `φ : V → ℂ`
with `φ ≠ 0`, `(M.map Complex.ofReal) *ᵥ φ = μ • φ`, and `μ.re = principalEigenvalue M`. -/
theorem exists_eigenvector_principalEigenvalue [Nonempty V] (M : Matrix V V ℝ) :
    ∃ (μ : ℂ) (φ : V → ℂ),
      φ ≠ 0 ∧ (M.map Complex.ofReal) *ᵥ φ = μ • φ ∧ μ.re = principalEigenvalue M := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_principalEigenvalue M
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨φ, hφ_eig, hφ_ne⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, φ, hφ_ne, ?_, hre⟩
  simpa [Matrix.toLin'_apply] using hφ_eig

/-- For a real symmetric matrix `M`, `principalEigenvalue M` is an actual real eigenvalue with a
nonzero real eigenvector `M *ᵥ φ = principalEigenvalue M • φ`. -/
theorem exists_real_eigenvector_principalEigenvalue_of_isSymm [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    ∃ φ : V → ℝ, φ ≠ 0 ∧ M *ᵥ φ = principalEigenvalue M • φ := by
  obtain ⟨μ, φ, hφ_ne, heig, hre⟩ := exists_eigenvector_principalEigenvalue M
  let A : Matrix V V ℂ := M.map Complex.ofReal
  have him : μ.im = 0 := by
    have hmul : star φ ⬝ᵥ (A *ᵥ φ) = μ * (star φ ⬝ᵥ φ) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hself : star (star φ ⬝ᵥ (A *ᵥ φ)) = star φ ⬝ᵥ (A *ᵥ φ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hAij : star (A j i) = A i j := by
        simp [A, hM.apply j i]
      rw [hAij]
      ring
    have hnorm_self : star (star φ ⬝ᵥ φ) = star φ ⬝ᵥ φ := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    have hconj : starRingEnd ℂ μ * (star φ ⬝ᵥ φ) = μ * (star φ ⬝ᵥ φ) := by
      calc starRingEnd ℂ μ * (star φ ⬝ᵥ φ)
        _ = starRingEnd ℂ μ * star (star φ ⬝ᵥ φ) := by rw [hnorm_self]
        _ = star (μ * (star φ ⬝ᵥ φ)) := by rw [star_mul, Complex.star_def, mul_comm]
        _ = star (star φ ⬝ᵥ (A *ᵥ φ)) := by rw [hmul]
        _ = star φ ⬝ᵥ (A *ᵥ φ) := hself
        _ = μ * (star φ ⬝ᵥ φ) := hmul
    have hnorm_pos : 0 < (star φ ⬝ᵥ φ).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ_ne
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have h1 : (star (φ i)).re * (φ i).re - (star (φ i)).im * (φ i).im =
            (φ i).re ^ 2 + (φ i).im ^ 2 := by
          simp; ring
        rw [h1]
        positivity
      · have h1 : (star (φ i₀)).re * (φ i₀).re - (star (φ i₀)).im * (φ i₀).im =
            (φ i₀).re ^ 2 + (φ i₀).im ^ 2 := by
          simp; ring
        rw [h1]
        by_cases hre₀ : (φ i₀).re = 0
        · have him₀ : (φ i₀).im ≠ 0 := fun him0 ↦ hi₀ (Complex.ext hre₀ him0)
          have : 0 < (φ i₀).im ^ 2 := sq_pos_of_ne_zero him₀
          positivity
        · have : 0 < (φ i₀).re ^ 2 := sq_pos_of_ne_zero hre₀
          positivity
    have hnorm_ne : star φ ⬝ᵥ φ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_pos
    have hmu_eq : starRingEnd ℂ μ = μ := mul_right_cancel₀ hnorm_ne hconj
    have him_eq : -μ.im = μ.im := congr_arg Complex.im hmu_eq
    linarith
  have hμ_real : μ = (principalEigenvalue M : ℂ) := Complex.ext hre him
  let φ_re : V → ℝ := fun i ↦ (φ i).re
  let φ_im : V → ℝ := fun i ↦ (φ i).im
  have hre_eig : M *ᵥ φ_re = principalEigenvalue M • φ_re := by
    ext i
    have hi := congr_arg Complex.re (congr_fun heig i)
    rw [hμ_real] at hi
    simpa [φ_re, Matrix.mulVec, dotProduct, Complex.ofReal_re] using hi
  have him_eig : M *ᵥ φ_im = principalEigenvalue M • φ_im := by
    ext i
    have hi := congr_arg Complex.im (congr_fun heig i)
    rw [hμ_real] at hi
    simpa [φ_im, Matrix.mulVec, dotProduct, Complex.ofReal_im] using hi
  by_cases hre_ne : φ_re ≠ 0
  · exact ⟨φ_re, hre_ne, hre_eig⟩
  · push Not at hre_ne
    have him_ne : φ_im ≠ 0 := by
      intro him_zero
      apply hφ_ne
      ext i
      exact Complex.ext (congr_fun hre_ne i) (congr_fun him_zero i)
    exact ⟨φ_im, him_ne, him_eig⟩

end PrincipalEigenvalue

section MetzlerPositivity

/-- A real square matrix `M` is *Metzler* (essentially nonnegative) if all its off-diagonal entries
are nonnegative (`i ≠ j → 0 ≤ M i j`). -/
def IsMetzler {V : Type*} (M : Matrix V V ℝ) : Prop :=
  ∀ i j : V, i ≠ j → 0 ≤ M i j

/-- Definitional unfolding of `IsMetzler`. -/
lemma isMetzler_def {V : Type*} (M : Matrix V V ℝ) :
    IsMetzler M ↔ ∀ i j : V, i ≠ j → 0 ≤ M i j := Iff.rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

private lemma matrix_pow_nonneg_of_entry_nonneg {B : Matrix V V ℝ}
    (hB : ∀ i j : V, 0 ≤ B i j) (n : ℕ) (i j : V) :
    0 ≤ (B ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hB k j)

/-- **Metzler exponential positivity**: if `M` is Metzler and `0 ≤ t`, every entry of
`NormedSpace.exp (t • M)` is nonnegative. -/
theorem exp_smul_nonneg_of_isMetzler {M : Matrix V V ℝ} (hM : IsMetzler M)
    {t : ℝ} (ht : 0 ≤ t) (i j : V) :
    0 ≤ (NormedSpace.exp (t • M)) i j := by
  let c : ℝ := ∑ k : V, |M k k|
  let B : Matrix V V ℝ := M + c • (1 : Matrix V V ℝ)
  have hB_nonneg : ∀ a b : V, 0 ≤ B a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hle : |M a a| ≤ c :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k k)) (Finset.mem_univ a)
      have hneg : -M a a ≤ |M a a| := neg_le_abs (M a a)
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one]
      linarith
    · simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hab, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero]
      exact hM a b hab
  have htB_nonneg : ∀ a b : V, 0 ≤ (t • B) a b := fun a b ↦ mul_nonneg ht (hB_nonneg a b)
  have hexp_tB_nonneg : ∀ a b : V, 0 ≤ (NormedSpace.exp (t • B)) a b := by
    intro a b
    rw [NormedSpace.exp_eq_tsum_rat]
    have hsum_entry : ∀ n : ℕ, 0 ≤ (((n.factorial : ℚ)⁻¹ • (t • B) ^ n) : Matrix V V ℝ) a b := by
      intro n
      simp only [Matrix.smul_apply, Rat.smul_def]
      refine mul_nonneg ?_ (matrix_pow_nonneg_of_entry_nonneg htB_nonneg n a b)
      exact Rat.cast_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hsummable :
        Summable fun n : ℕ ↦ (((n.factorial : ℚ)⁻¹ • (t • B) ^ n) : Matrix V V ℝ) :=
      NormedSpace.expSeries_summable_of_mem_ball' (t • B)
        ((NormedSpace.expSeries_radius_eq_top ℚ (Matrix V V ℝ)).symm ▸ edist_lt_top _ _)
    have hcomp : Continuous fun X : Matrix V V ℝ ↦ X a b := continuous_apply_apply a b
    let evalHom : Matrix V V ℝ →+ ℝ :=
      { toFun := fun X ↦ X a b
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hhasSum : HasSum (fun n : ℕ ↦ (((n.factorial : ℚ)⁻¹ • (t • B) ^ n) : Matrix V V ℝ) a b)
        ((∑' n : ℕ, (((n.factorial : ℚ)⁻¹ • (t • B) ^ n) : Matrix V V ℝ)) a b) :=
      hsummable.hasSum.map evalHom hcomp
    change 0 ≤ (∑' n : ℕ, (((n.factorial : ℚ)⁻¹ • (t • B) ^ n) : Matrix V V ℝ)) a b
    rw [← hhasSum.tsum_eq]
    exact tsum_nonneg hsum_entry
  have hsplit : t • M = t • B + (-(t * c)) • (1 : Matrix V V ℝ) := by
    ext a b
    simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hcomm : Commute (t • B) ((-(t * c)) • (1 : Matrix V V ℝ)) :=
    (Commute.one_right (t • B)).smul_right _
  have hexp_scalar :
      NormedSpace.exp ((-(t * c)) • (1 : Matrix V V ℝ)) =
        Real.exp (-(t * c)) • (1 : Matrix V V ℝ) := by
    have halg : (-(t * c)) • (1 : Matrix V V ℝ) = algebraMap ℝ (Matrix V V ℝ) (-(t * c)) :=
      (Algebra.algebraMap_eq_smul_one _).symm
    rw [halg]
    have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
      (algebraMap ℝ (Matrix V V ℝ)) (continuous_algebraMap ℝ (Matrix V V ℝ)) (-(t * c))
      ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ _)
    calc NormedSpace.exp ((algebraMap ℝ (Matrix V V ℝ)) (-(t * c)))
      _ = (algebraMap ℝ (Matrix V V ℝ)) (NormedSpace.exp (-(t * c))) := h.symm
      _ = (algebraMap ℝ (Matrix V V ℝ)) (Real.exp (-(t * c))) := by rw [← Real.exp_eq_exp_ℝ]
      _ = Real.exp (-(t * c)) • (1 : Matrix V V ℝ) := Algebra.algebraMap_eq_smul_one _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar, Algebra.mul_smul_comm, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg _) (hexp_tB_nonneg i j)

/-- Multiplication by `NormedSpace.exp (t • M)` preserves entrywise inequalities when `M` is
Metzler and `0 ≤ t`. -/
theorem exp_smul_mulVec_le_of_isMetzler {M : Matrix V V ℝ} (hM : IsMetzler M)
    {t : ℝ} (ht : 0 ≤ t) {u v : V → ℝ} (huv : ∀ i : V, u i ≤ v i) (i : V) :
    (NormedSpace.exp (t • M) *ᵥ u) i ≤ (NormedSpace.exp (t • M) *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (huv j) (exp_smul_nonneg_of_isMetzler hM ht i j)

end MetzlerPositivity

section HurwitzDecayAndInstability

private lemma two_re_star_mul_le_amgm (z w c : ℂ) {η : ℝ} (hη : 0 < η) :
    2 * Complex.re (star z * (w * c)) ≤
      η * Complex.normSq z + (Complex.normSq c / η) * Complex.normSq w := by
  have hnorm_le : Complex.re (star z * (w * c)) ≤ ‖star z * (w * c)‖ :=
    Complex.re_le_norm _
  have hnorm_eq : ‖star z * (w * c)‖ = ‖z‖ * (‖w‖ * ‖c‖) := by
    rw [norm_mul, norm_star, norm_mul]
  have hamgm : 2 * (‖z‖ * (‖w‖ * ‖c‖)) ≤ η * ‖z‖ ^ 2 + (‖c‖ ^ 2 / η) * ‖w‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt η * ‖z‖ - (‖c‖ / Real.sqrt η) * ‖w‖) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
    have hsqrt_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hexpand :
        (Real.sqrt η * ‖z‖ - (‖c‖ / Real.sqrt η) * ‖w‖) ^ 2 =
          η * ‖z‖ ^ 2 + (‖c‖ ^ 2 / η) * ‖w‖ ^ 2 - 2 * (‖z‖ * (‖w‖ * ‖c‖)) := by
      calc (Real.sqrt η * ‖z‖ - (‖c‖ / Real.sqrt η) * ‖w‖) ^ 2
        _ = Real.sqrt η ^ 2 * ‖z‖ ^ 2 + (‖c‖ ^ 2 / Real.sqrt η ^ 2) * ‖w‖ ^ 2 -
              2 * (Real.sqrt η * (‖c‖ / Real.sqrt η)) * (‖z‖ * ‖w‖) := by ring
        _ = η * ‖z‖ ^ 2 + (‖c‖ ^ 2 / η) * ‖w‖ ^ 2 - 2 * (‖z‖ * (‖w‖ * ‖c‖)) := by
          rw [hsqrt, mul_div_cancel₀ _ hsqrt_ne]
          ring
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  linarith

private lemma mem_spectrum_of_dualMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) {μ : ℂ} (hμ : μ ∈ spectrum ℂ T.dualMap) :
    μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff] at hμ ⊢
  intro hunit
  apply hμ
  obtain ⟨u, hu⟩ := hunit
  refine ⟨⟨(u : Module.End ℂ W).dualMap, u.inv.dualMap, ?_, ?_⟩, ?_⟩
  · ext φ w
    have h1 : u.inv ((u : Module.End ℂ W) w) = w :=
      congr_arg (fun f : Module.End ℂ W ↦ f w) u.inv_val
    exact congr_arg φ h1
  · ext φ w
    have h1 : (u : Module.End ℂ W) (u.inv w) = w :=
      congr_arg (fun f : Module.End ℂ W ↦ f w) u.val_inv
    exact congr_arg φ h1
  · ext φ w
    have h1 : (u : Module.End ℂ W) w = (algebraMap ℂ (Module.End ℂ W) μ - T) w :=
      congr_arg (fun f ↦ f w) hu
    change φ ((u : Module.End ℂ W) w) = μ * φ w - φ (T w)
    rw [h1]
    simp [map_sub, map_smul, smul_eq_mul]

private lemma exists_dual_lyapunov_functionals :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W = n →
      ∀ (T : Module.End ℂ W) {η : ℝ}, 0 < η →
        (∀ μ ∈ spectrum ℂ T, μ.re ≤ -η) →
        ∃ (η' : ℝ) (L : List (W →ₗ[ℂ] ℂ)),
          0 < η' ∧
          (∀ w : W, (∀ f ∈ L, f w = 0) → w = 0) ∧
          ∀ w : W,
            (L.map fun f ↦ 2 * Complex.re (star (f w) * f (T w))).sum ≤
              -η' * (L.map fun f ↦ Complex.normSq (f w)).sum := by
  intro n
  induction n with
  | zero =>
    intro W _ _ _ hfin T _ _ _
    have hsub : Subsingleton W := Module.finrank_zero_iff.mp hfin
    refine ⟨1, [], zero_lt_one, fun w _ ↦ Subsingleton.elim w 0, fun w ↦ by simp⟩
  | succ n ih =>
    intro W _ _ _ hfin T η hη hspec
    have hfin_dual : Module.finrank ℂ (Module.Dual ℂ W) = n + 1 := by
      rw [Subspace.dual_finrank_eq, hfin]
    have : Nontrivial (Module.Dual ℂ W) :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ (Module.Dual ℂ W))
    obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue T.dualMap
    obtain ⟨φ, hφ_eig, hφ_ne⟩ := hμ_eig.exists_hasEigenvector
    have hμ_spec : μ ∈ spectrum ℂ T :=
      mem_spectrum_of_dualMap T (Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ_eig)
    have hμ_re : μ.re ≤ -η := hspec μ hμ_spec
    have hφ_eq : T.dualMap φ = μ • φ := Module.End.mem_genEigenspace_one.mp hφ_eig
    have hφ_apply : ∀ w : W, φ (T w) = μ * φ w := fun w ↦ by
      have h1 : (T.dualMap φ) w = (μ • φ) w := congr_arg (fun g ↦ g w) hφ_eq
      simpa [Module.Dual.transpose_apply] using h1
    have hex : ∃ w₁ : W, φ w₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ_ne (LinearMap.ext hall)
    obtain ⟨w₁, hw₁⟩ := hex
    let v₀ : W := (φ w₁)⁻¹ • w₁
    have hv₀ : φ v₀ = 1 := by simp [v₀, inv_mul_cancel₀ hw₁]
    let K : Submodule ℂ W := LinearMap.ker φ
    have hTK : ∀ x ∈ K, T x ∈ K := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hφ_apply, hx, mul_zero]
    let TK : Module.End ℂ K := T.restrict hTK
    have hrange_top : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      exact ⟨c • v₀, by simp [hv₀]⟩
    have hfin_K : Module.finrank ℂ K = n := by
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange_top, finrank_top, Module.finrank_self, hfin] at hrank
      change 1 + Module.finrank ℂ K = n + 1 at hrank
      omega
    have hspec_K : ∀ ν ∈ spectrum ℂ TK, ν.re ≤ -η := by
      intro ν hν
      rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hν
      obtain ⟨x, hx_eig, hx_ne⟩ := hν.exists_hasEigenvector
      have hxW_ne : (x : W) ≠ 0 := Subtype.coe_ne_coe.mpr hx_ne
      have hx_eq : TK x = ν • x := Module.End.mem_genEigenspace_one.mp hx_eig
      have hxW_eig : T (x : W) = ν • (x : W) := congr_arg Subtype.val hx_eq
      have hν_T : ν ∈ spectrum ℂ T :=
        Module.End.hasEigenvalue_iff_mem_spectrum.mp
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_genEigenspace_one.mpr hxW_eig, hxW_ne⟩)
      exact hspec ν hν_T
    obtain ⟨η₀, L₀, hη₀, hsep₀, hlyap₀⟩ := ih hfin_K TK hη hspec_K
    let π : W →ₗ[ℂ] K :=
      { toFun := fun w ↦ ⟨w - φ w • v₀, by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hv₀, mul_one, sub_self]⟩
        map_add' := fun w₁ w₂ ↦ by
          ext; simp [add_smul]; abel
        map_smul' := fun c w ↦ by
          ext; simp [smul_smul, smul_sub] }
    have hπ_TK : ∀ w : W, π (T w) = TK (π w) + φ w • π (T v₀) := by
      intro w
      ext
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
        Submodule.coe_smul_of_tower]
      change T w - φ (T w) • v₀ = T (w - φ w • v₀) + φ w • (T v₀ - φ (T v₀) • v₀)
      have hTv₀ : φ (T v₀) = μ := by rw [hφ_apply, hv₀, mul_one]
      rw [hφ_apply, hTv₀, map_sub, map_smul, smul_sub, smul_smul]
      abel_nf
      dsimp only [v₀]
      rw [smul_smul, smul_smul]
      congr 2
      ring_nf
    let C₀ : ℝ := (L₀.map fun g ↦ Complex.normSq (g (π (T v₀))) / (η₀ / 2)).sum
    have hC₀_nonneg : 0 ≤ C₀ := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨g, _, rfl⟩
      exact div_nonneg (Complex.normSq_nonneg _) (by linarith)
    let M : ℝ := 1 + C₀ / η
    have hM_pos : 0 < M := by positivity
    have hM_bound : C₀ ≤ η * M ^ 2 := by
      have hM_ge_one : 1 ≤ M := by linarith [div_nonneg hC₀_nonneg hη.le]
      have hM_ge : C₀ / η ≤ M := by linarith
      have hM_sq : M ≤ M ^ 2 := by nlinarith
      calc C₀ = η * (C₀ / η) := (mul_div_cancel₀ C₀ hη.ne').symm
        _ ≤ η * M := mul_le_mul_of_nonneg_left hM_ge hη.le
        _ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left hM_sq hη.le
    let f₀ : W →ₗ[ℂ] ℂ := (M : ℂ) • φ
    let L : List (W →ₗ[ℂ] ℂ) := f₀ :: L₀.map fun g ↦ g.comp π
    refine ⟨min η (η₀ / 2), L, lt_min hη (half_pos hη₀), ?_, ?_⟩
    · intro w hw
      have hf₀ : f₀ w = 0 := hw f₀ (List.mem_cons_self ..)
      have hφw : φ w = 0 := by
        simp only [f₀, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
          Complex.ofReal_eq_zero] at hf₀
        exact hf₀.resolve_left hM_pos.ne'
      have hwK : (π w : K) = 0 := hsep₀ (π w) fun g hg ↦ by
        have hmem : g.comp π ∈ L := List.mem_cons_of_mem _ (List.mem_map_of_mem hg)
        simpa using hw (g.comp π) hmem
      have hsub : w - φ w • v₀ = 0 := congr_arg Subtype.val hwK
      simpa [hφw] using hsub
    · intro w
      have hterm₀ : 2 * Complex.re (star (f₀ w) * f₀ (T w)) ≤
          -2 * η * Complex.normSq (f₀ w) := by
        have h1 : star (f₀ w) * f₀ (T w) =
            ((M ^ 2 * Complex.normSq (φ w) : ℝ) : ℂ) * μ := by
          simp only [f₀, LinearMap.smul_apply, smul_eq_mul, hφ_apply, star_mul, Complex.star_def,
            Complex.conj_ofReal]
          have hns : starRingEnd ℂ (φ w) * φ w = (Complex.normSq (φ w) : ℂ) := by
            apply Complex.ext <;> simp [Complex.normSq_apply]; ring
          calc starRingEnd ℂ (φ w) * (M : ℂ) * ((M : ℂ) * (μ * φ w))
            _ = ((M : ℂ) * (M : ℂ)) * (starRingEnd ℂ (φ w) * φ w) * μ := by ring
            _ = ((M ^ 2 * Complex.normSq (φ w) : ℝ) : ℂ) * μ := by
              rw [hns]; push_cast; ring
        have hns₀ : Complex.normSq (f₀ w) = M ^ 2 * Complex.normSq (φ w) := by
          simp only [f₀, LinearMap.smul_apply, smul_eq_mul, Complex.normSq_mul,
            Complex.normSq_ofReal]
          ring
        rw [h1, hns₀, Complex.re_ofReal_mul]
        have hs : 0 ≤ M ^ 2 * Complex.normSq (φ w) :=
          mul_nonneg (sq_nonneg M) (Complex.normSq_nonneg (φ w))
        set s : ℝ := M ^ 2 * Complex.normSq (φ w)
        nlinarith
      have htail :
          ((L₀.map fun g ↦ g.comp π).map fun f ↦ 2 * Complex.re (star (f w) * f (T w))).sum ≤
            -(η₀ / 2) * ((L₀.map fun g ↦ g.comp π).map fun f ↦ Complex.normSq (f w)).sum +
              C₀ * Complex.normSq (φ w) := by
        rw [List.map_map, List.map_map]
        have hpoint : ∀ g ∈ L₀,
            2 * Complex.re (star (g (π w)) * g (π (T w))) ≤
              2 * Complex.re (star (g (π w)) * g (TK (π w))) +
              (η₀ / 2) * Complex.normSq (g (π w)) +
              (Complex.normSq (g (π (T v₀))) / (η₀ / 2)) * Complex.normSq (φ w) := by
          intro g _
          rw [hπ_TK w, map_add, map_smul, smul_eq_mul, mul_add]
          rw [Complex.add_re, mul_add]
          linarith [two_re_star_mul_le_amgm (g (π w)) (φ w) (g (π (T v₀))) (half_pos hη₀)]
        have hlist_sum : ∀ gs : List (K →ₗ[ℂ] ℂ),
            (∀ g ∈ gs,
              2 * Complex.re (star (g (π w)) * g (π (T w))) ≤
                2 * Complex.re (star (g (π w)) * g (TK (π w))) +
                (η₀ / 2) * Complex.normSq (g (π w)) +
                (Complex.normSq (g (π (T v₀))) / (η₀ / 2)) * Complex.normSq (φ w)) →
            (gs.map fun g ↦ 2 * Complex.re (star (g (π w)) * g (π (T w)))).sum ≤
              (gs.map fun g ↦ 2 * Complex.re (star (g (π w)) * g (TK (π w)))).sum +
              (η₀ / 2) * (gs.map fun g ↦ Complex.normSq (g (π w))).sum +
              (gs.map fun g ↦ Complex.normSq (g (π (T v₀))) / (η₀ / 2)).sum *
                Complex.normSq (φ w) := by
          intro gs
          induction gs with
          | nil => intro _; simp
          | cons g gs ihs =>
            intro hgs_pt
            have hg := hgs_pt g (List.mem_cons_self ..)
            have hgs := ihs (fun g' hg' ↦ hgs_pt g' (List.mem_cons_of_mem _ hg'))
            simp only [List.map_cons, List.sum_cons]
            linarith
        have hsum_le :
            (L₀.map fun g ↦ 2 * Complex.re (star (g (π w)) * g (π (T w)))).sum ≤
              (L₀.map fun g ↦ 2 * Complex.re (star (g (π w)) * g (TK (π w)))).sum +
              (η₀ / 2) * (L₀.map fun g ↦ Complex.normSq (g (π w))).sum +
              C₀ * Complex.normSq (φ w) := hlist_sum L₀ hpoint
        have hK_le := hlyap₀ (π w)
        change (L₀.map fun g ↦ 2 * Complex.re (star (g (π w)) * g (π (T w)))).sum ≤
          -(η₀ / 2) * (L₀.map fun g ↦ Complex.normSq (g (π w))).sum +
            C₀ * Complex.normSq (φ w)
        linarith
      have hns₀ : Complex.normSq (f₀ w) = M ^ 2 * Complex.normSq (φ w) := by
        simp only [f₀, LinearMap.smul_apply, smul_eq_mul, Complex.normSq_mul,
          Complex.normSq_ofReal]
        ring
      simp only [L, List.map_cons, List.sum_cons]
      have hC₀_le' : C₀ * Complex.normSq (φ w) ≤ η * Complex.normSq (f₀ w) := by
        rw [hns₀]
        nlinarith [Complex.normSq_nonneg (φ w)]
      have htail_nonneg :
          0 ≤ ((L₀.map fun g ↦ g.comp π).map fun f ↦ Complex.normSq (f w)).sum := by
        refine List.sum_nonneg ?_
        intro r hr
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
        exact Complex.normSq_nonneg _
      have hmin₁ : min η (η₀ / 2) ≤ η := min_le_left _ _
      have hmin₂ : min η (η₀ / 2) ≤ η₀ / 2 := min_le_right _ _
      have hA_nonneg : 0 ≤ Complex.normSq (f₀ w) := Complex.normSq_nonneg _
      nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- **Hurwitz exponential stability (`principalEigenvalue M < 0`)**:
when `principalEigenvalue M < 0`, there exist `C > 0` and `η > 0` such that
`‖NormedSpace.exp (t • M) *ᵥ v‖ ≤ C * Real.exp (-η * t) * ‖v‖` for all `0 ≤ t` and `v : V → ℝ`. -/
theorem exists_exp_smul_norm_le_of_principalEigenvalue_neg {M : Matrix V V ℝ}
    (hneg : principalEigenvalue M < 0) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ {t : ℝ}, 0 ≤ t → ∀ v : V → ℝ,
        ‖NormedSpace.exp (t • M) *ᵥ v‖ ≤ C * Real.exp (-η * t) * ‖v‖ := by
  let η : ℝ := (-principalEigenvalue M) / 2
  have hη : 0 < η := by
    have : 0 < -principalEigenvalue M := neg_pos.mpr hneg
    exact half_pos this
  let A : Matrix V V ℂ := M.map Complex.ofReal
  let W := EuclideanSpace ℂ V
  let toW : (V → ℂ) ≃ₗ[ℂ] W := (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm
  let T : Module.End ℂ W :=
    { toFun := fun w ↦ toW (A *ᵥ (toW.symm w))
      map_add' := fun w₁ w₂ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c w ↦ by simp [Matrix.mulVec_smul] }
  have hspec_T : ∀ μ ∈ spectrum ℂ T, μ.re ≤ -(2 * η) := by
    intro μ hμ
    have hμA : μ ∈ spectrum ℂ A := by
      rw [← Matrix.spectrum_toLin', ← AlgEquiv.spectrum_eq (LinearEquiv.conjAlgEquiv ℂ toW)]
      exact hμ
    have hle := re_le_principalEigenvalue_of_mem_spectrum hμA
    have h2η : 2 * η = -principalEigenvalue M := mul_div_cancel₀ _ two_ne_zero
    linarith
  obtain ⟨η', L, hη', hsep, hlyap⟩ :=
    exists_dual_lyapunov_functionals (Module.finrank ℂ W) rfl T (mul_pos two_pos hη) hspec_T
  let η₁ : ℝ := η' / 2
  have hη₁ : 0 < η₁ := half_pos hη'
  let Q : W → ℝ := fun w ↦ (L.map fun f ↦ Complex.normSq (f w)).sum
  have hQ_nonneg : ∀ w : W, 0 ≤ Q w := fun w ↦ List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨f, _, rfl⟩
    exact Complex.normSq_nonneg _
  have hQ_cont : Continuous Q :=
    continuous_list_sum L fun f _ ↦
      Complex.continuous_normSq.comp f.toContinuousLinearMap.continuous
  let c₂ : ℝ := (L.map fun f ↦ ‖f.toContinuousLinearMap‖ ^ 2).sum + 1
  have hc₂_pos : 0 < c₂ := by
    have : 0 ≤ (L.map fun f ↦ ‖f.toContinuousLinearMap‖ ^ 2).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨f, _, rfl⟩
        exact sq_nonneg _
    linarith
  have hQ_upper : ∀ w : W, Q w ≤ c₂ * ‖w‖ ^ 2 := by
    intro w
    have hsum : ∀ fs : List (W →ₗ[ℂ] ℂ),
        (fs.map fun f ↦ Complex.normSq (f w)).sum ≤
          (fs.map fun f ↦ ‖f.toContinuousLinearMap‖ ^ 2).sum * ‖w‖ ^ 2 := by
      intro fs
      induction fs with
      | nil => simp
      | cons f fs ihs =>
        have hf : Complex.normSq (f w) ≤ ‖f.toContinuousLinearMap‖ ^ 2 * ‖w‖ ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          have hop : ‖f.toContinuousLinearMap w‖ ≤ ‖f.toContinuousLinearMap‖ * ‖w‖ :=
            f.toContinuousLinearMap.le_opNorm w
          have h1 : 0 ≤ ‖f.toContinuousLinearMap‖ * ‖w‖ := by positivity
          calc ‖f.toContinuousLinearMap w‖ ^ 2
            _ ≤ (‖f.toContinuousLinearMap‖ * ‖w‖) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg h1]; exact hop)
            _ = ‖f.toContinuousLinearMap‖ ^ 2 * ‖w‖ ^ 2 := by ring
        simp only [List.map_cons, List.sum_cons]
        linarith [hf, ihs]
    change (L.map fun f ↦ Complex.normSq (f w)).sum ≤
      ((L.map fun f ↦ ‖f.toContinuousLinearMap‖ ^ 2).sum + 1) * ‖w‖ ^ 2
    have hL := hsum L
    nlinarith [sq_nonneg ‖w‖]
  have hQ_lower : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ w : W, c₁ * ‖w‖ ^ 2 ≤ Q w := by
    by_cases hnt : Nontrivial W
    · have hsphere_ne : (Metric.sphere (0 : W) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hsphere_comp : IsCompact (Metric.sphere (0 : W) 1) :=
        isCompact_sphere (0 : W) 1
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne hQ_cont.continuousOn
      have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_mem
      have hQw₀_pos : 0 < Q w₀ := by
        refine lt_of_le_of_ne (hQ_nonneg w₀) (Ne.symm ?_)
        intro hzero
        have hall : ∀ f ∈ L, f w₀ = 0 := by
          intro f hf
          have hmem : Complex.normSq (f w₀) ∈ L.map (fun g ↦ Complex.normSq (g w₀)) :=
            List.mem_map_of_mem hf
          have hle_sum : ∀ l : List ℝ, (∀ r ∈ l, 0 ≤ r) → ∀ a ∈ l, a ≤ l.sum := by
            intro l
            induction l with
            | nil => intro _ a ha; cases ha
            | cons x xs ihs =>
              intro hnn a ha
              simp only [List.sum_cons]
              rcases List.mem_cons.mp ha with rfl | hxs
              · have hxs_nn : 0 ≤ xs.sum :=
                  List.sum_nonneg fun r hr ↦ hnn r (List.mem_cons_of_mem _ hr)
                linarith
              · have hx_nn : 0 ≤ x := hnn x (List.mem_cons_self ..)
                have hle_xs := ihs (fun r hr ↦ hnn r (List.mem_cons_of_mem _ hr)) a hxs
                linarith
          have hle : Complex.normSq (f w₀) ≤ Q w₀ :=
            hle_sum (L.map fun g ↦ Complex.normSq (g w₀))
              (fun r hr ↦ by
                rcases List.mem_map.mp hr with ⟨g, _, rfl⟩
                exact Complex.normSq_nonneg _)
              _ hmem
          exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))
        have hw₀_zero := hsep w₀ hall
        simp [hw₀_zero] at hw₀_norm
      refine ⟨Q w₀, hQw₀_pos, fun w ↦ ?_⟩
      by_cases hw : w = 0
      · subst hw; simp [Q]
      · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : W := (‖w‖⁻¹ : ℂ) • w
        have hu_mem : u ∈ Metric.sphere (0 : W) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hQu : Q u = (‖w‖ ^ 2)⁻¹ * Q w := by
          simp only [Q, u]
          have hmap : (L.map fun f ↦ Complex.normSq (f ((‖w‖⁻¹ : ℂ) • w))) =
              L.map fun f ↦ (‖w‖ ^ 2)⁻¹ * Complex.normSq (f w) := by
            congr 1
            ext f
            simp only [map_smul, smul_eq_mul, Complex.normSq_mul,
              Complex.normSq_inv, Complex.normSq_ofReal]
            ring
          rw [hmap, List.sum_map_mul_left]
        have hle : Q w₀ ≤ Q u := hw₀_min hu_mem
        rw [hQu] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w‖)
        rw [mul_inv_cancel_left₀ (sq_pos_of_pos hnorm_pos).ne'] at hmul
        linarith
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
      have : w = 0 := Subsingleton.elim w 0
      subst this
      simp [Q]
  obtain ⟨c₁, hc₁_pos, hQ_lower⟩ := hQ_lower
  let C : ℝ := Real.sqrt (c₂ / c₁) * Real.sqrt (Fintype.card V : ℝ) + 1
  refine ⟨C, η₁, by positivity, hη₁, ?_⟩
  intro t ht v
  let entryCLM : V → V → (Matrix V V ℝ →L[ℝ] ℝ) := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun X : Matrix V V ℝ ↦ X i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let z : ℝ → W := fun s ↦ toW (fun i ↦ ((NormedSpace.exp (s • M) *ᵥ v) i : ℂ))
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (T (z s)) s := by
    intro s
    have hexp_deriv : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M))
        (M * NormedSpace.exp (s • M)) s := by
      have hcommM : Commute (NormedSpace.exp (s • M)) M :=
        ((Commute.refl M).smul_left s).exp_left
      exact (hasDerivAt_exp_smul_const M s).congr_deriv hcommM.eq
    have hcoord : ∀ i : V,
        HasDerivAt (fun τ : ℝ ↦ ((NormedSpace.exp (τ • M) *ᵥ v) i : ℂ))
          ((A *ᵥ (toW.symm (z s))) i) s := by
      intro i
      have hreal : HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp (τ • M) *ᵥ v) i)
          (((M * NormedSpace.exp (s • M)) *ᵥ v) i) s := by
        have hsum := HasDerivAt.sum (u := (Finset.univ : Finset V))
          (A := fun (j : V) (τ : ℝ) ↦ entryCLM i j (NormedSpace.exp (τ • M)) * v j)
          (A' := fun (j : V) ↦ entryCLM i j (M * NormedSpace.exp (s • M)) * v j)
          fun (j : V) _ ↦ ((entryCLM i j).hasFDerivAt.comp_hasDerivAt s hexp_deriv).mul_const (v j)
        exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change entryCLM i j (NormedSpace.exp (τ • M)) * v j = NormedSpace.exp (τ • M) i j * v j
          rfl)
      have hcx : HasDerivAt (fun τ : ℝ ↦ ((NormedSpace.exp (τ • M) *ᵥ v) i : ℂ))
          ((((M * NormedSpace.exp (s • M)) *ᵥ v) i : ℝ) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
      convert hcx using 1
      have hsymm : toW.symm (z s) = fun j : V ↦ ((NormedSpace.exp (s • M) *ᵥ v) j : ℂ) :=
        (WithLp.linearEquiv 2 ℂ (V → ℂ)).apply_symm_apply _
      rw [hsymm]
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hpi : HasDerivAt (fun τ : ℝ ↦ fun i : V ↦ ((NormedSpace.exp (τ • M) *ᵥ v) i : ℂ))
        (A *ᵥ (toW.symm (z s))) s := hasDerivAt_pi.mpr hcoord
    let toWCLM : (V → ℂ) →L[ℝ] W :=
      toW.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    exact toWCLM.hasFDerivAt.comp_hasDerivAt s hpi
  have hQ_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Q (z τ))
        ((L.map fun f ↦ 2 * Complex.re (star (f (z s)) * f (T (z s)))).sum) s := by
    intro s
    have hterms : ∀ f : W →ₗ[ℂ] ℂ,
        HasDerivAt (fun τ : ℝ ↦ Complex.normSq (f (z τ)))
          (2 * Complex.re (star (f (z s)) * f (T (z s)))) s := by
      intro f
      have hf_deriv : HasDerivAt (fun τ : ℝ ↦ f (z τ)) (f (T (z s))) s :=
        (f.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hz_deriv s)
      have hre_d : HasDerivAt (fun τ : ℝ ↦ (f (z τ)).re) (f (T (z s))).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_deriv
      have him_d : HasDerivAt (fun τ : ℝ ↦ (f (z τ)).im) (f (T (z s))).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_deriv
      have hns_eq : (fun τ : ℝ ↦ Complex.normSq (f (z τ))) =
          fun τ ↦ (f (z τ)).re * (f (z τ)).re + (f (z τ)).im * (f (z τ)).im := by
        ext τ; simp [Complex.normSq_apply]
      rw [hns_eq]
      convert (hre_d.mul hre_d).add (him_d.mul him_d) using 1
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hlist : ∀ fs : List (W →ₗ[ℂ] ℂ),
        HasDerivAt (fun τ : ℝ ↦ (fs.map fun f ↦ Complex.normSq (f (z τ))).sum)
          ((fs.map fun f ↦ 2 * Complex.re (star (f (z s)) * f (T (z s)))).sum) s := by
      intro fs
      induction fs with
      | nil => simpa using hasDerivAt_const s (0 : ℝ)
      | cons f fs ihs =>
        simp only [List.map_cons, List.sum_cons]
        exact (hterms f).add ihs
    exact hlist L
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * η₁ * s) * Q (z s)
  have hΦ_deriv : ∀ s : ℝ, deriv Φ s ≤ 0 := by
    intro s
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * η₁ * τ))
        (Real.exp (2 * η₁ * s) * (2 * η₁)) s :=
      ((hasDerivAt_id s).const_mul (2 * η₁)).exp.congr_deriv (by simp [mul_comm])
    have hd := hexp_d.mul (hQ_deriv s)
    have hΦ_eq : Φ = (fun τ ↦ Real.exp (2 * η₁ * τ)) * fun τ ↦ Q (z τ) := rfl
    rw [hΦ_eq, hd.deriv]
    have hlyap_s : (L.map fun f ↦ 2 * Complex.re (star (f (z s)) * f (T (z s)))).sum ≤
        -(2 * η₁) * Q (z s) := by
      have h2η₁ : 2 * η₁ = η' := by
        dsimp only [η₁]
        exact mul_div_cancel₀ η' two_ne_zero
      rw [h2η₁]
      exact hlyap (z s)
    have hexp_pos : 0 < Real.exp (2 * η₁ * s) := Real.exp_pos _
    nlinarith [hQ_nonneg (z s)]
  have hΦ_diff : Differentiable ℝ Φ := by
    intro s
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * η₁ * τ))
        (Real.exp (2 * η₁ * s) * (2 * η₁)) s :=
      ((hasDerivAt_id s).const_mul (2 * η₁)).exp.congr_deriv (by simp [mul_comm])
    exact (hexp_d.mul (hQ_deriv s)).differentiableAt
  have hΦ_le : Φ t ≤ Φ 0 :=
    antitoneOn_of_deriv_nonpos convex_univ
      (fun s _ ↦ (hΦ_diff s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hΦ_diff s).differentiableWithinAt)
      (fun s _ ↦ hΦ_deriv s) (Set.mem_univ 0) (Set.mem_univ t) ht
  have hQt_le : Q (z t) ≤ Real.exp (-2 * η₁ * t) * Q (z 0) := by
    simp only [Φ, mul_zero, Real.exp_zero, one_mul] at hΦ_le
    have hmul := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_nonneg (-2 * η₁ * t))
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hexp0 : Real.exp (-2 * η₁ * t + 2 * η₁ * t) = 1 := by
      convert Real.exp_zero using 2; ring
    rw [hexp0, one_mul] at hmul
    exact hmul
  have hz0_norm : ‖z 0‖ ≤ Real.sqrt (Fintype.card V : ℝ) * ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : V, ‖z 0 i‖ ^ 2 ≤ (Fintype.card V : ℝ) * ‖v‖ ^ 2 := by
      calc ∑ i : V, ‖z 0 i‖ ^ 2
        _ = ∑ i : V, ‖v i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : z 0 i = (v i : ℂ) := by
            change ((NormedSpace.exp ((0 : ℝ) • M) *ᵥ v) i : ℂ) = (v i : ℂ)
            simp [NormedSpace.exp_zero]
          rw [hi, Complex.norm_real]
        _ ≤ ∑ _i : V, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
            exact norm_le_pi_norm v i)
        _ = (Fintype.card V : ℝ) * ‖v‖ ^ 2 := by simp
    calc Real.sqrt (∑ i : V, ‖z 0 i‖ ^ 2)
      _ ≤ Real.sqrt ((Fintype.card V : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (Fintype.card V : ℝ) * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg v)]
  have hzt_norm : ‖z t‖ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-η₁ * t) * ‖z 0‖ := by
    have hsq : ‖z t‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * Real.exp (-η₁ * t) * ‖z 0‖) ^ 2 := by
      have h1 : c₁ * ‖z t‖ ^ 2 ≤ c₂ * Real.exp (-2 * η₁ * t) * ‖z 0‖ ^ 2 := by
        calc c₁ * ‖z t‖ ^ 2
          _ ≤ Q (z t) := hQ_lower (z t)
          _ ≤ Real.exp (-2 * η₁ * t) * Q (z 0) := hQt_le
          _ ≤ Real.exp (-2 * η₁ * t) * (c₂ * ‖z 0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hQ_upper (z 0)) (Real.exp_nonneg _)
          _ = c₂ * Real.exp (-2 * η₁ * t) * ‖z 0‖ ^ 2 := by ring
      have h2 : ‖z t‖ ^ 2 ≤ (c₂ / c₁) * Real.exp (-2 * η₁ * t) * ‖z 0‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁_pos]
        linarith
      calc ‖z t‖ ^ 2
        _ ≤ (c₂ / c₁) * Real.exp (-2 * η₁ * t) * ‖z 0‖ ^ 2 := h2
        _ = Real.sqrt (c₂ / c₁) ^ 2 * (Real.exp (-η₁ * t)) ^ 2 * ‖z 0‖ ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hc₂_pos.le hc₁_pos.le), ← Real.exp_nat_mul]
          have h2η : (2 : ℕ) * (-η₁ * t) = -2 * η₁ * t := by
            push_cast
            ring
          rw [h2η]
        _ = (Real.sqrt (c₂ / c₁) * Real.exp (-η₁ * t) * ‖z 0‖) ^ 2 := by ring
    nlinarith [norm_nonneg (z t),
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg (c₂ / c₁)) (Real.exp_nonneg (-η₁ * t)))
        (norm_nonneg (z 0))]
  have hpi_le : ‖NormedSpace.exp (t • M) *ᵥ v‖ ≤ ‖z t‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hcoord : ‖(NormedSpace.exp (t • M) *ᵥ v) i‖ = ‖z t i‖ := by
      have hi : z t i = ((NormedSpace.exp (t • M) *ᵥ v) i : ℂ) := rfl
      rw [hi, Complex.norm_real]
    rw [hcoord]
    exact PiLp.norm_apply_le (z t) i
  calc ‖NormedSpace.exp (t • M) *ᵥ v‖
    _ ≤ ‖z t‖ := hpi_le
    _ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-η₁ * t) * ‖z 0‖ := hzt_norm
    _ ≤ Real.sqrt (c₂ / c₁) * Real.exp (-η₁ * t) * (Real.sqrt (Fintype.card V : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hz0_norm (by positivity)
    _ ≤ C * Real.exp (-η₁ * t) * ‖v‖ := by
      have hC_ge : Real.sqrt (c₂ / c₁) * Real.sqrt (Fintype.card V : ℝ) ≤ C := by
        simp [C]
      have hfactor : 0 ≤ Real.exp (-η₁ * t) * ‖v‖ := by positivity
      calc Real.sqrt (c₂ / c₁) * Real.exp (-η₁ * t) * (Real.sqrt (Fintype.card V : ℝ) * ‖v‖)
        _ = (Real.sqrt (c₂ / c₁) * Real.sqrt (Fintype.card V : ℝ)) *
              (Real.exp (-η₁ * t) * ‖v‖) := by ring
        _ ≤ C * (Real.exp (-η₁ * t) * ‖v‖) := mul_le_mul_of_nonneg_right hC_ge hfactor
        _ = C * Real.exp (-η₁ * t) * ‖v‖ := by ring

/-- **Linear instability (`0 < principalEigenvalue M`)**:
when `0 < principalEigenvalue M` on a nonempty finite vertex set, there exists a real initial
vector `v₀ ≠ 0` whose linearized trajectory `t ↦ NormedSpace.exp (t • M) *ᵥ v₀` grows without
bound as `t → ∞`. -/
theorem exists_linear_orbit_unbounded_of_principalEigenvalue_pos [Nonempty V]
    {M : Matrix V V ℝ} (hpos : 0 < principalEigenvalue M) :
    ∃ v₀ : V → ℝ, v₀ ≠ 0 ∧
      ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ ‖NormedSpace.exp (t • M) *ᵥ v₀‖ := by
  obtain ⟨μ, φ, hφ_ne, heig, hre⟩ := exists_eigenvector_principalEigenvalue M
  let A : Matrix V V ℂ := M.map Complex.ofReal
  let entryCLMC : V → V → (Matrix V V ℂ →L[ℝ] ℂ) := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun X : Matrix V V ℂ ↦ X i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hexp_eig : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • A) *ᵥ φ = Complex.exp (μ * t) • φ := by
    intro t
    have hdiff : ∀ s : ℝ,
        HasDerivAt
          (fun τ : ℝ ↦ Complex.exp (-μ * τ) • (NormedSpace.exp ((τ : ℂ) • A) *ᵥ φ)) 0 s := by
      intro s
      have h1 : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((τ : ℂ) • A))
          ((A * NormedSpace.exp ((s : ℂ) • A))) s := by
        have hofReal : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
        have hcx := (hasDerivAt_exp_smul_const A (s : ℂ)).scomp s hofReal
        have hcommA : Commute (NormedSpace.exp ((s : ℂ) • A)) A :=
          ((Commute.refl A).smul_left (s : ℂ)).exp_left
        refine hcx.congr_deriv ?_
        rw [one_smul]
        exact hcommA.eq
      have h2 : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((τ : ℂ) • A) *ᵥ φ)
          ((A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ φ) s := by
        rw [hasDerivAt_pi]
        intro i
        have hsum := HasDerivAt.sum (u := (Finset.univ : Finset V))
          (A := fun (j : V) (τ : ℝ) ↦ entryCLMC i j (NormedSpace.exp ((τ : ℂ) • A)) * φ j)
          (A' := fun (j : V) ↦ entryCLMC i j (A * NormedSpace.exp ((s : ℂ) • A)) * φ j)
          fun (j : V) _ ↦ ((entryCLMC i j).hasFDerivAt.comp_hasDerivAt s h1).mul_const (φ j)
        exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change entryCLMC i j (NormedSpace.exp ((τ : ℂ) • A)) * φ j =
            NormedSpace.exp ((τ : ℂ) • A) i j * φ j
          rfl)
      have hcomm : (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ φ =
          μ • (NormedSpace.exp ((s : ℂ) • A) *ᵥ φ) := by
        have hexp_comm : Commute A (NormedSpace.exp ((s : ℂ) • A)) :=
          ((Commute.refl A).smul_right (s : ℂ)).exp_right
        calc (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ φ
          _ = (NormedSpace.exp ((s : ℂ) • A) * A) *ᵥ φ := by rw [hexp_comm.eq]
          _ = NormedSpace.exp ((s : ℂ) • A) *ᵥ (A *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = NormedSpace.exp ((s : ℂ) • A) *ᵥ (μ • φ) := by rw [heig]
          _ = μ • (NormedSpace.exp ((s : ℂ) • A) *ᵥ φ) := Matrix.mulVec_smul _ _ _
      have h3 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-μ * τ))
          ((-μ) * Complex.exp (-μ * s)) s := by
        have hofReal : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
        have hlin : HasDerivAt (fun τ : ℝ ↦ (-μ) * (τ : ℂ)) ((-μ) * (1 : ℂ)) s :=
          hofReal.const_mul (-μ)
        have hcomp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-μ * (τ : ℂ)))
            (Complex.exp (-μ * (s : ℂ)) * ((-μ) * (1 : ℂ))) s :=
          (Complex.hasDerivAt_exp (-μ * (s : ℂ))).comp s hlin
        convert hcomp using 1
        ring
      convert h3.smul h2 using 1
      rw [hcomm]
      simp only [smul_smul, ← add_smul]
      have hcoef : Complex.exp (-μ * s) * μ + (-μ) * Complex.exp (-μ * s) = 0 := by ring
      rw [hcoef, zero_smul]
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hdiff s).differentiableAt) (fun s ↦ (hdiff s).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec, one_smul] at hconst
    calc NormedSpace.exp ((t : ℂ) • A) *ᵥ φ
      _ = Complex.exp (μ * t) • (Complex.exp (-μ * t) • (NormedSpace.exp ((t : ℂ) • A) *ᵥ φ)) := by
        rw [smul_smul, ← Complex.exp_add]
        have : μ * t + -μ * t = 0 := by ring
        rw [this, Complex.exp_zero, one_smul]
      _ = Complex.exp (μ * t) • φ := by rw [hconst]
  have hexp_map : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • A) =
      (NormedSpace.exp (t • M)).map Complex.ofReal := by
    intro t
    let hhom : (Matrix V V ℝ) →+* (Matrix V V ℂ) :=
      RingHom.mapMatrix Complex.ofRealHom
    have hcont : Continuous hhom :=
      continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
    have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) hhom hcont (t • M)
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix V V ℝ)).symm ▸ edist_lt_top _ _)
    have harg : hhom (t • M) = (t : ℂ) • A := by
      ext i j
      simp [hhom, A, Complex.ofReal_mul]
    rw [harg] at h
    exact h.symm
  let φ_re : V → ℝ := fun i ↦ (φ i).re
  let φ_im : V → ℝ := fun i ↦ (φ i).im
  have hsplit_vec : ∀ (t : ℝ) (i : V),
      ((Complex.exp (μ * t) * φ i).re) = (NormedSpace.exp (t • M) *ᵥ φ_re) i ∧
      ((Complex.exp (μ * t) * φ i).im) = (NormedSpace.exp (t • M) *ᵥ φ_im) i := by
    intro t i
    have hi := congr_fun (hexp_eig t) i
    rw [hexp_map t] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
    constructor
    · have h1 := congr_arg Complex.re hi
      simpa [φ_re, Matrix.mulVec, dotProduct] using h1.symm
    · have h1 := congr_arg Complex.im hi
      simpa [φ_im, Matrix.mulVec, dotProduct] using h1.symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ_ne
  have hnot_both_bdd :
      ¬((∃ M₁ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • M) *ᵥ φ_re‖ ≤ M₁) ∧
        (∃ M₂ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • M) *ᵥ φ_im‖ ≤ M₂)) := by
    rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    have hφ_pos : 0 < ‖φ i₀‖ := norm_pos_iff.mpr hi₀
    let K : ℝ := (|M₁| + |M₂| + 1) / ‖φ i₀‖
    have hK_pos : 0 < K := by positivity
    let t : ℝ := max 0 ((Real.log K + 1) / principalEigenvalue M)
    have ht_nonneg : 0 ≤ t := le_max_left 0 _
    have ht_ge : (Real.log K + 1) / principalEigenvalue M ≤ t := le_max_right 0 _
    have hprod_ge : Real.log K + 1 ≤ principalEigenvalue M * t := by
      have h1 := mul_le_mul_of_nonneg_left ht_ge hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at h1
    have hexp_gt : K < Real.exp (principalEigenvalue M * t) := by
      calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
        _ < Real.exp (Real.log K + 1) := Real.exp_lt_exp.mpr (by linarith)
        _ ≤ Real.exp (principalEigenvalue M * t) := Real.exp_le_exp.mpr hprod_ge
    have hnorm_prod :
        ‖Complex.exp (μ * t) * φ i₀‖ = Real.exp (principalEigenvalue M * t) * ‖φ i₀‖ := by
      rw [norm_mul, Complex.norm_exp]
      simp [hre]
    have hre_le : |(NormedSpace.exp (t • M) *ᵥ φ_re) i₀| ≤ M₁ :=
      le_trans (norm_le_pi_norm (NormedSpace.exp (t • M) *ᵥ φ_re) i₀) (hM₁ t ht_nonneg)
    have him_le : |(NormedSpace.exp (t • M) *ᵥ φ_im) i₀| ≤ M₂ :=
      le_trans (norm_le_pi_norm (NormedSpace.exp (t • M) *ᵥ φ_im) i₀) (hM₂ t ht_nonneg)
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.exp (μ * t) * φ i₀)
    rw [(hsplit_vec t i₀).1, (hsplit_vec t i₀).2, hnorm_prod] at htri
    have hbound : Real.exp (principalEigenvalue M * t) * ‖φ i₀‖ ≤ |M₁| + |M₂| := by
      linarith [le_abs_self M₁, le_abs_self M₂]
    have hcontra : |M₁| + |M₂| + 1 < Real.exp (principalEigenvalue M * t) * ‖φ i₀‖ := by
      have hmul := mul_lt_mul_of_pos_right hexp_gt hφ_pos
      have hK_eq : K * ‖φ i₀‖ = |M₁| + |M₂| + 1 := div_mul_cancel₀ _ hφ_pos.ne'
      rwa [hK_eq] at hmul
    linarith
  by_cases hre_bdd : ∃ M₁ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • M) *ᵥ φ_re‖ ≤ M₁
  · have him_unbdd : ¬∃ M₂ : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • M) *ᵥ φ_im‖ ≤ M₂ :=
      fun him_bdd ↦ hnot_both_bdd ⟨hre_bdd, him_bdd⟩
    have him_ne : φ_im ≠ 0 := by
      intro him_zero
      exact him_unbdd ⟨0, fun t _ ↦ by simp [him_zero]⟩
    refine ⟨φ_im, him_ne, fun B ↦ ?_⟩
    push Not at him_unbdd
    obtain ⟨t, ht_nonneg, ht_gt⟩ := him_unbdd B
    exact ⟨t, ht_nonneg, ht_gt.le⟩
  · have hre_ne : φ_re ≠ 0 := by
      intro hre_zero
      exact hre_bdd ⟨0, fun t _ ↦ by simp [hre_zero]⟩
    refine ⟨φ_re, hre_ne, fun B ↦ ?_⟩
    push Not at hre_bdd
    obtain ⟨t, ht_nonneg, ht_gt⟩ := hre_bdd B
    exact ⟨t, ht_nonneg, ht_gt.le⟩

end HurwitzDecayAndInstability

end Papers.arxiv_2604_05423
