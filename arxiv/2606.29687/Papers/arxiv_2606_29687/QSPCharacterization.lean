module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29687.HaahFactorization
public import Papers.arxiv_2606_29687.SpectralPolynomials

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Forward QSP Polynomial Characterization, Steering Equivalence, and Forced Uniqueness

This module completes the QSP-to-polynomial correspondence and forced-polynomial uniqueness:

1. **Forward class-$L$ realization (`\label{sec:qsp}`)**: every equatorial Laurent product (and
   hence every depth-$p$ QAOA lifted propagator `liftedPropagator k γ β`) arises from an explicit
   class-$(2p + 1)$ $\mathrm{SU}(2)$ polynomial pair $(R, T)$ via
   $\varepsilon_k(\gamma, \beta) = 2 \|T(e^{ik})\|^2$.
2. **Simultaneous steering equivalence (`\label{sec:achiev-cond}`, `\label{eq:achiev-poly}`)**:
   existence of depth-$p$ QAOA angles zeroing every critical mode $k_\ell = (\ell + 1)\pi / (p+1)$
   is equivalent to existence of a class-$(2p + 1)$ pair $(R, T)$ with $T$ vanishing at all
   $p$ critical nodes $w_\ell = e^{i k_\ell}$.
3. **Forced uniqueness (`\label{sec:forced}`, `\label{eq:Tforced}`, `\label{eq:cval}`)**:
   antipalindromy and vanishing at the $p$ critical nodes force $T$ to be a scalar multiple of
   `targetT p`, and palindromic unitarity at $w = -1$ fixes $|T(-1)| = 1$ and constant coefficient
   modulus $1 / (2p + 2)$. We also verify the unit-circle bound
   $|\sin((p + 1)\theta)| \le (2p + 2)|\cos(\theta/2)|$.

## Main declarations

- `Papers.«arxiv-2606.29687».exists_isClassLPair_of_equatorialProd`: forward polynomial matrix
  representation of any equatorial product.
- `Papers.«arxiv-2606.29687».exists_isClassLPair_of_angles`: every depth-$p$ QAOA parameter tuple
  $(\gamma, \beta)$ induces a class-$(2p + 1)$ pair $(R, T)$ realizing $\varepsilon_k$.
- `Papers.«arxiv-2606.29687».simultaneousSteering_iff_exists_isClassLPair`: exact equivalence
  between simultaneous mode steering and class-$(2p + 1)$ polynomial interpolation.
- `Papers.«arxiv-2606.29687».eq_smul_targetT_of_vanish`,
  `Papers.«arxiv-2606.29687».eq_unit_smul_targetT_of_isClassLPair_vanish`: forced uniqueness of
  `targetT p` up to a unit-circle scalar.
- `Papers.«arxiv-2606.29687».norm_eval_targetT_mul_abs_cos`,
  `Papers.«arxiv-2606.29687».abs_sin_le_mul_abs_cos`: unit-circle trigonometric consistency.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:qsp}`, `\label{eq:classL}`: `exists_isClassLPair_of_equatorialProd`,
    `exists_isClassLPair_of_angles`.
  - `\label{sec:achiev-cond}`, `\label{eq:achiev-poly}`:
    `simultaneousSteering_iff_exists_isClassLPair`.
  - `\label{sec:forced}`, `\label{eq:Tforced}`, `\label{eq:cval}`:
    `eq_smul_targetT_of_vanish`, `eq_unit_smul_targetT_of_isClassLPair_vanish`,
    `norm_eval_targetT_mul_abs_cos`, `abs_sin_le_mul_abs_cos`.

-/

public section

namespace Papers.arxiv_2606_29687

open Matrix Polynomial Complex
open scoped BigOperators ComplexConjugate

section ForwardQSPRealization

private lemma equatorialPolyFactor_unitary (φ : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    (equatorialPolyFactor φ w)ᴴ * equatorialPolyFactor φ w = 1 := by
  have hw_mul : star w * w = 1 := star_mul_self_of_norm_eq_one hw
  rw [equatorialPolyFactor_def, conjTranspose_add, conjTranspose_smul,
    conjTranspose_equatorialProj, conjTranspose_equatorialProjComp]
  calc
    (star w • equatorialProj φ + equatorialProjComp φ) *
        (w • equatorialProj φ + equatorialProjComp φ)
        = (star w * w) • (equatorialProj φ * equatorialProj φ) +
            star w • (equatorialProj φ * equatorialProjComp φ) +
            w • (equatorialProjComp φ * equatorialProj φ) +
            (equatorialProjComp φ * equatorialProjComp φ) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm (star w) w]
            abel
    _ = equatorialProj φ + equatorialProjComp φ := by
            rw [equatorialProj_mul_self, equatorialProj_mul_comp, equatorialProjComp_mul_proj,
              equatorialProjComp_mul_self, hw_mul, smul_zero, smul_zero, add_zero, add_zero,
              one_smul]
    _ = 1 := equatorialProj_add_comp φ

private lemma equatorialPolyFactor_det (φ : ℝ) (w : ℂ) :
    (equatorialPolyFactor φ w).det = w := by
  have hexp : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ↑φ + -Complex.I * ↑φ = 0 by ring, Complex.exp_zero]
  rw [equatorialPolyFactor_def, equatorialProj_def, equatorialProjComp_def,
    Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mat2_00, mat2_01, mat2_10, mat2_11]
  calc
    (w * ((1 / 2 : ℂ) * 1) + (1 / 2 : ℂ) * 1) * (w * ((1 / 2 : ℂ) * 1) + (1 / 2 : ℂ) * 1) -
        (w * ((1 / 2 : ℂ) * Complex.exp (Complex.I * ↑φ)) +
          (1 / 2 : ℂ) * -Complex.exp (Complex.I * ↑φ)) *
        (w * ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ↑φ)) +
          (1 / 2 : ℂ) * -Complex.exp (-Complex.I * ↑φ))
        = (1 / 4 : ℂ) * (w + 1) ^ 2 -
            (1 / 4 : ℂ) * (w - 1) ^ 2 *
              (Complex.exp (Complex.I * ↑φ) * Complex.exp (-Complex.I * ↑φ)) := by ring
    _ = (1 / 4 : ℂ) * (w + 1) ^ 2 - (1 / 4 : ℂ) * (w - 1) ^ 2 * 1 := by rw [hexp]
    _ = w := by ring

private lemma pauli_zHat_mul_equatorialPolyFactor_mul (φ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    TauCeti.pauli zHat * equatorialPolyFactor φ w * TauCeti.pauli zHat =
      w • equatorialPolyFactor φ w⁻¹ := by
  rw [equatorialPolyFactor_def, equatorialPolyFactor_def]
  calc
    TauCeti.pauli zHat * (w • equatorialProj φ + equatorialProjComp φ) * TauCeti.pauli zHat
        = w • (TauCeti.pauli zHat * equatorialProj φ * TauCeti.pauli zHat) +
            TauCeti.pauli zHat * equatorialProjComp φ * TauCeti.pauli zHat := by
            simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = w • equatorialProjComp φ + equatorialProj φ := by
          rw [pauli_zHat_mul_equatorialProj_mul, pauli_zHat_mul_equatorialProjComp_mul]
    _ = w • (w⁻¹ • equatorialProj φ + equatorialProjComp φ) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hw, one_smul, add_comm]

private lemma base_torusExp_isClassLPair (θ₀ : ℝ) :
    ∃ R T : ℂ[X], IsClassLPair 0 R T ∧
      ∀ w : ℂ, classLMatrix 0 R T w =
        (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
  let R : ℂ[X] := C (Complex.exp ((θ₀ : ℂ) * Complex.I))
  have hR_pal : R.IsSignReciprocal 0 1 :=
    isSignReciprocal_of_cofinite_eval_inv (by simp [R]) ∅ fun _ _ _ ↦ by simp [R]
  have hT_anti : (0 : ℂ[X]).IsSignReciprocal 0 (-1) := isSignReciprocal_zero 0 (-1)
  have h_unit : ∀ w : ℂ, ‖w‖ = 1 → ‖R.eval w‖ ^ 2 + ‖(0 : ℂ[X]).eval w‖ ^ 2 = 1 := fun w _ ↦ by
    simp [R, Complex.norm_exp_ofReal_mul_I]
  have hconjR : R.conjReverse 0 = C (Complex.exp (-((θ₀ : ℂ) * Complex.I))) := by
    ext k
    rcases k with _ | k
    · simp only [coeff_conjReverse, Nat.zero_le, ↓reduceIte, Nat.sub_zero, R, coeff_C]
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    · simp [coeff_conjReverse]
  have hconjT : (0 : ℂ[X]).conjReverse 0 = 0 := by
    ext k; rcases k with _ | k <;> simp
  refine ⟨R, 0, ⟨hR_pal, hT_anti, h_unit⟩, fun w ↦ ?_⟩
  rw [classLMatrix_def, TauCeti.SU2.coe_torusExp, hconjR, hconjT]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [R]

private noncomputable def mulEqFactorEntry (φ : ℝ) (L : ℕ) (R T : ℂ[X]) (i j : Fin 2) :
    ℂ[X] :=
  (X * C (equatorialProj φ i 0) + C (equatorialProjComp φ i 0)) * classLPolyMatrix L R T 0 j +
    (X * C (equatorialProj φ i 1) + C (equatorialProjComp φ i 1)) * classLPolyMatrix L R T 1 j

private lemma mulEqFactorEntry_eval (φ : ℝ) (L : ℕ) (R T : ℂ[X]) (i j : Fin 2) (w : ℂ) :
    (mulEqFactorEntry φ L R T i j).eval w =
      (equatorialPolyFactor φ w * classLMatrix L R T w) i j := by
  have hG : ∀ k : Fin 2, (classLPolyMatrix L R T k j).eval w = classLMatrix L R T w k j := by
    intro k; fin_cases k <;> fin_cases j <;> simp
  simp only [mulEqFactorEntry, eval_add, eval_mul, eval_X, eval_C, hG 0, hG 1]
  rw [equatorialPolyFactor_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma mulEqFactorEntry_natDegree_le {φ : ℝ} {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) (i j : Fin 2) :
    (mulEqFactorEntry φ L R T i j).natDegree ≤ L + 1 := by
  have hG_deg : ∀ k : Fin 2, (classLPolyMatrix L R T k j).natDegree ≤ L := by
    intro k; fin_cases k <;> fin_cases j
    · simp [hRT.palindromic_R.natDegree_le]
    · simp [natDegree_conjReverse_le]
    · simp [hRT.antipalindromic_T.natDegree_le]
    · simp [natDegree_conjReverse_le]
  have hdeg_lin : ∀ a b : ℂ, (X * C a + C b).natDegree ≤ 1 := fun a b ↦
    le_trans (natDegree_add_le _ _) (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  rw [mulEqFactorEntry]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · exact natDegree_mul_le.trans ((add_le_add (hdeg_lin _ _) (hG_deg 0)).trans_eq (add_comm 1 L))
  · exact natDegree_mul_le.trans ((add_le_add (hdeg_lin _ _) (hG_deg 1)).trans_eq (add_comm 1 L))

private lemma step_equatorialPolyFactor_isClassLPair (φ : ℝ) {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) :
    ∃ R' T' : ℂ[X], IsClassLPair (L + 1) R' T' ∧
      ∀ w : ℂ, classLMatrix (L + 1) R' T' w = equatorialPolyFactor φ w * classLMatrix L R T w := by
  let M' : Matrix (Fin 2) (Fin 2) ℂ[X] := fun i j ↦ mulEqFactorEntry φ L R T i j
  let Meval (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ (M' i j).eval w
  have hM'_deg : ∀ i j : Fin 2, (M' i j).natDegree ≤ L + 1 :=
    fun i j ↦ mulEqFactorEntry_natDegree_le hRT i j
  have hMeval : ∀ w : ℂ, Meval w = equatorialPolyFactor φ w * classLMatrix L R T w := fun w ↦ by
    ext i j; exact mulEqFactorEntry_eval φ L R T i j w
  have hMeval_unitary : ∀ w : ℂ, ‖w‖ = 1 → (Meval w)ᴴ * Meval w = 1 := fun w hw ↦ by
    rw [hMeval w, conjTranspose_mul]
    calc
      (classLMatrix L R T w)ᴴ * (equatorialPolyFactor φ w)ᴴ *
          (equatorialPolyFactor φ w * classLMatrix L R T w)
          = (classLMatrix L R T w)ᴴ *
              ((equatorialPolyFactor φ w)ᴴ * equatorialPolyFactor φ w) *
              classLMatrix L R T w := by simp only [mul_assoc]
      _ = 1 := by
            rw [equatorialPolyFactor_unitary φ hw, Matrix.mul_one, classLMatrix_unitary hRT hw]
  have hMeval_det : ∀ w : ℂ, (Meval w).det = w ^ (L + 1) := fun w ↦ by
    rw [hMeval w, Matrix.det_mul, equatorialPolyFactor_det, classLMatrix_det hRT w, pow_succ']
  have hMeval_conj : ∀ w : ℂ, w ≠ 0 →
      TauCeti.pauli zHat * Meval w * TauCeti.pauli zHat = w ^ (L + 1) • Meval w⁻¹ := fun w hw ↦ by
    rw [hMeval w, hMeval w⁻¹]
    calc
      TauCeti.pauli zHat * (equatorialPolyFactor φ w * classLMatrix L R T w) *
          TauCeti.pauli zHat
          = (TauCeti.pauli zHat * equatorialPolyFactor φ w * TauCeti.pauli zHat) *
              (TauCeti.pauli zHat * classLMatrix L R T w * TauCeti.pauli zHat) :=
                pauli_zHat_conj_mul _ _
      _ = (w • equatorialPolyFactor φ w⁻¹) * (w ^ L • classLMatrix L R T w⁻¹) := by
            rw [pauli_zHat_mul_equatorialPolyFactor_mul φ hw,
              pauli_zHat_mul_classLMatrix_mul hRT hw]
      _ = w ^ (L + 1) • (equatorialPolyFactor φ w⁻¹ * classLMatrix L R T w⁻¹) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
  let R' : ℂ[X] := M' 0 0
  let T' : ℂ[X] := M' 1 0
  have hR'_pal : R'.IsSignReciprocal (L + 1) 1 := by
    refine isSignReciprocal_of_cofinite_eval_inv (hM'_deg 0 0) ∅ fun w _ hw ↦ ?_
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hMeval_conj w hw)
    rw [pauli_zHat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h00
    simpa [Meval, R', eq_comm] using h00
  have hT'_anti : T'.IsSignReciprocal (L + 1) (-1) := by
    refine isSignReciprocal_of_cofinite_eval_inv (hM'_deg 1 0) ∅ fun w _ hw ↦ ?_
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hMeval_conj w hw)
    rw [pauli_zHat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h10
    simpa [Meval, T', eq_comm] using h10
  have h_unit : ∀ w : ℂ, ‖w‖ = 1 → ‖R'.eval w‖ ^ 2 + ‖T'.eval w‖ ^ 2 = 1 := fun w hw ↦ by
    have hu00 := Matrix.ext_iff.mpr (hMeval_unitary w hw) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
      Matrix.one_apply_eq] at hu00
    dsimp only [Meval] at hu00
    have hnr : star (R'.eval w) * R'.eval w = (‖R'.eval w‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hnt : star (T'.eval w) * T'.eval w = (‖T'.eval w‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hsum : ((‖R'.eval w‖ ^ 2 + ‖T'.eval w‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; rw [← hnr, ← hnt]; exact hu00
    exact_mod_cast hsum
  have hRT' : IsClassLPair (L + 1) R' T' := ⟨hR'_pal, hT'_anti, h_unit⟩
  have hM'_11 : M' 1 1 = R'.conjReverse (L + 1) := by
    refine eq_of_eq_on_unit_circle fun w hw ↦ ?_
    have hconj := (eq_conj_of_unitary_fin2 (hMeval_unitary w hw) (w ^ (L + 1)) (hMeval_det w)).1
    rw [eval_conjReverse_of_norm_eq_one
      (fun _ hj ↦ coeff_gt_eq_zero_of_isSignReciprocal hR'_pal hj) hw]
    exact hconj
  have hM'_01 : M' 0 1 = -(T'.conjReverse (L + 1)) := by
    refine eq_of_eq_on_unit_circle fun w hw ↦ ?_
    have hconj := (eq_conj_of_unitary_fin2 (hMeval_unitary w hw) (w ^ (L + 1)) (hMeval_det w)).2
    rw [eval_neg, eval_conjReverse_of_norm_eq_one
      (fun _ hj ↦ coeff_gt_eq_zero_of_isSignReciprocal hT'_anti hj) hw]
    exact hconj
  have hMeval_eq : ∀ w : ℂ, classLMatrix (L + 1) R' T' w = Meval w := fun w ↦ by
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [classLMatrix_00]
    · dsimp only [Meval]; rw [classLMatrix_01, hM'_01, eval_neg]
    · rw [classLMatrix_10]
    · dsimp only [Meval]; rw [classLMatrix_11, hM'_11]
  exact ⟨R', T', hRT', fun w ↦ (hMeval_eq w).trans (hMeval w)⟩

/-- Forward matrix-polynomial realization of any equatorial product
$\big(\prod_{j=1}^L (z P_{\varphi_j} + z^{-1} Q_{\varphi_j})\big) D(\theta_0)$ as
$z^{-L} \mathcal{G}_L(R, T)(z^2)$ for a class-$L$ $\mathrm{SU}(2)$ pair $(R, T)$. -/
theorem exists_isClassLPair_of_equatorialProd (φ : List ℝ) (θ₀ : ℝ) :
    ∃ R T : ℂ[X], IsClassLPair φ.length R T ∧
      ∀ z : ℂ, z ≠ 0 →
        equatorialProd z φ * (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ) =
          z ^ (-(φ.length : ℤ)) • classLMatrix φ.length R T (z ^ 2) := by
  induction φ with
  | nil =>
      obtain ⟨R, T, hRT, hmat⟩ := base_torusExp_isClassLPair θ₀
      refine ⟨R, T, hRT, fun z _ ↦ ?_⟩
      simp [equatorialProd_nil, hmat]
  | cons φ₀ rest ih =>
      obtain ⟨R, T, hRT, hrec⟩ := ih
      obtain ⟨R', T', hRT', hstep⟩ := step_equatorialPolyFactor_isClassLPair φ₀ hRT
      refine ⟨R', T', hRT', fun z hz ↦ ?_⟩
      have hlen : (φ₀ :: rest).length = rest.length + 1 := List.length_cons
      rw [hlen, equatorialProd_cons, mul_assoc, hrec z hz, hstep (z ^ 2),
        equatorialPolyFactor_sq φ₀ hz]
      have hzinv : z ^ (-((rest.length + 1 : ℕ) : ℤ)) * z = z ^ (-(rest.length : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hz, _root_.zpow_neg_one, mul_assoc,
          inv_mul_cancel₀ hz, mul_one]
      calc
        equatorialLetter φ₀ z * (z ^ (-(rest.length : ℤ)) • classLMatrix rest.length R T (z ^ 2))
            = z ^ (-(rest.length : ℤ)) •
                (equatorialLetter φ₀ z * classLMatrix rest.length R T (z ^ 2)) := by
                rw [Matrix.mul_smul]
        _ = (z ^ (-((rest.length + 1 : ℕ) : ℤ)) * z) •
              (equatorialLetter φ₀ z * classLMatrix rest.length R T (z ^ 2)) := by rw [hzinv]
        _ = z ^ (-((rest.length + 1 : ℕ) : ℤ)) •
              ((z • equatorialLetter φ₀ z) * classLMatrix rest.length R T (z ^ 2)) := by
              rw [Matrix.smul_mul, smul_smul]

private noncomputable def phaseListOfQsp : ℝ → List ℝ → List ℝ
  | a, [] => [a]
  | a, ψ :: rest => a :: phaseListOfQsp (a + 2 * ψ) rest

private lemma equatorialPhase_eq (x : ℝ) : equatorialPhase x = x / 2 - Real.pi / 4 := rfl

private lemma qspPhaseList_succ_eq {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    qspPhaseList γ β =
      -(2 * β (Fin.last p) + Real.pi / 2) ::
        -(2 * γ (Fin.last p) + Real.pi / 2) ::
        qspPhaseList (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := rfl

private lemma phaseListOfQsp_head (a : ℝ) (ψs : List ℝ) :
    ∃ rest' : List ℝ, phaseListOfQsp a ψs = a :: rest' ∧
      (phaseListOfQsp a ψs).length = ψs.length + 1 ∧
      List.zipWith (fun x y ↦ equatorialPhase y - equatorialPhase x)
        (phaseListOfQsp a ψs) rest' = ψs := by
  induction ψs generalizing a with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons ψ rest ih =>
      obtain ⟨r', hr', hlen, hzip⟩ := ih (a + 2 * ψ)
      refine ⟨phaseListOfQsp (a + 2 * ψ) rest, rfl, by simp [phaseListOfQsp, hlen], ?_⟩
      rw [phaseListOfQsp]
      nth_rw 2 [hr']
      rw [List.zipWith_cons_cons, hzip]
      congr 1
      rw [equatorialPhase_eq, equatorialPhase_eq]
      ring

private lemma torusExp_nat_mul_pi (p : ℕ) :
    (TauCeti.SU2.torusExp ((p : ℝ) * Real.pi) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((-1 : ℂ) ^ p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hpi : (TauCeti.SU2.torusExp Real.pi : Matrix (Fin 2) (Fin 2) ℂ) =
      (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hp1 : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    have hp2 : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp [TauCeti.SU2.coe_torusExp, hp1, hp2]
  induction p with
  | zero =>
      rw [Nat.cast_zero, zero_mul, TauCeti.SU2.torusExp_zero, OneMemClass.coe_one, pow_zero,
        one_smul]
  | succ p ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, coe_torusExp_add, ih, hpi,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ', mul_comm (-1 : ℂ)]

private lemma qspPhaseList_length {p : ℕ} (γ β : Fin p → ℝ) :
    (qspPhaseList γ β).length = 2 * p := by
  induction p with
  | zero => rfl
  | succ p ih =>
      rw [qspPhaseList_succ_eq, List.length_cons, List.length_cons,
        ih (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)]
      omega

/-- **Forward QSP Class-$(2p + 1)$ Theorem**: every depth-$p$ QAOA parameter tuple
$(\gamma, \beta)$ produces a class-$(2p + 1)$ $\mathrm{SU}(2)$ polynomial pair $(R, T)$
representing the lifted propagator `liftedPropagator k γ β` and realizing
$\varepsilon_k(\gamma, \beta) = 2 \|T(e^{ik})\|^2$ for all $k \in \mathbb{R}$. -/
theorem exists_isClassLPair_of_angles {p : ℕ} (γ β : Fin p → ℝ) :
    ∃ R T : ℂ[X], IsClassLPair (2 * p + 1) R T ∧
      (∀ k : ℝ,
        (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) =
          (Complex.exp (Complex.I * (k / 2))) ^ (-((2 * p + 1 : ℕ) : ℤ)) •
            classLMatrix (2 * p + 1) R T (Complex.exp (Complex.I * k))) ∧
      ∀ k : ℝ, modeResidual k γ β = 2 * ‖T.eval (Complex.exp (Complex.I * k))‖ ^ 2 := by
  let ψs := qspPhaseList γ β
  let φ := phaseListOfQsp (Real.pi / 2) ψs
  obtain ⟨rest', hφ_cons, hφ_len, hzip⟩ := phaseListOfQsp_head (Real.pi / 2) ψs
  have hlen : φ.length = 2 * p + 1 := by
    simpa [φ, ψs, qspPhaseList_length γ β] using hφ_len
  let φlast : ℝ := (Real.pi / 2 :: rest').getLast (List.cons_ne_nil _ _)
  let tL : ℝ := equatorialPhase φlast
  let θ₀ : ℝ := tL + (p : ℝ) * Real.pi
  obtain ⟨R, T, hRT, hprod⟩ := exists_isClassLPair_of_equatorialProd φ θ₀
  rw [hlen] at hRT hprod
  have hlifted : ∀ k : ℝ,
      (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) =
        equatorialProd (Complex.exp (Complex.I * (k / 2))) φ *
          (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro k
    have h1 := equatorialProd_cons_eq_qspWord (Real.pi / 2) rest' k
    conv_lhs at h1 => rw [← hφ_cons]
    have hzip' :
        List.zipWith (fun a b ↦ equatorialPhase b - equatorialPhase a)
          (Real.pi / 2 :: rest') rest' = ψs := by
      simpa only [← hφ_cons] using hzip
    rw [hzip'] at h1
    have ht0 : equatorialPhase (Real.pi / 2) = 0 := by rw [equatorialPhase_eq]; ring
    have hd0 : (TauCeti.SU2.torusExp 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [TauCeti.SU2.torusExp_zero, OneMemClass.coe_one]
    rw [ht0, hd0, one_mul] at h1
    change equatorialProd (Complex.exp (Complex.I * (k / 2))) φ =
      qspWord (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) ψs *
        (TauCeti.SU2.torusExp (-tL) : Matrix (Fin 2) (Fin 2) ℂ) at h1
    have hdiag :
        (TauCeti.SU2.torusExp (-tL) : Matrix (Fin 2) (Fin 2) ℂ) *
          (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ) =
        ((-1 : ℂ) ^ p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← coe_torusExp_add, show -tL + θ₀ = (p : ℝ) * Real.pi by dsimp [θ₀]; ring,
        torusExp_nat_mul_pi]
    rw [h1, mul_assoc, hdiag, Matrix.mul_smul, Matrix.mul_one, ← liftedPropagator_eq_qspWord]
  have hmat : ∀ k : ℝ,
      (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) =
        (Complex.exp (Complex.I * (k / 2))) ^ (-((2 * p + 1 : ℕ) : ℤ)) •
          classLMatrix (2 * p + 1) R T (Complex.exp (Complex.I * k)) := by
    intro k
    have hz : Complex.exp (Complex.I * ((k : ℂ) / 2)) ≠ 0 := Complex.exp_ne_zero _
    have hz2 : Complex.exp (Complex.I * ((k : ℂ) / 2)) ^ 2 = Complex.exp (Complex.I * k) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    rw [hlifted k, hprod _ hz, hz2]
  refine ⟨R, T, hRT, hmat, fun k ↦ ?_⟩
  rw [modeResidual_eq_keystone, hmat k]
  simp only [Matrix.smul_apply, smul_eq_mul, classLMatrix_10, norm_mul]
  have harg : Complex.I * ((k : ℂ) / 2) = ((k / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hzn : ‖Complex.exp (Complex.I * ((k : ℂ) / 2))‖ = 1 := by
    rw [harg]; exact Complex.norm_exp_ofReal_mul_I (k / 2)
  have hzpow : ‖Complex.exp (Complex.I * ((k : ℂ) / 2)) ^ (-((2 * p + 1 : ℕ) : ℤ))‖ = 1 := by
    rw [norm_zpow, hzn, _root_.one_zpow]
  rw [hzpow, one_mul]

/-- **Simultaneous Steering Equivalence** (`\label{eq:achiev-poly}`): depth-$p$ QAOA angles
simultaneously steer every critical mode $k_\ell = (\ell + 1)\pi / (p + 1)$ to zero residual energy
if and only if there exists a class-$(2p + 1)$ pair $(R, T)$ whose $T$ vanishes at the $p$
critical nodes $w_\ell = e^{i k_\ell}$. -/
theorem simultaneousSteering_iff_exists_isClassLPair (p : ℕ) :
    (∃ γ β : Fin p → ℝ, ∀ ℓ : Fin p,
        modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) γ β = 0) ↔
      ∃ R T : ℂ[X], IsClassLPair (2 * p + 1) R T ∧ ∀ ℓ : Fin p,
        T.eval (Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))) = 0 := by
  constructor
  · rintro ⟨γ, β, hγβ⟩
    obtain ⟨R, T, hRT, _, hres⟩ := exists_isClassLPair_of_angles γ β
    refine ⟨R, T, hRT, fun ℓ ↦ ?_⟩
    have h0 := hγβ ℓ
    rw [hres] at h0
    have hsq : ‖T.eval (Complex.exp (Complex.I *
        ((((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ) : ℝ) : ℂ)))‖ ^ 2 = 0 := by linarith
    have hT0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
      using hT0
  · rintro ⟨R, T, hRT, hT⟩
    obtain ⟨γ, β, hres⟩ := exists_angles_of_isClassLPair hRT
    refine ⟨γ, β, fun ℓ ↦ ?_⟩
    have hTℓ : T.eval (Complex.exp (Complex.I *
        ((((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ) : ℝ) : ℂ))) = 0 := by
      simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
        using hT ℓ
    rw [hres, hTℓ, norm_zero, sq, mul_zero, mul_zero]

end ForwardQSPRealization

section ForcedPolynomialUniqueness

/-- Every $(L, -1)$-sign-reciprocal polynomial vanishes at $w = 1$. -/
theorem eval_one_eq_zero_of_isAntipalindromic {L : ℕ} {T : ℂ[X]}
    (hT : T.IsSignReciprocal L (-1)) : T.eval 1 = 0 :=
  hT.isRoot_one_of_neg_one

/-- $(L, -1)$-sign-reciprocity mirrors nonzero roots $w \mapsto w^{-1}$. -/
theorem eval_inv_eq_zero_of_isAntipalindromic {L : ℕ} {T : ℂ[X]}
    (hT : T.IsSignReciprocal L (-1)) {w : ℂ} (hw : w ≠ 0) (hTw : T.eval w = 0) :
    T.eval w⁻¹ = 0 := by
  have h := isSignReciprocal_mul_eval_inv hT hw
  rw [hTw, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero L hw)

/-- Every $(2p + 1, 1)$-sign-reciprocal polynomial of odd degree bound vanishes at $w = -1$. -/
theorem eval_neg_one_eq_zero_of_isPalindromic_odd {p : ℕ} {R : ℂ[X]}
    (hR : R.IsSignReciprocal (2 * p + 1) 1) : R.eval (-1) = 0 :=
  IsSignReciprocal.isRoot_neg_one_of_odd ⟨p, rfl⟩ hR

private lemma finset_prod_X_sub_C_dvd :
    ∀ (s : Finset ℕ) (f : ℕ → ℂ) (P : ℂ[X]),
      Set.InjOn f s → (∀ m ∈ s, P.eval (f m) = 0) →
      (∏ m ∈ s, (X - C (f m))) ∣ P := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _; simp
  | @insert a s ha ih =>
      intro f P hinj hroot
      have hsub : (∏ m ∈ s, (X - C (f m))) ∣ P :=
        ih f P (hinj.mono (Finset.subset_insert a s))
          fun m hm ↦ hroot m (Finset.mem_insert_of_mem hm)
      rcases hsub with ⟨Q, hQ⟩
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have hPa : P.eval (f a) = 0 := hroot a ha_mem
      rw [hQ, eval_mul] at hPa
      have hprod_ne : (∏ m ∈ s, (X - C (f m))).eval (f a) ≠ 0 := by
        rw [← coe_evalRingHom, map_prod, coe_evalRingHom, Finset.prod_ne_zero_iff]
        intro m hm
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr fun heq ↦
          ha ((hinj ha_mem (Finset.mem_insert_of_mem hm) heq) ▸ hm)
      have hQa : Q.eval (f a) = 0 := (mul_eq_zero.mp hPa).resolve_left hprod_ne
      obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hQa
      refine ⟨Q', ?_⟩
      rw [Finset.prod_insert ha, hQ, hQ']
      ring

private lemma exp_I_div_inj_range (p : ℕ) :
    Set.InjOn (fun m : ℕ ↦ Complex.exp (Complex.I * ((m : ℝ) * Real.pi / (p + 1 : ℝ))))
      (Finset.range (2 * p + 2)) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hexp :
      Complex.exp (Complex.I * (((m₁ : ℝ) - m₂) * Real.pi / (p + 1 : ℝ))) = 1 := by
    dsimp only at heq
    have h1 : Complex.exp (Complex.I * ((m₁ : ℝ) * Real.pi / (p + 1 : ℝ))) *
          (Complex.exp (Complex.I * ((m₂ : ℝ) * Real.pi / (p + 1 : ℝ))))⁻¹ = 1 := by
      rw [heq, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    rw [← Complex.exp_neg, ← Complex.exp_add] at h1
    convert h1 using 2
    push_cast; ring
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcm : ((((m₁ : ℤ) - m₂ : ℤ) : ℂ) / (2 * ((p : ℂ) + 1))) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hp_c : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast hp1.ne'
    calc
      ((((m₁ : ℤ) - m₂ : ℤ) : ℂ) / (2 * ((p : ℂ) + 1))) * (2 * Real.pi * Complex.I)
          = Complex.I * (((m₁ : ℝ) - m₂) * Real.pi / (p + 1 : ℝ)) := by
              push_cast; field_simp [hp_c]
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hk_eq : ((m₁ : ℤ) - m₂ : ℤ) = k * (2 * (p : ℤ) + 2) := by
    have hdiv := mul_right_cancel₀ hpi0 hcm
    have hp_c : (2 * ((p : ℂ) + 1)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * (p + 1)).ne'
    have hcross := (div_eq_iff hp_c).mp hdiv
    have hℤ : ((m₁ : ℤ) - m₂ : ℤ) = k * (2 * ((p : ℤ) + 1)) := by exact_mod_cast hcross
    linarith
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hkneg | hkpos
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  subst hk0
  omega

private lemma X_pow_sub_one_dvd_X_add_one_mul (p : ℕ) {T : ℂ[X]}
    (hT : T.IsSignReciprocal (2 * p + 1) (-1))
    (hnodes : ∀ ℓ : Fin p,
      T.eval (Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))) = 0) :
    X ^ (2 * p + 2) - 1 ∣ (X + 1) * T := by
  let r : ℕ → ℂ := fun m ↦ Complex.exp (Complex.I * ((m : ℝ) * Real.pi / (p + 1 : ℝ)))
  let P : ℂ[X] := ∏ m ∈ Finset.range (2 * p + 2), (X - C (r m))
  have hinj : Set.InjOn r (Finset.range (2 * p + 2)) := exp_I_div_inj_range p
  have hr_pow : ∀ m : ℕ, r m ^ (2 * p + 2) = 1 := fun m ↦ by
    dsimp [r]
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (m : ℤ)]
    have hp_c : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < p + 1).ne'
    congr 1; push_cast; field_simp [hp_c]
  have hP_dvd_Xpow : P ∣ X ^ (2 * p + 2) - 1 := by
    refine finset_prod_X_sub_C_dvd _ _ _ hinj fun m _ ↦ ?_
    simp [hr_pow m]
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun m _ ↦ monic_X_sub_C (r m)
  have hP_deg : P.natDegree = 2 * p + 2 := by
    rw [natDegree_prod _ _ fun m _ ↦ (monic_X_sub_C (r m)).ne_zero]
    simp
  have hP_eq : P = X ^ (2 * p + 2) - 1 := by
    rcases hP_dvd_Xpow with ⟨Q, hQ⟩
    have hX_monic : (X ^ (2 * p + 2) - 1 : ℂ[X]).Monic :=
      monic_X_pow_sub_C 1 (by omega)
    have hX_deg : (X ^ (2 * p + 2) - 1 : ℂ[X]).natDegree = 2 * p + 2 := by compute_degree!
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hX_monic.ne_zero (by rw [hQ, h0, mul_zero])
    have hQ_deg : Q.natDegree = 0 := by
      have hd := natDegree_mul hP_monic.ne_zero hQ_ne
      rw [← hQ, hP_deg, hX_deg] at hd
      omega
    have hQ_lead : Q.leadingCoeff = 1 := by
      have hl := leadingCoeff_mul P Q
      rw [← hQ, hX_monic.leadingCoeff, hP_monic.leadingCoeff, one_mul] at hl
      exact hl.symm
    have hQ_one : Q = 1 := by
      have hlc : Q.coeff 0 = 1 := by rw [← hQ_lead, leadingCoeff, hQ_deg]
      rw [eq_C_of_natDegree_eq_zero hQ_deg, hlc, C_1]
    rw [hQ, hQ_one, mul_one]
  rw [← hP_eq]
  refine finset_prod_X_sub_C_dvd _ _ _ hinj fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [eval_mul, eval_add, eval_X, eval_one]
  by_cases hm0 : m = 0
  · subst hm0
    have hr0 : r 0 = 1 := by simp [r]
    rw [hr0, eval_one_eq_zero_of_isAntipalindromic hT, mul_zero]
  · by_cases hmle : m ≤ p
    · let ℓ : Fin p := ⟨m - 1, by omega⟩
      have hrℓ : r m = Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ))) := by
        dsimp [r, ℓ]
        congr 2
        have hm1 : 1 ≤ m := by omega
        push_cast [hm1]; ring
      rw [hrℓ, hnodes ℓ, mul_zero]
    · by_cases hmp1 : m = p + 1
      · subst hmp1
        have hp_c : ((p : ℂ) + 1) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < p + 1).ne'
        have hrm : r (p + 1) = -1 := by
          dsimp [r]
          rw [← Complex.exp_pi_mul_I]
          congr 1; push_cast; field_simp [hp_c]
        rw [hrm, neg_add_cancel, zero_mul]
      · let ℓ : Fin p := ⟨2 * p + 1 - m, by omega⟩
        let wℓ : ℂ := Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))
        have hinv : r m = wℓ⁻¹ := by
          have hp_c : ((p : ℂ) + 1) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < p + 1).ne'
          have hmle' : m ≤ 2 * p + 1 := by omega
          have hmul1 : r m * wℓ = 1 := by
            dsimp [r, wℓ, ℓ]
            rw [← Complex.exp_add]
            conv_rhs => rw [← Complex.exp_two_pi_mul_I]
            congr 1; push_cast [hmle']; field_simp [hp_c]; ring
          exact eq_inv_of_mul_eq_one_left hmul1
        have hwℓ0 : wℓ ≠ 0 := Complex.exp_ne_zero _
        rw [hinv, eval_inv_eq_zero_of_isAntipalindromic hT hwℓ0 (hnodes ℓ), mul_zero]

/-- **Forced Node Polynomial Uniqueness** (`\label{sec:forced}`, `\label{eq:Tforced}`):
any $(2p + 1, -1)$-sign-reciprocal polynomial $T$ vanishing at the $p$ critical nodes
$w_\ell = e^{i (\ell + 1) \pi / (p + 1)}$ is the unique scalar multiple $(-T(-1)) \cdot T_p$ of
`targetT p`. -/
theorem eq_smul_targetT_of_vanish {p : ℕ} {T : ℂ[X]}
    (hT : T.IsSignReciprocal (2 * p + 1) (-1))
    (hnodes : ∀ ℓ : Fin p,
      T.eval (Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))) = 0) :
    T = (-T.eval (-1)) • targetT p := by
  have hdvd := X_pow_sub_one_dvd_X_add_one_mul p hT hnodes
  rcases hdvd with ⟨Q, hQ⟩
  have hTdeg : T.natDegree ≤ 2 * p + 1 := hT.natDegree_le
  have hQ_deg : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hXdeg : (X ^ (2 * p + 2) - 1 : ℂ[X]).natDegree = 2 * p + 2 := by compute_degree!
      have hXne : (X ^ (2 * p + 2) - 1 : ℂ[X]) ≠ 0 := (monic_X_pow_sub_C 1 (by omega)).ne_zero
      have hmul_deg : ((X + 1) * T).natDegree ≤ 2 * p + 2 := by
        refine natDegree_mul_le.trans ?_
        have h1 : (X + 1 : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      rw [hQ, natDegree_mul hXne hQ0, hXdeg] at hmul_deg
      omega
  have hQ_eq : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQ_deg
  have hX1_ne : (X + 1 : ℂ[X]) ≠ 0 := (monic_X_add_C (1 : ℂ)).ne_zero
  have hmul : (X + 1) * T = (X + 1) * (((2 * (p : ℂ) + 2) * Q.coeff 0) • targetT p) := by
    rw [hQ]
    nth_rw 1 [hQ_eq]
    rw [mul_comm _ (C (Q.coeff 0)), smul_eq_C_mul, ← mul_assoc,
      mul_comm (X + 1) (C _), mul_assoc (C _), mul_targetT_eq p, ← mul_assoc, ← C_mul]
    have hp0 : (2 * (p : ℂ) + 2) ≠ 0 := by
      exact_mod_cast (by omega : 2 * p + 2 ≠ 0)
    have hcoeff : (2 * (p : ℂ) + 2) * Q.coeff 0 * (1 / (2 * (p : ℂ) + 2)) = Q.coeff 0 := by
      field_simp [hp0]
    rw [hcoeff]
  have hT_form : T = ((2 * (p : ℂ) + 2) * Q.coeff 0) • targetT p := mul_left_cancel₀ hX1_ne hmul
  have hev := congrArg (eval (-1)) hT_form
  rw [eval_smul, smul_eq_mul, eval_targetT_neg_one, mul_neg_one] at hev
  nth_rw 1 [hT_form]
  rw [hev, neg_neg]

/-- **Unitarity Fixes the Scale** (`\label{eq:cval}`): for any class-$(2p + 1)$ pair $(R, T)$
with $T$ vanishing at the $p$ critical nodes, $|T(-1)| = 1$, $\|T_0\| = 1 / (2p + 2)$, and
$T = u \cdot T_p$ for a unit-circle scalar $u = -T(-1)$. -/
theorem eq_unit_smul_targetT_of_isClassLPair_vanish {p : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair (2 * p + 1) R T)
    (hnodes : ∀ ℓ : Fin p,
      T.eval (Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))) = 0) :
    ‖T.eval (-1)‖ = 1 ∧ ‖T.coeff 0‖ = 1 / (2 * (p : ℝ) + 2) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ T = u • targetT p := by
  have hR0 : R.eval (-1) = 0 := eval_neg_one_eq_zero_of_isPalindromic_odd hRT.palindromic_R
  have hu := hRT.unit_circle (-1) (by simp)
  rw [hR0, norm_zero, zero_pow two_ne_zero, zero_add] at hu
  have hnorm : ‖T.eval (-1)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hform := eq_smul_targetT_of_vanish hRT.antipalindromic_T hnodes
  have hcoeff0 : ‖T.coeff 0‖ = 1 / (2 * (p : ℝ) + 2) := by
    have hc := congrArg (fun q : ℂ[X] ↦ q.coeff 0) hform
    rw [smul_eq_C_mul, coeff_C_mul, coeff_targetT,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h), Nat.sub_zero] at hc
    have hsign : ((-1 : ℂ) ^ (2 * p + 1)) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hc, hsign, mul_neg_one, norm_mul, norm_neg, norm_neg, hnorm, one_mul, one_div, norm_inv]
    have hcast : (2 * (p : ℂ) + 2) = ((2 * (p : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    have hpos : (0 : ℝ) < 2 * (p : ℝ) + 2 := by positivity
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div]
  refine ⟨hnorm, hcoeff0, -T.eval (-1), by rw [norm_neg, hnorm], hform⟩

/-- Explicit unit-circle modulus formula for `targetT p`:
$\|T_p(e^{i\theta})\| \cdot (2p + 2) |\cos(\theta/2)| = |\sin((p + 1)\theta)|$. -/
theorem norm_eval_targetT_mul_abs_cos (p : ℕ) (θ : ℝ) :
    ‖(targetT p).eval (Complex.exp (Complex.I * θ))‖ *
        ((2 * (p : ℝ) + 2) * |Real.cos (θ / 2)|) =
      |Real.sin (((p : ℝ) + 1) * θ)| := by
  have h := congrArg (fun q : ℂ[X] ↦ ‖q.eval (Complex.exp (Complex.I * θ))‖) (mul_targetT_eq p)
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_C, eval_sub, eval_pow, norm_mul] at h
  have hscale : ‖(1 : ℂ) / (2 * (p : ℂ) + 2)‖ = 1 / (2 * (p : ℝ) + 2) := by
    rw [one_div, norm_inv]
    have hcast : (2 * (p : ℂ) + 2) = ((2 * (p : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    have hpos : (0 : ℝ) < 2 * (p : ℝ) + 2 := by positivity
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div]
  have h1w : ‖Complex.exp (Complex.I * θ) + 1‖ = 2 * |Real.cos (θ / 2)| := by
    have hfac : Complex.exp (Complex.I * (θ : ℂ)) + 1 =
        Complex.exp (Complex.I * (θ / 2 : ℂ)) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
      have hp : Complex.exp (Complex.I * (θ / 2 : ℂ)) =
          Real.cos (θ / 2) + Complex.I * Real.sin (θ / 2) := by
        rw [show Complex.I * (θ / 2 : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      have hn : Complex.exp (-Complex.I * (θ / 2 : ℂ)) =
          Real.cos (θ / 2) - Complex.I * Real.sin (θ / 2) := by
        rw [show -Complex.I * (θ / 2 : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
      calc
        Complex.exp (Complex.I * (θ : ℂ)) + 1
            = Complex.exp (Complex.I * (θ / 2 : ℂ)) *
                (Complex.exp (Complex.I * (θ / 2 : ℂ)) +
                  Complex.exp (-Complex.I * (θ / 2 : ℂ))) := by
                rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
                congr 1
                · congr 1; ring
                · rw [show Complex.I * (θ / 2 : ℂ) + -Complex.I * (θ / 2 : ℂ) = 0 by ring,
                    Complex.exp_zero]
        _ = Complex.exp (Complex.I * (θ / 2 : ℂ)) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
              rw [hp, hn]; push_cast; ring
    have hnorm_half : ‖Complex.exp (Complex.I * ((θ : ℂ) / 2))‖ = 1 := by
      rw [show Complex.I * ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (θ / 2)
    rw [hfac, norm_mul, hnorm_half, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hpow_w : ‖Complex.exp (Complex.I * θ) ^ (2 * p + 2) - 1‖ =
      2 * |Real.sin (((p : ℝ) + 1) * θ)| := by
    rw [← Complex.exp_nat_mul]
    have hfac : Complex.exp (((2 * p + 2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) - 1 =
        Complex.exp (Complex.I * ((((p : ℝ) + 1) * θ : ℝ) : ℂ)) *
          (2 * Complex.I * (Real.sin (((p : ℝ) + 1) * θ) : ℂ)) := by
      set α : ℝ := ((p : ℝ) + 1) * θ
      have hp : Complex.exp (Complex.I * (α : ℂ)) = Real.cos α + Complex.I * Real.sin α := by
        rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring, Complex.exp_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]; ring
      have hn : Complex.exp (-Complex.I * (α : ℂ)) = Real.cos α - Complex.I * Real.sin α := by
        rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
      have h2a : ((2 * p + 2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
          Complex.I * (α : ℂ) + Complex.I * (α : ℂ) := by
        dsimp [α]; push_cast; ring
      calc
        Complex.exp (((2 * p + 2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) - 1
            = Complex.exp (Complex.I * (α : ℂ)) *
                (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (α : ℂ))) := by
                rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, h2a]
                congr 1
                rw [show Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 by ring, Complex.exp_zero]
        _ = Complex.exp (Complex.I * (α : ℂ)) * (2 * Complex.I * (Real.sin α : ℂ)) := by
              rw [hp, hn]; ring
    have hnorm_a : ‖Complex.exp (Complex.I * ((((p : ℝ) + 1) * θ : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]
      exact Complex.norm_exp_ofReal_mul_I (((p : ℝ) + 1) * θ)
    rw [hfac, norm_mul, hnorm_a, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [h1w, hscale, hpow_w] at h
  have hp2 : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  calc
    ‖(targetT p).eval (Complex.exp (Complex.I * θ))‖ * ((2 * (p : ℝ) + 2) * |Real.cos (θ / 2)|)
        = (2 * (p : ℝ) + 2) *
            ((2 * |Real.cos (θ / 2)|) * ‖(targetT p).eval (Complex.exp (Complex.I * θ))‖) / 2 := by
            ring
    _ = (2 * (p : ℝ) + 2) *
          (1 / (2 * (p : ℝ) + 2) * (2 * |Real.sin (((p : ℝ) + 1) * θ)|)) / 2 := by rw [h]
    _ = |Real.sin (((p : ℝ) + 1) * θ)| := by field_simp [hp2]

/-- Trigonometric consistency inequality (`\label{sec:forced}`):
$|\sin((p + 1)\theta)| \le (2p + 2)|\cos(\theta/2)|$ for all $p \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem abs_sin_le_mul_abs_cos (p : ℕ) (θ : ℝ) :
    |Real.sin (((p : ℝ) + 1) * θ)| ≤ (2 * (p : ℝ) + 2) * |Real.cos (θ / 2)| := by
  rw [← norm_eval_targetT_mul_abs_cos p θ]
  have hw : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  exact mul_le_of_le_one_left (by positivity) (norm_eval_targetT_le_one p hw)

end ForcedPolynomialUniqueness

end Papers.arxiv_2606_29687
