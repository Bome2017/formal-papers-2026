module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitra C. Antonopoulou, Andreas
   Chatziafratis, Spyridon Kamvissis, "An elementary observation on the Robin problem for NLS",
   arXiv:2611.11230 (v1), https://arxiv.org/abs/2611.11230. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2611_11230/README.md.
-/

public import Papers.arxiv_2611_11230.Defs
public import Papers.arxiv_2611_11230.GramPosDef

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smoothness and Full-Line Focusing NLS Equation for $N$-Breathers

Proves $C^\infty$ smoothness and the focusing cubic nonlinear Schrödinger equation on $\mathbb{R}$
for the reflectionless $N$-breather solution `nSoliton` of `arXiv:2611.11230v1`.
-/

public section
noncomputable section

open Filter Matrix Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2611_11230


private lemma contDiff_solitonPhase (η₀ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonPhase η₀ p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ solitonPhase η₀ p.1 p.2) = fun p : ℝ × ℝ ↦
      ((η₀ * p.1 : ℝ) : ℂ) + Complex.I * ((2 * η₀ ^ 2 * p.2 : ℝ) : ℂ) from
    funext fun p ↦ solitonPhase_apply η₀ p.1 p.2]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)))

private lemma contDiff_solitonVec1 {N : ℕ} (η c : Fin N → ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonVec1 η c p.1 p.2 j) := by
  rw [show (fun p : ℝ × ℝ ↦ solitonVec1 η c p.1 p.2 j) =
      fun p ↦ (c j : ℂ) * Complex.exp (solitonPhase (η j) p.1 p.2) from
    funext fun p ↦ solitonVec1_apply η c p.1 p.2 j]
  exact contDiff_const.mul (((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars
    ℝ).comp (contDiff_solitonPhase (η j)))

private lemma contDiff_solitonVec2 {N : ℕ} (η : Fin N → ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonVec2 η p.1 p.2 j) := by
  rw [show (fun p : ℝ × ℝ ↦ solitonVec2 η p.1 p.2 j) =
      fun p ↦ Complex.exp (-solitonPhase (η j) p.1 p.2) from
    funext fun p ↦ solitonVec2_apply η p.1 p.2 j]
  exact ((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp
    (contDiff_solitonPhase (η j)).neg

private lemma contDiff_star_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (fun x ↦ star (f x)) :=
  Complex.conjCLE.contDiff.comp hf

private lemma contDiff_solitonMatrix {N : ℕ} (η c : Fin N → ℝ) (j k : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ solitonMatrix η c p.1 p.2 j k) := by
  rw [show (fun p : ℝ × ℝ ↦ solitonMatrix η c p.1 p.2 j k) = fun p ↦
      (star (solitonVec1 η c p.1 p.2 j) * solitonVec1 η c p.1 p.2 k +
        star (solitonVec2 η p.1 p.2 j) * solitonVec2 η p.1 p.2 k) /
        (Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ))) from
    funext fun p ↦ solitonMatrix_apply η c p.1 p.2 j k]
  exact ContDiff.div_const
    (((contDiff_star_complex (contDiff_solitonVec1 η c j)).mul (contDiff_solitonVec1 η c k)).add
      ((contDiff_star_complex (contDiff_solitonVec2 η j)).mul (contDiff_solitonVec2 η k))) _

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun e ↦ ∏ i ∈ s, f i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : E ↦ (1 : ℂ)))
  | @insert a s ha ih =>
    rw [show (fun e ↦ ∏ i ∈ insert a s, f i e) = fun e ↦ f a e * ∏ i ∈ s, f i e from
      funext fun e ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ} (hM : ∀ j k, ContDiff ℝ ⊤ (fun e ↦ M e j k)) :
    ContDiff ℝ ⊤ (fun e ↦ (M e).det) := by
  rw [show (fun e ↦ (M e).det) = fun e ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M e (σ i) i from
    funext fun e ↦ by simp [Matrix.det_apply']]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_finset_prod Finset.univ (fun i e ↦ M e (σ i) i) fun i _ ↦ hM (σ i) i)

private lemma contDiff_matrix_adjugate {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ j k, ContDiff ℝ ⊤ (fun e ↦ M e j k)) (j k : Fin n) :
    ContDiff ℝ ⊤ (fun e ↦ (M e).adjugate j k) := by
  rw [show (fun e ↦ (M e).adjugate j k) =
      fun e ↦ ((M e).updateRow k (Pi.single j (1 : ℂ))).det from
    funext fun e ↦ Matrix.adjugate_apply _ j k]
  refine contDiff_matrix_det fun a b ↦ ?_
  by_cases ha : a = k
  · subst ha
    rw [show (fun e : E ↦ ((M e).updateRow a (Pi.single j (1 : ℂ))) a b) =
        fun _ : E ↦ (Pi.single j (1 : ℂ) : Fin n → ℂ) b from
      funext fun e ↦ by rw [Matrix.updateRow_self]]
    exact contDiff_const
  · rw [show (fun e : E ↦ ((M e).updateRow k (Pi.single j (1 : ℂ))) a b) =
        fun e : E ↦ M e a b from funext fun e ↦ by rw [Matrix.updateRow_ne ha]]
    exact hM a b

private lemma contDiff_matrix_inv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ} (hM : ∀ j k, ContDiff ℝ ⊤ (fun e ↦ M e j k))
    (hdet : ∀ e, (M e).det ≠ 0) (j k : Fin n) :
    ContDiff ℝ ⊤ (fun e ↦ (M e)⁻¹ j k) := by
  rw [show (fun e ↦ (M e)⁻¹ j k) = fun e ↦ (M e).det⁻¹ * (M e).adjugate j k from
    funext fun e ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((contDiff_matrix_det hM).inv hdet).mul (contDiff_matrix_adjugate hM j k)

/-- Smoothness of the reflectionless $N$-breather $U(x,t)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem nSoliton_contDiff {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) :
    ContDiff ℝ ⊤ (Function.uncurry (nSoliton η c)) := by
  rw [show Function.uncurry (nSoliton η c) = fun p : ℝ × ℝ ↦
      2 * Complex.I * ∑ j : Fin N, ∑ k : Fin N,
        solitonVec1 η c p.1 p.2 j * (solitonMatrix η c p.1 p.2)⁻¹ j k *
          star (solitonVec2 η p.1 p.2 k) from
    funext fun p ↦ by rw [Function.uncurry_apply_pair, nSoliton_apply]]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ?_)
  exact ((contDiff_solitonVec1 η c j).mul
    (contDiff_matrix_inv (contDiff_solitonMatrix η c)
      (fun p ↦ solitonMatrix_det_ne_zero hη_inj hη_pos p.1 p.2) j k)).mul
    (contDiff_star_complex (contDiff_solitonVec2 η k))

private lemma hasDerivAt_matrix_inv {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' : Matrix (Fin n) (Fin n) ℂ} {s₀ : ℝ}
    (hdiff : ∀ j k, HasDerivAt (fun s ↦ M s j k) (M' j k) s₀)
    (hinv_diff : ∀ j k, DifferentiableAt ℝ (fun s ↦ (M s)⁻¹ j k) s₀)
    (hunit : ∀ s, IsUnit (M s)) (j k : Fin n) :
    HasDerivAt (fun s ↦ (M s)⁻¹ j k) (-((M s₀)⁻¹ * M' * (M s₀)⁻¹) j k) s₀ := by
  let B' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ deriv (fun s ↦ (M s)⁻¹ a b) s₀
  have hprod : ∀ a b, HasDerivAt (fun s ↦ ∑ m : Fin n, M s a m * (M s)⁻¹ m b)
      (∑ m : Fin n, (M' a m * (M s₀)⁻¹ m b + M s₀ a m * B' m b)) s₀ := fun a b ↦
    HasDerivAt.fun_sum fun m _ ↦ (hdiff a m).mul (hinv_diff m b).hasDerivAt
  have hconst : ∀ a b, HasDerivAt (fun s ↦ ∑ m : Fin n, M s a m * (M s)⁻¹ m b) 0 s₀ :=
    fun a b ↦ by
      rw [show (fun s ↦ ∑ m : Fin n, M s a m * (M s)⁻¹ m b) =
          fun _ ↦ if a = b then (1 : ℂ) else 0 from funext fun s ↦ by
        change (M s * (M s)⁻¹) a b = _
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit s)),
          Matrix.one_apply]]
      exact hasDerivAt_const s₀ _
  have hmat : M' * (M s₀)⁻¹ + M s₀ * B' = 0 := by
    ext a b
    simpa [Matrix.add_apply, Matrix.mul_apply, B', Finset.sum_add_distrib] using
      (hprod a b).unique (hconst a b)
  have hB' : B' = -((M s₀)⁻¹ * M' * (M s₀)⁻¹) := by
    have hmul := congrArg (fun X ↦ (M s₀)⁻¹ * X) hmat
    have hinv_mul : (M s₀)⁻¹ * M s₀ = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit s₀))
    simp only [mul_add, ← Matrix.mul_assoc, hinv_mul, one_mul, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  rw [show -((M s₀)⁻¹ * M' * (M s₀)⁻¹) j k = B' j k from by rw [hB']; rfl]
  exact (hinv_diff j k).hasDerivAt

/-- Positive-definite Hermitian soliton matrix $A(x, t) = i M(x, t)$. -/
def solA {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • solitonMatrix η c x t

/-- Inverse matrix $B(x, t) = A(x, t)^{-1}$ of the Hermitian soliton matrix. -/
def solB {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (solA η c x t)⁻¹

/-- Diagonal spectral parameter matrix $\Lambda = \mathrm{diag}(\eta_1, \dots, \eta_N)$. -/
def solLam {N : ℕ} (η : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun j ↦ (η j : ℂ))

/-- First soliton exponential vector $a_j(x, t) = c_j e^{\theta_j(x, t)}$. -/
def sola {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : Fin N → ℂ := solitonVec1 η c x t

/-- Conjugated second soliton exponential vector $b_j(x, t) = \overline{e^{-\theta_j(x, t)}}$. -/
def solb {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) : Fin N → ℂ :=
  fun j ↦ star (solitonVec2 η x t j)

/-- Entrywise complex conjugate $\overline{a(x, t)}$. -/
def solaStar {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : Fin N → ℂ :=
  fun j ↦ star (sola η c x t j)

/-- Entrywise complex conjugate $\overline{b(x, t)}$. -/
def solbStar {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) : Fin N → ℂ :=
  fun j ↦ star (solb η x t j)

/-- Bilinear scalar potential $f(x, t) = a(x, t) \cdot (B(x, t) b(x, t)) = -\frac{1}{2} U(x, t)$. -/
def solf {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  sola η c x t ⬝ᵥ (solB η c x t *ᵥ solb η x t)

/-- Conjugated scalar potential
$g(x, t) = \overline{b(x, t)} \cdot (B(x, t) \overline{a(x, t)})$. -/
def solg {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  solbStar η x t ⬝ᵥ (solB η c x t *ᵥ solaStar η c x t)

/-- Real quadratic form $\alpha(x, t) = a(x, t) \cdot (B(x, t) \overline{a(x, t)})$. -/
def solAlpha {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  sola η c x t ⬝ᵥ (solB η c x t *ᵥ solaStar η c x t)

/-- Real quadratic form $\beta(x, t) = \overline{b(x, t)} \cdot (B(x, t) b(x, t))$. -/
def solBeta {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  solbStar η x t ⬝ᵥ (solB η c x t *ᵥ solb η x t)

/-- Weighted bilinear form $f_{\Lambda B}(x, t) = a(x, t) \cdot ((\Lambda B(x, t)) b(x, t))$. -/
def solfLB {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  sola η c x t ⬝ᵥ ((solLam η * solB η c x t) *ᵥ solb η x t)

/-- Weighted bilinear form $f_{B\Lambda}(x, t) = a(x, t) \cdot ((B(x, t) \Lambda) b(x, t))$. -/
def solfBL {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : ℂ :=
  sola η c x t ⬝ᵥ ((solB η c x t * solLam η) *ᵥ solb η x t)

lemma solB_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) : solB η c x t = (solA η c x t)⁻¹ := by rfl
lemma solLam_def {N : ℕ} (η : Fin N → ℝ) :
    solLam η = Matrix.diagonal (fun j ↦ (η j : ℂ)) := by rfl
lemma solaStar_apply {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    solaStar η c x t j = star (sola η c x t j) := by rfl
lemma solbStar_apply {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    solbStar η x t j = star (solb η x t j) := by rfl
lemma solf_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solf η c x t = sola η c x t ⬝ᵥ (solB η c x t *ᵥ solb η x t) := by rfl
lemma solAlpha_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solAlpha η c x t = sola η c x t ⬝ᵥ (solB η c x t *ᵥ solaStar η c x t) := by rfl
lemma solBeta_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solBeta η c x t = solbStar η x t ⬝ᵥ (solB η c x t *ᵥ solb η x t) := by rfl
lemma solfLB_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solfLB η c x t = sola η c x t ⬝ᵥ ((solLam η * solB η c x t) *ᵥ solb η x t) := by rfl
lemma solfBL_def {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) :
    solfBL η c x t = sola η c x t ⬝ᵥ ((solB η c x t * solLam η) *ᵥ solb η x t) := by rfl

lemma solA_isUnit {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) : IsUnit (solA η c x t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit (i_smul_solitonMatrix_posDef (c := c) hη_inj hη_pos x t).det_pos.ne')

private lemma solA_isHermitian {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    (solA η c x t).IsHermitian :=
  (i_smul_solitonMatrix_posDef (c := c) hη_inj hη_pos x t).isHermitian

lemma solB_isHermitian {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    (solB η c x t).IsHermitian := by
  rw [solB, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (solA_isHermitian c hη_inj hη_pos x t).eq]

lemma solA_apply {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ) (hη_pos : ∀ j, 0 < η j)
    (x t : ℝ) (j k : Fin N) : solA η c x t j k =
      (solaStar η c x t j * sola η c x t k + solb η x t j * solbStar η x t k) /
        ((η j + η k : ℝ) : ℂ) := by
  rw [solA, Matrix.smul_apply, smul_eq_mul, solitonMatrix_apply]
  have hden : Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ)) =
      Complex.I * ((η j + η k : ℝ) : ℂ) := by simp; ring
  have hne : ((η j + η k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hη_pos j) (hη_pos k)))
  rw [hden]; simp only [sola, solaStar, solb, solbStar, star_star]
  field_simp [Complex.I_ne_zero, hne]

private lemma solitonMatrix_inv_eq {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    (solitonMatrix η c x t)⁻¹ = Complex.I • solB η c x t := by
  have huA := solA_isUnit c hη_inj hη_pos x t
  have hM : solitonMatrix η c x t = (-Complex.I) • solA η c x t := by
    rw [solA, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine Matrix.inv_eq_right_inv ?_
  have hAB : solA η c x t * solB η c x t = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huA)
  rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAB]; simp [Complex.I_mul_I]

lemma nSoliton_eq_neg_two_mul_solf {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    nSoliton η c x t = -2 * solf η c x t := by
  rw [nSoliton_apply, solitonMatrix_inv_eq c hη_inj hη_pos x t, solf]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, sola, solb,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  calc 2 * Complex.I *
        (solitonVec1 η c x t j * (Complex.I * solB η c x t j k) * star (solitonVec2 η x t k))
      = 2 * Complex.I ^ 2 *
          (solitonVec1 η c x t j * (solB η c x t j k * star (solitonVec2 η x t k))) := by ring
    _ = -2 * (solitonVec1 η c x t j * (solB η c x t j k * star (solitonVec2 η x t k))) := by
        rw [Complex.I_sq]; ring

private lemma solg_eq_star_solf {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    solg η c x t = star (solf η c x t) := by
  have hH := solB_isHermitian c hη_inj hη_pos x t
  simp only [solg, solf, dotProduct, Matrix.mulVec, star_sum, star_mul', solbStar, solaStar,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : star (solB η c x t k j) = solB η c x t j k := by
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M j k) hH.eq
  rw [hjk]; ring

private lemma solLam_mul_solA_add {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    solLam η * solA η c x t + solA η c x t * solLam η =
      Matrix.vecMulVec (solaStar η c x t) (sola η c x t) +
        Matrix.vecMulVec (solb η x t) (solbStar η x t) := by
  ext j k
  simp only [Matrix.add_apply, solLam, Matrix.diagonal_mul, Matrix.mul_diagonal,
    solA_apply c hη_pos x t, Matrix.vecMulVec_apply]
  have hne : (η j : ℂ) + (η k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hη_pos j) (hη_pos k)))
  push_cast; field_simp [hne]

private lemma solLam_mul_solB_add {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    solLam η * solB η c x t + solB η c x t * solLam η =
      solB η c x t * Matrix.vecMulVec (solaStar η c x t) (sola η c x t) * solB η c x t +
        solB η c x t * Matrix.vecMulVec (solb η x t) (solbStar η x t) * solB η c x t := by
  have hu := solA_isUnit c hη_inj hη_pos x t
  have hAB : solA η c x t * solB η c x t = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hBA : solB η c x t * solA η c x t = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have h := congrArg (fun M ↦ solB η c x t * M * solB η c x t) (solLam_mul_solA_add c hη_pos x t)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at h
  have h1 : solB η c x t * (solLam η * (solA η c x t * solB η c x t)) =
      solB η c x t * solLam η := by rw [hAB, Matrix.mul_one]
  have h2 : solB η c x t * (solA η c x t * (solLam η * solB η c x t)) =
      solLam η * solB η c x t := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  rw [h1, h2, add_comm (solB η c x t * solLam η) (solLam η * solB η c x t)] at h
  simpa [Matrix.mul_assoc] using h

private lemma vecMulVec_mulVec_eq {n : ℕ} (x y w : Fin n → ℂ) :
    Matrix.vecMulVec x y *ᵥ w = (y ⬝ᵥ w) • x := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma dot_mul_vecMulVec_mul {n : ℕ} (u v x y : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    u ⬝ᵥ ((B * Matrix.vecMulVec x y * B) *ᵥ v) = (u ⬝ᵥ (B *ᵥ x)) * (y ⬝ᵥ (B *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vecMulVec_mulVec_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

private lemma dot_solLam_comm {n : ℕ} (η : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin n → ℂ) :
    u ⬝ᵥ ((solLam η * B + B * solLam η) *ᵥ v) =
      u ⬝ᵥ ((solLam η * B) *ᵥ v) + u ⬝ᵥ ((B * solLam η) *ᵥ v) := by
  simp [Matrix.add_mulVec, dotProduct_add]

private lemma solfLB_add_solfBL {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    solfLB η c x t + solfBL η c x t = (solAlpha η c x t + solBeta η c x t) * solf η c x t := by
  have h := congrArg (fun M ↦ sola η c x t ⬝ᵥ (M *ᵥ solb η x t))
    (solLam_mul_solB_add c hη_inj hη_pos x t)
  rw [dot_solLam_comm, Matrix.add_mulVec, dotProduct_add,
    dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at h
  change solfLB η c x t + solfBL η c x t =
    solAlpha η c x t * solf η c x t + solf η c x t * solBeta η c x t at h
  rw [h]; ring

lemma solLam_mulVec_apply {n : ℕ} (η : Fin n → ℝ) (u : Fin n → ℂ) (j : Fin n) :
    (solLam η *ᵥ u) j = (η j : ℂ) * u j := by simp [solLam, Matrix.mulVec_diagonal]

private lemma solLam_sq_mulVec_apply {n : ℕ} (η : Fin n → ℝ) (u : Fin n → ℂ) (j : Fin n) :
    ((solLam η * solLam η) *ᵥ u) j = (η j : ℂ) ^ 2 * u j := by
  rw [← Matrix.mulVec_mulVec]; simp [solLam_mulVec_apply, sq, mul_assoc]

private lemma sola_comm_solLam_mulVec {n : ℕ} (η : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    (solLam η *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ ((solLam η * M) *ᵥ v) := by
  rw [dotProduct, dotProduct]; simp_rw [solLam_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, solLam, Matrix.diagonal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mulVec_solLam_comm {n : ℕ} (η : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (u v : Fin n → ℂ) : u ⬝ᵥ (M *ᵥ (solLam η *ᵥ v)) = u ⬝ᵥ ((M * solLam η) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec]

private lemma hasDerivAt_exp_affine (c a b : ℂ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Complex.exp (a * (s : ℂ) + b))
      (a * (c * Complex.exp (a * (s₀ : ℂ) + b))) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ) + b) a s₀ := by
    simpa using ((hasDerivAt_id s₀).ofReal_comp.const_mul a).add_const b
  have h2 := ((Complex.hasDerivAt_exp _).comp s₀ h1).const_mul c
  change HasDerivAt (fun s : ℝ ↦ c * Complex.exp (a * (s : ℂ) + b))
    (c * (Complex.exp (a * (s₀ : ℂ) + b) * a)) s₀ at h2
  rwa [show c * (Complex.exp (a * (s₀ : ℂ) + b) * a) =
    a * (c * Complex.exp (a * (s₀ : ℂ) + b)) by ring] at h2

lemma sola_apply {N : ℕ} (η c : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    sola η c x t j =
      (c j : ℂ) * Complex.exp ((η j * x : ℝ) + Complex.I * (2 * η j ^ 2 * t : ℝ)) := by
  simp [sola, solitonVec1_apply, solitonPhase_apply]

lemma solb_apply {N : ℕ} (η : Fin N → ℝ) (x t : ℝ) (j : Fin N) :
    solb η x t j = Complex.exp (-(η j * x : ℝ) + Complex.I * (2 * η j ^ 2 * t : ℝ)) := by
  simp only [solb, solitonVec2_apply, solitonPhase_apply, Complex.star_def, ← Complex.exp_conj,
    map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {f' : ℂ} {s₀ : ℝ} (h : HasDerivAt f f' s₀) :
    HasDerivAt (fun s ↦ star (f s)) (star f') s₀ :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s₀ h

private lemma hasDerivAt_sola_x {N : ℕ} (η c : Fin N → ℝ) (x₀ t : ℝ) (j : Fin N) :
    HasDerivAt (fun x ↦ sola η c x t j) ((solLam η *ᵥ sola η c x₀ t) j) x₀ := by
  rw [show (fun x : ℝ ↦ sola η c x t j) = fun x : ℝ ↦
      (c j : ℂ) * Complex.exp ((η j : ℂ) * x + Complex.I * (2 * η j ^ 2 * t : ℝ)) from
    funext fun x ↦ by rw [sola_apply]; push_cast; ring_nf]
  convert hasDerivAt_exp_affine (c j : ℂ) (η j : ℂ) _ x₀ using 1
  rw [solLam_mulVec_apply, sola_apply]; push_cast; ring_nf

private lemma hasDerivAt_solb_x {N : ℕ} (η : Fin N → ℝ) (x₀ t : ℝ) (j : Fin N) :
    HasDerivAt (fun x ↦ solb η x t j) (-(solLam η *ᵥ solb η x₀ t) j) x₀ := by
  rw [show (fun x : ℝ ↦ solb η x t j) = fun x : ℝ ↦
      (1 : ℂ) * Complex.exp (-(η j : ℂ) * x + Complex.I * (2 * η j ^ 2 * t : ℝ)) from
    funext fun x ↦ by rw [solb_apply, one_mul]; push_cast; ring_nf]
  convert hasDerivAt_exp_affine 1 (-(η j : ℂ)) _ x₀ using 1
  rw [solLam_mulVec_apply, solb_apply]; push_cast; ring_nf

private lemma hasDerivAt_solaStar_x {N : ℕ} (η c : Fin N → ℝ) (x₀ t : ℝ) (j : Fin N) :
    HasDerivAt (fun x ↦ solaStar η c x t j) ((solLam η *ᵥ solaStar η c x₀ t) j) x₀ := by
  convert hasDerivAt_conj_comp (hasDerivAt_sola_x η c x₀ t j) using 1
  · rfl
  · rw [solLam_mulVec_apply, solLam_mulVec_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]; rfl

private lemma hasDerivAt_solbStar_x {N : ℕ} (η : Fin N → ℝ) (x₀ t : ℝ) (j : Fin N) :
    HasDerivAt (fun x ↦ solbStar η x t j) (-(solLam η *ᵥ solbStar η x₀ t) j) x₀ := by
  convert hasDerivAt_conj_comp (hasDerivAt_solb_x η x₀ t j) using 1
  · rfl
  · rw [solLam_mulVec_apply, solLam_mulVec_apply, star_neg, star_mul', Complex.star_def,
      Complex.conj_ofReal]; rfl

private lemma hasDerivAt_sola_t {N : ℕ} (η c : Fin N → ℝ) (x t₀ : ℝ) (j : Fin N) :
    HasDerivAt (fun t ↦ sola η c x t j)
      ((2 * Complex.I) * ((solLam η * solLam η) *ᵥ sola η c x t₀) j) t₀ := by
  rw [show (fun t : ℝ ↦ sola η c x t j) = fun t : ℝ ↦
      (c j : ℂ) * Complex.exp ((Complex.I * (2 * η j ^ 2 : ℝ)) * t + (η j * x : ℝ)) from
    funext fun t ↦ by rw [sola_apply]; push_cast; ring_nf]
  convert hasDerivAt_exp_affine (c j : ℂ) (Complex.I * (2 * η j ^ 2 : ℝ)) _ t₀ using 1
  rw [solLam_sq_mulVec_apply, sola_apply]; push_cast; ring_nf

private lemma hasDerivAt_solb_t {N : ℕ} (η : Fin N → ℝ) (x t₀ : ℝ) (j : Fin N) :
    HasDerivAt (fun t ↦ solb η x t j)
      ((2 * Complex.I) * ((solLam η * solLam η) *ᵥ solb η x t₀) j) t₀ := by
  rw [show (fun t : ℝ ↦ solb η x t j) = fun t : ℝ ↦
      (1 : ℂ) * Complex.exp ((Complex.I * (2 * η j ^ 2 : ℝ)) * t + (-(η j * x : ℝ))) from
    funext fun t ↦ by rw [solb_apply, one_mul]; push_cast; ring_nf]
  convert hasDerivAt_exp_affine 1 (Complex.I * (2 * η j ^ 2 : ℝ)) _ t₀ using 1
  rw [solLam_sq_mulVec_apply, solb_apply]; push_cast; ring_nf

private lemma hasDerivAt_solaStar_t {N : ℕ} (η c : Fin N → ℝ) (x t₀ : ℝ) (j : Fin N) :
    HasDerivAt (fun t ↦ solaStar η c x t j)
      (-(2 * Complex.I) * ((solLam η * solLam η) *ᵥ solaStar η c x t₀) j) t₀ := by
  convert hasDerivAt_conj_comp (hasDerivAt_sola_t η c x t₀ j) using 1
  · rfl
  · rw [solLam_sq_mulVec_apply, solLam_sq_mulVec_apply, star_mul', star_mul', star_mul',
      Complex.star_def, Complex.conj_ofNat, Complex.conj_I, map_pow, Complex.conj_ofReal,
      ← Complex.star_def]
    change -(2 * Complex.I) * ((η j : ℂ) ^ 2 * star (sola η c x t₀ j)) = _; ring

private lemma hasDerivAt_solbStar_t {N : ℕ} (η : Fin N → ℝ) (x t₀ : ℝ) (j : Fin N) :
    HasDerivAt (fun t ↦ solbStar η x t j)
      (-(2 * Complex.I) * ((solLam η * solLam η) *ᵥ solbStar η x t₀) j) t₀ := by
  convert hasDerivAt_conj_comp (hasDerivAt_solb_t η x t₀ j) using 1
  · rfl
  · rw [solLam_sq_mulVec_apply, solLam_sq_mulVec_apply, star_mul', star_mul', star_mul',
      Complex.star_def, Complex.conj_ofNat, Complex.conj_I, map_pow, Complex.conj_ofReal,
      ← Complex.star_def]
    change -(2 * Complex.I) * ((η j : ℂ) ^ 2 * star (solb η x t₀ j)) = _; ring

private lemma hasDerivAt_solA_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) (j k : Fin N) :
    HasDerivAt (fun x ↦ solA η c x t j k)
      ((Matrix.vecMulVec (solaStar η c x₀ t) (sola η c x₀ t) -
        Matrix.vecMulVec (solb η x₀ t) (solbStar η x₀ t)) j k) x₀ := by
  rw [show (fun x ↦ solA η c x t j k) = fun x ↦
      (solaStar η c x t j * sola η c x t k + solb η x t j * solbStar η x t k) /
        ((η j + η k : ℝ) : ℂ) from funext fun x ↦ solA_apply c hη_pos x t j k]
  convert (((hasDerivAt_solaStar_x η c x₀ t j).mul (hasDerivAt_sola_x η c x₀ t k)).add
    ((hasDerivAt_solb_x η x₀ t j).mul (hasDerivAt_solbStar_x η x₀ t k))).div_const
    ((η j + η k : ℝ) : ℂ) using 1
  have hne : (η j : ℂ) + (η k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hη_pos j) (hη_pos k)))
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, solLam_mulVec_apply]
  push_cast; field_simp [hne]; ring

private lemma hasDerivAt_solA_t {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_pos : ∀ j, 0 < η j) (x t₀ : ℝ) (j k : Fin N) :
    HasDerivAt (fun t ↦ solA η c x t j k)
      (((2 * Complex.I) • ((Matrix.vecMulVec (solaStar η c x t₀) (sola η c x t₀) -
        Matrix.vecMulVec (solb η x t₀) (solbStar η x t₀)) * solLam η -
        solLam η * (Matrix.vecMulVec (solaStar η c x t₀) (sola η c x t₀) -
          Matrix.vecMulVec (solb η x t₀) (solbStar η x t₀)))) j k) t₀ := by
  rw [show (fun t ↦ solA η c x t j k) = fun t ↦
      (solaStar η c x t j * sola η c x t k + solb η x t j * solbStar η x t k) /
        ((η j + η k : ℝ) : ℂ) from funext fun t ↦ solA_apply c hη_pos x t j k]
  convert (((hasDerivAt_solaStar_t η c x t₀ j).mul (hasDerivAt_sola_t η c x t₀ k)).add
    ((hasDerivAt_solb_t η x t₀ j).mul (hasDerivAt_solbStar_t η x t₀ k))).div_const
    ((η j + η k : ℝ) : ℂ) using 1
  have hne : (η j : ℂ) + (η k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hη_pos j) (hη_pos k)))
  rw [solLam_sq_mulVec_apply, solLam_sq_mulVec_apply, solLam_sq_mulVec_apply,
    solLam_sq_mulVec_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMulVec_apply, solLam]
  push_cast; field_simp [hne]; ring

private lemma differentiableAt_solB_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) (j k : Fin N) :
    DifferentiableAt ℝ (fun x ↦ solB η c x t j k) x₀ :=
  (contDiff_matrix_inv (fun a b ↦ contDiff_const.mul
    ((contDiff_solitonMatrix η c a b).comp (contDiff_id.prodMk (contDiff_const (c := t)))))
    (fun x ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (solA_isUnit c hη_inj hη_pos x t)).ne_zero)
    j k).differentiable (by simp) x₀

private lemma differentiableAt_solB_t {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t₀ : ℝ) (j k : Fin N) :
    DifferentiableAt ℝ (fun t ↦ solB η c x t j k) t₀ :=
  (contDiff_matrix_inv (fun a b ↦ contDiff_const.mul
    ((contDiff_solitonMatrix η c a b).comp ((contDiff_const (c := x)).prodMk contDiff_id)))
    (fun t ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (solA_isUnit c hη_inj hη_pos x t)).ne_zero)
    j k).differentiable (by simp) t₀

private lemma hasDerivAt_dot_bilinear {n : ℕ} {u v : ℝ → Fin n → ℂ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℂ} {u' v' : Fin n → ℂ} (M' : Matrix (Fin n) (Fin n) ℂ)
    {s₀ : ℝ} (hu : ∀ j, HasDerivAt (fun s ↦ u s j) (u' j) s₀)
    (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) s₀)
    (hM : ∀ j k, HasDerivAt (fun s ↦ M s j k) (M' j k) s₀) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (M s *ᵥ v s))
      (u' ⬝ᵥ (M s₀ *ᵥ v s₀) + u s₀ ⬝ᵥ (M s₀ *ᵥ v') + u s₀ ⬝ᵥ (M' *ᵥ v s₀)) s₀ := by
  rw [show (fun s ↦ u s ⬝ᵥ (M s *ᵥ v s)) =
      fun s ↦ ∑ j : Fin n, ∑ k : Fin n, u s j * M s j k * v s k from
    funext fun s ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]]
  convert HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
    ((hu j).mul (hM j k)).mul (hv k) using 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_solB_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) (j k : Fin N) :
    HasDerivAt (fun x ↦ solB η c x t j k)
      (-(solB η c x₀ t *
          (Matrix.vecMulVec (solaStar η c x₀ t) (sola η c x₀ t) -
            Matrix.vecMulVec (solb η x₀ t) (solbStar η x₀ t)) * solB η c x₀ t) j k) x₀ :=
  hasDerivAt_matrix_inv (hasDerivAt_solA_x c hη_pos x₀ t)
    (differentiableAt_solB_x c hη_inj hη_pos x₀ t) (fun x ↦ solA_isUnit c hη_inj hη_pos x t) j k

private lemma hasDerivAt_solB_t {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t₀ : ℝ) (j k : Fin N) :
    HasDerivAt (fun t ↦ solB η c x t j k)
      (-(solB η c x t₀ *
          ((2 * Complex.I) • ((Matrix.vecMulVec (solaStar η c x t₀) (sola η c x t₀) -
            Matrix.vecMulVec (solb η x t₀) (solbStar η x t₀)) * solLam η -
            solLam η * (Matrix.vecMulVec (solaStar η c x t₀) (sola η c x t₀) -
              Matrix.vecMulVec (solb η x t₀) (solbStar η x t₀)))) * solB η c x t₀) j k) t₀ :=
  hasDerivAt_matrix_inv (hasDerivAt_solA_t c hη_pos x t₀)
    (differentiableAt_solB_t c hη_inj hη_pos x t₀) (fun t ↦ solA_isUnit c hη_inj hη_pos x t) j k

private lemma hasDerivAt_solAlpha_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ solAlpha η c x t) (2 * solf η c x₀ t * solg η c x₀ t) x₀ := by
  have h := hasDerivAt_dot_bilinear
    (-(solB η c x₀ t * (Matrix.vecMulVec (solaStar η c x₀ t) (sola η c x₀ t) -
        Matrix.vecMulVec (solb η x₀ t) (solbStar η x₀ t)) * solB η c x₀ t))
    (hasDerivAt_sola_x η c x₀ t) (hasDerivAt_solaStar_x η c x₀ t)
    (hasDerivAt_solB_x c hη_inj hη_pos x₀ t)
  change HasDerivAt (fun x ↦ sola η c x t ⬝ᵥ (solB η c x t *ᵥ solaStar η c x t)) _ x₀
  convert h using 1
  have hcomm := congrArg (fun M ↦ sola η c x₀ t ⬝ᵥ (M *ᵥ solaStar η c x₀ t))
    (solLam_mul_solB_add c hη_inj hη_pos x₀ t)
  rw [dot_solLam_comm, Matrix.add_mulVec, dotProduct_add,
    dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at hcomm
  rw [sola_comm_solLam_mulVec, mulVec_solLam_comm]
  simp only [Matrix.neg_mulVec, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec,
    dotProduct_neg, dotProduct_sub, dot_mul_vecMulVec_mul]
  change 2 * solf η c x₀ t * solg η c x₀ t =
    sola η c x₀ t ⬝ᵥ ((solLam η * solB η c x₀ t) *ᵥ solaStar η c x₀ t) +
      sola η c x₀ t ⬝ᵥ ((solB η c x₀ t * solLam η) *ᵥ solaStar η c x₀ t) +
      -(solAlpha η c x₀ t * solAlpha η c x₀ t - solf η c x₀ t * solg η c x₀ t)
  rw [hcomm]; change 2 * solf η c x₀ t * solg η c x₀ t =
    solAlpha η c x₀ t * solAlpha η c x₀ t + solf η c x₀ t * solg η c x₀ t +
      -(solAlpha η c x₀ t * solAlpha η c x₀ t - solf η c x₀ t * solg η c x₀ t); ring

private lemma hasDerivAt_solBeta_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ solBeta η c x t) (-(2 * solf η c x₀ t * solg η c x₀ t)) x₀ := by
  have h := hasDerivAt_dot_bilinear
    (-(solB η c x₀ t * (Matrix.vecMulVec (solaStar η c x₀ t) (sola η c x₀ t) -
        Matrix.vecMulVec (solb η x₀ t) (solbStar η x₀ t)) * solB η c x₀ t))
    (hasDerivAt_solbStar_x η x₀ t) (hasDerivAt_solb_x η x₀ t)
    (hasDerivAt_solB_x c hη_inj hη_pos x₀ t)
  change HasDerivAt (fun x ↦ solbStar η x t ⬝ᵥ (solB η c x t *ᵥ solb η x t)) _ x₀
  convert h using 1
  have hcomm := congrArg (fun M ↦ solbStar η x₀ t ⬝ᵥ (M *ᵥ solb η x₀ t))
    (solLam_mul_solB_add c hη_inj hη_pos x₀ t)
  rw [dot_solLam_comm, Matrix.add_mulVec, dotProduct_add,
    dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at hcomm
  rw [show (fun j ↦ -(solLam η *ᵥ solbStar η x₀ t) j) = -(solLam η *ᵥ solbStar η x₀ t) from rfl,
    show (fun j ↦ -(solLam η *ᵥ solb η x₀ t) j) = -(solLam η *ᵥ solb η x₀ t) from rfl,
    neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, sola_comm_solLam_mulVec, mulVec_solLam_comm]
  simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mulVec, dotProduct_sub, dot_mul_vecMulVec_mul]
  change _ = solg η c x₀ t * solf η c x₀ t + solBeta η c x₀ t * solBeta η c x₀ t at hcomm
  change -(2 * solf η c x₀ t * solg η c x₀ t) =
    -(solbStar η x₀ t ⬝ᵥ ((solLam η * solB η c x₀ t) *ᵥ solb η x₀ t)) +
      -(solbStar η x₀ t ⬝ᵥ ((solB η c x₀ t * solLam η) *ᵥ solb η x₀ t)) +
      -(solg η c x₀ t * solf η c x₀ t - solBeta η c x₀ t * solBeta η c x₀ t)
  linear_combination hcomm

lemma hasDerivAt_solf_x {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ solf η c x t)
      (solfLB η c x₀ t - solfBL η c x₀ t +
        (solBeta η c x₀ t - solAlpha η c x₀ t) * solf η c x₀ t) x₀ := by
  have h := hasDerivAt_dot_bilinear
    (-(solB η c x₀ t * (Matrix.vecMulVec (solaStar η c x₀ t) (sola η c x₀ t) -
        Matrix.vecMulVec (solb η x₀ t) (solbStar η x₀ t)) * solB η c x₀ t))
    (hasDerivAt_sola_x η c x₀ t) (hasDerivAt_solb_x η x₀ t)
    (hasDerivAt_solB_x c hη_inj hη_pos x₀ t)
  change HasDerivAt (fun x ↦ sola η c x t ⬝ᵥ (solB η c x t *ᵥ solb η x t)) _ x₀
  convert h using 1
  change _ = _ + sola η c x₀ t ⬝ᵥ (solB η c x₀ t *ᵥ (-(solLam η *ᵥ solb η x₀ t))) + _
  rw [Matrix.mulVec_neg, dotProduct_neg, sola_comm_solLam_mulVec, mulVec_solLam_comm]
  simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mulVec, dotProduct_sub, dot_mul_vecMulVec_mul]
  change solfLB η c x₀ t - solfBL η c x₀ t +
      (solBeta η c x₀ t - solAlpha η c x₀ t) * solf η c x₀ t =
    solfLB η c x₀ t + -solfBL η c x₀ t +
      -(solAlpha η c x₀ t * solf η c x₀ t - solf η c x₀ t * solBeta η c x₀ t)
  ring

lemma hasDerivAt_solf_xx {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x₀ t : ℝ) :
    HasDerivAt
      (fun x ↦ solfLB η c x t - solfBL η c x t +
        (solBeta η c x t - solAlpha η c x t) * solf η c x t)
      (sola η c x₀ t ⬝ᵥ ((solLam η * solLam η * solB η c x₀ t) *ᵥ solb η x₀ t) +
        sola η c x₀ t ⬝ᵥ ((solB η c x₀ t * (solLam η * solLam η)) *ᵥ solb η x₀ t) -
        2 * (sola η c x₀ t ⬝ᵥ ((solLam η * solB η c x₀ t * solLam η) *ᵥ solb η x₀ t)) -
        (sola η c x₀ t ⬝ᵥ ((solLam η * solB η c x₀ t) *ᵥ solaStar η c x₀ t)) * solf η c x₀ t +
        solfLB η c x₀ t * solBeta η c x₀ t + solAlpha η c x₀ t * solfBL η c x₀ t -
        solf η c x₀ t * (solbStar η x₀ t ⬝ᵥ ((solB η c x₀ t * solLam η) *ᵥ solb η x₀ t)) -
        4 * solf η c x₀ t ^ 2 * solg η c x₀ t +
        (solBeta η c x₀ t - solAlpha η c x₀ t) *
          (solfLB η c x₀ t - solfBL η c x₀ t +
            (solBeta η c x₀ t - solAlpha η c x₀ t) * solf η c x₀ t)) x₀ := by
  have hL_a : ∀ j, HasDerivAt (fun x ↦ (solLam η *ᵥ sola η c x t) j)
      (((solLam η * solLam η) *ᵥ sola η c x₀ t) j) x₀ := fun j ↦ by
    rw [show (fun x ↦ (solLam η *ᵥ sola η c x t) j) = fun x ↦ (η j : ℂ) * sola η c x t j from
      funext fun x ↦ solLam_mulVec_apply η _ j]
    convert (hasDerivAt_sola_x η c x₀ t j).const_mul (η j : ℂ) using 1
    rw [solLam_sq_mulVec_apply, solLam_mulVec_apply, sq, mul_assoc]
  have hL_b : ∀ j, HasDerivAt (fun x ↦ (solLam η *ᵥ solb η x t) j)
      (-((solLam η * solLam η) *ᵥ solb η x₀ t) j) x₀ := fun j ↦ by
    rw [show (fun x ↦ (solLam η *ᵥ solb η x t) j) = fun x ↦ (η j : ℂ) * solb η x t j from
      funext fun x ↦ solLam_mulVec_apply η _ j]
    convert (hasDerivAt_solb_x η x₀ t j).const_mul (η j : ℂ) using 1
    rw [solLam_sq_mulVec_apply, solLam_mulVec_apply, sq]; ring
  let M' : Matrix (Fin N) (Fin N) ℂ :=
    -(solB η c x₀ t * (Matrix.vecMulVec (solaStar η c x₀ t) (sola η c x₀ t) -
        Matrix.vecMulVec (solb η x₀ t) (solbStar η x₀ t)) * solB η c x₀ t)
  have hLB : HasDerivAt (fun x ↦ solfLB η c x t)
      (((solLam η * solLam η) *ᵥ sola η c x₀ t) ⬝ᵥ (solB η c x₀ t *ᵥ solb η x₀ t) -
        (solLam η *ᵥ sola η c x₀ t) ⬝ᵥ (solB η c x₀ t *ᵥ (solLam η *ᵥ solb η x₀ t)) -
        (sola η c x₀ t ⬝ᵥ ((solLam η * solB η c x₀ t) *ᵥ solaStar η c x₀ t)) * solf η c x₀ t +
        solfLB η c x₀ t * solBeta η c x₀ t) x₀ := by
    rw [show (fun x ↦ solfLB η c x t) =
        fun x ↦ (solLam η *ᵥ sola η c x t) ⬝ᵥ (solB η c x t *ᵥ solb η x t) from
      funext fun x ↦ by rw [solfLB, sola_comm_solLam_mulVec]]
    convert hasDerivAt_dot_bilinear M' hL_a (hasDerivAt_solb_x η x₀ t)
      (hasDerivAt_solB_x c hη_inj hη_pos x₀ t) using 1
    change _ = _ +
      (solLam η *ᵥ sola η c x₀ t) ⬝ᵥ (solB η c x₀ t *ᵥ (-(solLam η *ᵥ solb η x₀ t))) + _
    rw [Matrix.mulVec_neg, dotProduct_neg]
    simp only [M', Matrix.neg_mulVec, dotProduct_neg, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mulVec, dotProduct_sub]
    rw [dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul, sola_comm_solLam_mulVec,
      sola_comm_solLam_mulVec, sola_comm_solLam_mulVec]
    simp only [solfLB, solf, solBeta]; ring
  have hBL : HasDerivAt (fun x ↦ solfBL η c x t)
      ((solLam η *ᵥ sola η c x₀ t) ⬝ᵥ (solB η c x₀ t *ᵥ (solLam η *ᵥ solb η x₀ t)) -
        sola η c x₀ t ⬝ᵥ (solB η c x₀ t *ᵥ ((solLam η * solLam η) *ᵥ solb η x₀ t)) -
        solAlpha η c x₀ t * solfBL η c x₀ t +
        solf η c x₀ t * (solbStar η x₀ t ⬝ᵥ ((solB η c x₀ t * solLam η) *ᵥ solb η x₀ t))) x₀ := by
    rw [show (fun x ↦ solfBL η c x t) =
        fun x ↦ sola η c x t ⬝ᵥ (solB η c x t *ᵥ (solLam η *ᵥ solb η x t)) from
      funext fun x ↦ by rw [solfBL, mulVec_solLam_comm]]
    convert hasDerivAt_dot_bilinear M' (hasDerivAt_sola_x η c x₀ t) hL_b
      (hasDerivAt_solB_x c hη_inj hη_pos x₀ t) using 1
    change _ = _ +
      sola η c x₀ t ⬝ᵥ (solB η c x₀ t *ᵥ (-((solLam η * solLam η) *ᵥ solb η x₀ t))) + _
    rw [Matrix.mulVec_neg, dotProduct_neg]
    simp only [M', Matrix.neg_mulVec, dotProduct_neg, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mulVec, dotProduct_sub]
    rw [dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul, mulVec_solLam_comm,
      mulVec_solLam_comm, mulVec_solLam_comm]
    simp only [solfBL, solf, solAlpha]; ring
  convert (hLB.sub hBL).add (((hasDerivAt_solBeta_x c hη_inj hη_pos x₀ t).sub
    (hasDerivAt_solAlpha_x c hη_inj hη_pos x₀ t)).mul
    (hasDerivAt_solf_x c hη_inj hη_pos x₀ t)) using 1
  dsimp only [Pi.sub_apply]
  rw [← Matrix.mulVec_mulVec (v := sola η c x₀ t), sola_comm_solLam_mulVec,
    sola_comm_solLam_mulVec, sola_comm_solLam_mulVec, mulVec_solLam_comm,
    Matrix.mulVec_mulVec (v := solb η x₀ t)]
  simp only [Matrix.mul_assoc]; ring

private lemma hasDerivAt_solf_t {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t₀ : ℝ) :
    HasDerivAt (fun t ↦ solf η c x t)
      ((2 * Complex.I) *
        (sola η c x t₀ ⬝ᵥ ((solLam η * solLam η * solB η c x t₀) *ᵥ solb η x t₀) +
          sola η c x t₀ ⬝ᵥ ((solB η c x t₀ * (solLam η * solLam η)) *ᵥ solb η x t₀) -
          solAlpha η c x t₀ * solfLB η c x t₀ +
          solf η c x t₀ * (solbStar η x t₀ ⬝ᵥ ((solLam η * solB η c x t₀) *ᵥ solb η x t₀)) +
          (sola η c x t₀ ⬝ᵥ ((solB η c x t₀ * solLam η) *ᵥ solaStar η c x t₀)) * solf η c x t₀ -
          solfBL η c x t₀ * solBeta η c x t₀)) t₀ := by
  let M' : Matrix (Fin N) (Fin N) ℂ :=
    -(solB η c x t₀ * ((2 * Complex.I) •
        ((Matrix.vecMulVec (solaStar η c x t₀) (sola η c x t₀) -
          Matrix.vecMulVec (solb η x t₀) (solbStar η x t₀)) * solLam η -
          solLam η * (Matrix.vecMulVec (solaStar η c x t₀) (sola η c x t₀) -
            Matrix.vecMulVec (solb η x t₀) (solbStar η x t₀)))) * solB η c x t₀)
  have h := hasDerivAt_dot_bilinear M' (hasDerivAt_sola_t η c x t₀) (hasDerivAt_solb_t η x t₀)
    (hasDerivAt_solB_t c hη_inj hη_pos x t₀)
  change HasDerivAt (fun t ↦ sola η c x t ⬝ᵥ (solB η c x t *ᵥ solb η x t)) _ t₀
  convert h using 1
  have h1 : ((2 * Complex.I) • ((solLam η * solLam η) *ᵥ sola η c x t₀)) ⬝ᵥ
      (solB η c x t₀ *ᵥ solb η x t₀) = (2 * Complex.I) *
        (sola η c x t₀ ⬝ᵥ ((solLam η * solLam η * solB η c x t₀) *ᵥ solb η x t₀)) := by
    rw [smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec (v := sola η c x t₀),
      sola_comm_solLam_mulVec, sola_comm_solLam_mulVec, Matrix.mul_assoc]
  have h2 : sola η c x t₀ ⬝ᵥ (solB η c x t₀ *ᵥ
      ((2 * Complex.I) • ((solLam η * solLam η) *ᵥ solb η x t₀))) = (2 * Complex.I) *
        (sola η c x t₀ ⬝ᵥ ((solB η c x t₀ * (solLam η * solLam η)) *ᵥ solb η x t₀)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]
  change _ = ((2 * Complex.I) • ((solLam η * solLam η) *ᵥ sola η c x t₀)) ⬝ᵥ
      (solB η c x t₀ *ᵥ solb η x t₀) + sola η c x t₀ ⬝ᵥ
      (solB η c x t₀ *ᵥ ((2 * Complex.I) • ((solLam η * solLam η) *ᵥ solb η x t₀))) + _
  rw [h1, h2]
  simp only [M', Matrix.neg_mulVec, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
    dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hsub : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      solB η c x t₀ * (X - Y) * solB η c x t₀ =
        solB η c x t₀ * X * solB η c x t₀ - solB η c x t₀ * Y * solB η c x t₀ := fun X Y ↦ by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hvec_r : ∀ u v : Fin N → ℂ,
      Matrix.vecMulVec u v * solLam η = Matrix.vecMulVec u (solLam η *ᵥ v) := fun u v ↦ by
    ext j k; simp [solLam, Matrix.mul_diagonal, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal,
      mul_comm, mul_left_comm]
  have hvec_l : ∀ u v : Fin N → ℂ,
      solLam η * Matrix.vecMulVec u v = Matrix.vecMulVec (solLam η *ᵥ u) v := fun u v ↦ by
    ext j k
    simp [solLam, Matrix.diagonal_mul, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal, mul_assoc]
  rw [hsub]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub, hvec_r, hvec_l,
    dot_mul_vecMulVec_mul, sola_comm_solLam_mulVec, mulVec_solLam_comm]
  change (2 * Complex.I) * _ = _
  simp only [solAlpha, solBeta, solf, solfLB, solfBL]; ring

private lemma solf_pde_identity {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (x t : ℝ) :
    Complex.I * deriv (fun s ↦ solf η c x s) t +
      iteratedDeriv 2 (fun y ↦ solf η c y t) x + 8 * (solf η c x t ^ 2 * solg η c x t) = 0 := by
  have h1 := solfLB_add_solfBL c hη_inj hη_pos x t
  have h2 : sola η c x t ⬝ᵥ ((solLam η * solB η c x t) *ᵥ solaStar η c x t) +
      sola η c x t ⬝ᵥ ((solB η c x t * solLam η) *ᵥ solaStar η c x t) =
      solAlpha η c x t ^ 2 + solf η c x t * solg η c x t := by
    have h := congrArg (fun M ↦ sola η c x t ⬝ᵥ (M *ᵥ solaStar η c x t))
      (solLam_mul_solB_add c hη_inj hη_pos x t)
    rw [dot_solLam_comm, Matrix.add_mulVec, dotProduct_add,
      dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at h
    rw [h]; change solAlpha η c x t * solAlpha η c x t + solf η c x t * solg η c x t = _; ring
  have h3 : solbStar η x t ⬝ᵥ ((solLam η * solB η c x t) *ᵥ solb η x t) +
      solbStar η x t ⬝ᵥ ((solB η c x t * solLam η) *ᵥ solb η x t) =
      solf η c x t * solg η c x t + solBeta η c x t ^ 2 := by
    have h := congrArg (fun M ↦ solbStar η x t ⬝ᵥ (M *ᵥ solb η x t))
      (solLam_mul_solB_add c hη_inj hη_pos x t)
    rw [dot_solLam_comm, Matrix.add_mulVec, dotProduct_add,
      dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at h
    rw [h]; change solg η c x t * solf η c x t + solBeta η c x t * solBeta η c x t = _; ring
  have h4 : sola η c x t ⬝ᵥ ((solLam η * solLam η * solB η c x t) *ᵥ solb η x t) +
      2 * (sola η c x t ⬝ᵥ ((solLam η * solB η c x t * solLam η) *ᵥ solb η x t)) +
      sola η c x t ⬝ᵥ ((solB η c x t * (solLam η * solLam η)) *ᵥ solb η x t) =
      (sola η c x t ⬝ᵥ ((solLam η * solB η c x t) *ᵥ solaStar η c x t)) * solf η c x t +
        solfLB η c x t * solBeta η c x t + solAlpha η c x t * solfBL η c x t +
        solf η c x t * (solbStar η x t ⬝ᵥ ((solB η c x t * solLam η) *ᵥ solb η x t)) := by
    have hL := congrArg (fun M ↦ sola η c x t ⬝ᵥ ((solLam η * M) *ᵥ solb η x t))
      (solLam_mul_solB_add c hη_inj hη_pos x t)
    have hR := congrArg (fun M ↦ sola η c x t ⬝ᵥ ((M * solLam η) *ᵥ solb η x t))
      (solLam_mul_solB_add c hη_inj hη_pos x t)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add] at hL hR
    simp_rw [← sola_comm_solLam_mulVec] at hL
    rw [dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at hL
    simp_rw [sola_comm_solLam_mulVec] at hL
    simp_rw [← mulVec_solLam_comm] at hR
    rw [dot_mul_vecMulVec_mul, dot_mul_vecMulVec_mul] at hR
    simp_rw [mulVec_solLam_comm] at hR
    simp only [Matrix.mul_assoc, solf, solfLB, solfBL, solAlpha, solBeta] at hL hR ⊢
    linear_combination hL + hR
  have hderiv_x : deriv (fun y ↦ solf η c y t) =
      fun y ↦ solfLB η c y t - solfBL η c y t +
        (solBeta η c y t - solAlpha η c y t) * solf η c y t :=
    funext fun y ↦ (hasDerivAt_solf_x c hη_inj hη_pos y t).deriv
  rw [(hasDerivAt_solf_t c hη_inj hη_pos x t).deriv, iteratedDeriv_succ, iteratedDeriv_one,
    hderiv_x, (hasDerivAt_solf_xx c hη_inj hη_pos x t).deriv]
  have hterm : ∀ Z : ℂ, Complex.I * (2 * Complex.I * Z) = -2 * Z := fun Z ↦ by
    calc Complex.I * (2 * Complex.I * Z) = 2 * Complex.I ^ 2 * Z := by ring
      _ = -2 * Z := by rw [Complex.I_sq]; ring
  rw [hterm]
  linear_combination -h4 + (solAlpha η c x t + solBeta η c x t) * h1 -
    2 * solf η c x t * h2 - 2 * solf η c x t * h3

/-- The reflectionless $N$-breather `nSoliton η c` is a classical solution of the full-line
focusing cubic nonlinear Schrödinger equation $i u_t + u_{xx} + 2|u|^2 u = 0$. -/
theorem nSoliton_isFullLineFocusingNLSSolution {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) :
    IsFullLineFocusingNLSSolution (nSoliton η c) := by
  rw [isFullLineFocusingNLSSolution_iff]
  have hcd := nSoliton_contDiff c hη_inj hη_pos
  refine ⟨fun t x ↦ ?_, fun t ↦ ?_, fun t x ↦ ?_⟩
  · exact (hcd.differentiable (by simp)).differentiableAt.comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  · exact (hcd.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  · have hEq_s : (fun s ↦ nSoliton η c x s) = fun s ↦ -2 * solf η c x s :=
      funext fun s ↦ nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos x s
    have hEq_y : (fun y ↦ nSoliton η c y t) = fun y ↦ -2 * solf η c y t :=
      funext fun y ↦ nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos y t
    have hds : deriv (fun s ↦ nSoliton η c x s) t = -2 * deriv (fun s ↦ solf η c x s) t := by
      rw [hEq_s]; exact deriv_const_mul _ (hasDerivAt_solf_t c hη_inj hη_pos x t).differentiableAt
    have hd1 : deriv (fun y ↦ nSoliton η c y t) = fun y ↦ -2 * deriv (fun z ↦ solf η c z t) y :=
      funext fun y ↦ by
        rw [hEq_y]
        exact deriv_const_mul _ (hasDerivAt_solf_x c hη_inj hη_pos y t).differentiableAt
    have hdiff_d1 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ solf η c z t) y) x := by
      rw [show (fun y ↦ deriv (fun z ↦ solf η c z t) y) = fun y ↦
          solfLB η c y t - solfBL η c y t +
            (solBeta η c y t - solAlpha η c y t) * solf η c y t from
        funext fun y ↦ (hasDerivAt_solf_x c hη_inj hη_pos y t).deriv]
      exact (hasDerivAt_solf_xx c hη_inj hη_pos x t).differentiableAt
    have hd2 : iteratedDeriv 2 (fun y ↦ nSoliton η c y t) x =
        -2 * iteratedDeriv 2 (fun y ↦ solf η c y t) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact deriv_const_mul _ hdiff_d1
    have hnorm : ((2 * ‖nSoliton η c x t‖ ^ 2 : ℝ) : ℂ) * nSoliton η c x t =
        -2 * (8 * (solf η c x t ^ 2 * solg η c x t)) := by
      rw [nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos x t, norm_mul, norm_neg,
        (by norm_num : ‖(2 : ℂ)‖ = 2), mul_pow, ← Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.mul_conj,
        ← Complex.star_def, ← solg_eq_star_solf c hη_inj hη_pos x t]
      push_cast; ring
    rw [hds, hd2, hnorm]
    linear_combination -2 * solf_pde_identity c hη_inj hη_pos x t


end Papers.arxiv_2611_11230
