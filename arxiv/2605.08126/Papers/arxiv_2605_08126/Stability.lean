module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, "Study of Rota-Baxter
   Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures, and Applications to
   Sliding Mode Control", arXiv:2605.08126, https://arxiv.org/abs/2605.08126. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2605_08126.Defs
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Lyapunov–Krasovskii Stability, BMI/LMI Equivalences, and $\mathcal{L}_2$-Gain

This module formalizes Section 5 of Marwa Ennaceur, *"Study of Rota-Baxter Operators in Matrix
$C^*$-Algebras Motivated by Toeplitz Structures, and Applications to Sliding Mode Control"*
(`arXiv:2605.08126`), under standard Lean axioms: equivalent control vs. closed-loop dynamics
(`Remark 5.1`), oblique sliding projection and manifold invariance (`Remark 5.2`), telescoping of
`lyapunovKrasovskii` and the supply quadratic form (`Remark 5.3`), Schur BMI equivalence,
asymptotic stability, and cumulative/infinite-horizon $\mathcal{L}_2$-gain (`Theorem 5.4`),
tractable LMI congruence and trial-point small-gain feasibility (`Remarks 5.7, 5.9`), and
Rota–Baxter deformed specializations.

## Main declarations

- `Papers.arxiv_2605_08126.linearRegimeA`,
  `Papers.arxiv_2605_08126.equivControlLaw_sub_eq_reducedStep`,
  `Papers.arxiv_2605_08126.closedLoopStep_eq_reducedStep_on_manifold`
- `Papers.arxiv_2605_08126.mul_slidingProj_eq_zero`,
  `Papers.arxiv_2605_08126.slidingProj_mul_self`,
  `Papers.arxiv_2605_08126.slidingSurface_succ_eq_zero_of_isReducedTrajectory`
- `Papers.arxiv_2605_08126.lyapunovDelay_sum_telescope`,
  `Papers.arxiv_2605_08126.lyapunovSupplyJ_eq_quadratic_rawBMIMatrix`,
  `Papers.arxiv_2605_08126.lyapunovDelta_eq_quadratic_rawBMILeadingMatrix_of_zero`
- `Papers.arxiv_2605_08126.posDef_neg_schurBMIMatrix_iff`,
  `Papers.arxiv_2605_08126.tendsto_zero_of_schurBMIMatrix`,
  `Papers.arxiv_2605_08126.cumulative_l2_gain_bound_of_schurBMIMatrix`,
  `Papers.arxiv_2605_08126.summable_and_l2_gain_of_zero_init_of_schurBMIMatrix`
- `Papers.arxiv_2605_08126.lmiCongruenceSigma_transpose_mul_schurBMIMatrix_mul`,
  `Papers.arxiv_2605_08126.tractableLMI_recovery_posDef_and_equiv`,
  `Papers.arxiv_2605_08126.tractableLMI_trialPoint_posDef`,
  `Papers.arxiv_2605_08126.tractableLMI_half_posDef`
- `Papers.arxiv_2605_08126.rotaBaxter_tractableLMI_asymptotic_stability`,
  `Papers.arxiv_2605_08126.rotaBaxter_tractableLMI_l2_gain`

## Source correspondence

- `main.tex` (`arXiv:2605.08126`), Section 5
  (`\label{sec:stability}`, lines 1152–1515): `\label{eq:reduced}`, `\label{rem:conservatism}`.

## Formalization Notes

None in Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08126

open scoped InnerProductSpace Matrix

private lemma eucMulVec_neg {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : eucMulVec (-M) x = -eucMulVec M x := by
  ext i; simp [Matrix.neg_mulVec]

private lemma eucMulVec_add_left {m n : Type*} [Fintype n] (M N : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : eucMulVec (M + N) x = eucMulVec M x + eucMulVec N x := by
  ext i; simp [Matrix.add_mulVec]

private lemma eucMulVec_sub_left {m n : Type*} [Fintype n] (M N : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : eucMulVec (M - N) x = eucMulVec M x - eucMulVec N x := by
  ext i; simp [Matrix.sub_mulVec]

private lemma eucMulVec_smul_left {m n : Type*} [Fintype n] (c : ℝ) (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : eucMulVec (c • M) x = c • eucMulVec M x := by
  ext i; simp [Matrix.smul_mulVec]

private lemma eucMulVec_one {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) : eucMulVec (1 : Matrix n n ℝ) x = x := by ext i; simp

private lemma eucMulVec_mul {l m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix l m ℝ) (N : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec (M * N) x = eucMulVec M (eucMulVec N x) := by ext i; simp [Matrix.mulVec_mulVec]

private lemma inner_eucMulVec_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪u, eucMulVec M v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp [mul_comm]

private lemma norm_sq_eq_dotProduct {m : Type*} [Fintype m] (u : EuclideanSpace ℝ m) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp [sq]

private lemma satScalar_zero (φ : ℝ) : satScalar φ 0 = 0 := by
  rw [satScalar_def]; split_ifs with h1 h2; · simp
  · exact (lt_irrefl 0 h2).elim
  · rfl

private lemma satEuclidean_zero {m : Type*} (φ : ℝ) :
    satEuclidean φ (0 : EuclideanSpace ℝ m) = 0 := by ext i; simp [satScalar_zero]

private lemma satEuclidean_eq_inv_smul_of_norm_le {m : Type*} [Fintype m] {φ : ℝ}
    (hφ : 0 < φ) {s : EuclideanSpace ℝ m} (hs : ‖s‖ ≤ φ) :
    satEuclidean φ s = φ⁻¹ • s := by
  rw [eq_comm, inv_smul_eq_iff₀ hφ.ne']
  ext i
  have hi : |s i| ≤ φ :=
    (Real.norm_eq_abs (s i)).symm.trans_le ((PiLp.norm_apply_le s i).trans hs)
  simp [satScalar_def, hi, mul_div_cancel₀ _ hφ.ne']

private lemma isHermitian_transpose_real {n : Type*} {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by simpa using hM.eq

private lemma posDef_mul_inv_cancel {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma posDef_inv_mul_cancel {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma posDef_inv_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M⁻¹⁻¹ = M := by
  let _ := hM.isUnit.invertible; exact Matrix.inv_inv_of_invertible M

private lemma inner_eucMulVec_nonneg_of_posDef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ n) : 0 ≤ ⟪v, eucMulVec M v⟫_ℝ := by
  rw [inner_eucMulVec_eq_dotProduct]; simpa using hM.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma eq_zero_of_inner_eucMulVec_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ n} (hv : ⟪v, eucMulVec M v⟫_ℝ = 0) : v = 0 := by
  by_contra hne
  have hpos := hM.dotProduct_mulVec_pos (x := v.ofLp) (fun h0 ↦ hne (WithLp.ofLp_injective 2 h0))
  rw [star_trivial, ← inner_eucMulVec_eq_dotProduct, hv] at hpos; exact lt_irrefl 0 hpos

/-! ### 1. Equivalent Control vs. Linear-Regime Closed-Loop Dynamics -/

section EquivControl

/-- Linear-regime closed-loop state matrix $\hat{A} := A_P - B_P (K + \frac{\rho}{\phi} C)$. -/
def linearRegimeA {n m : Type*} [Fintype m]
    (AP : Matrix n n ℝ) (BP : Matrix n m ℝ) (K C : Matrix m n ℝ) (ρ φ : ℝ) : Matrix n n ℝ :=
  AP - BP * (K + (ρ / φ) • C)

theorem linearRegimeA_def {n m : Type*} [Fintype m]
    (AP : Matrix n n ℝ) (BP : Matrix n m ℝ) (K C : Matrix m n ℝ) (ρ φ : ℝ) :
    linearRegimeA AP BP K C ρ φ = AP - BP * (K + (ρ / φ) • C) := by rfl

section Steps

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Substituting `equivControlLaw` into $A_P x_k + A_{d,P} x_{k-\tau} + B_P u + D \delta_k$
recovers `reducedStep`. -/
theorem equivControlLaw_sub_eq_reducedStep [DecidableEq n] [DecidableEq m]
    (BP : Matrix n m ℝ) (C : Matrix m n ℝ) (AP AdP : Matrix n n ℝ) (D : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    eucMulVec AP xk + eucMulVec AdP xdelay +
        eucMulVec BP (equivControlLaw BP C AP AdP D xk xdelay δk) + eucMulVec D δk =
      reducedStep (reducedA BP C AP) (reducedAd BP C AdP) (reducedD BP C D) xk xdelay δk := by
  simp only [reducedStep_def, reducedA_def, reducedAd_def, reducedD_def, slidingProj_def,
    equivControlLaw_def, map_neg, map_add, Matrix.sub_mul, Matrix.one_mul, eucMulVec_sub_left,
    ← eucMulVec_mul, Matrix.mul_assoc]; abel

/-- Under admissible actuation ($C B_P$ invertible), `equivControlLaw` is the unique control input
keeping the next state on $\{x : C x = 0\}$. -/
theorem slidingSurface_step_eq_zero_iff_eq_equivControlLaw [DecidableEq m]
    {BP : Matrix n m ℝ} {C : Matrix m n ℝ} (hAdm : IsAdmissibleDeformation BP C)
    (AP AdP : Matrix n n ℝ) (D : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) (u : EuclideanSpace ℝ m) :
    slidingSurface C
        (eucMulVec AP xk + eucMulVec AdP xdelay + eucMulVec BP u + eucMulVec D δk) = 0 ↔
      u = equivControlLaw BP C AP AdP D xk xdelay δk := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hAdm)
  let z := eucMulVec AP xk + eucMulVec AdP xdelay + eucMulVec D δk
  have hsum : eucMulVec AP xk + eucMulVec AdP xdelay + eucMulVec BP u + eucMulVec D δk =
      z + eucMulVec BP u := by dsimp only [z]; abel
  rw [hsum, slidingSurface_def, map_add, ← eucMulVec_mul]
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have hu' := congrArg (eucMulVec (C * BP)⁻¹) (eq_neg_of_add_eq_zero_right hs)
    rwa [← eucMulVec_mul, Matrix.nonsing_inv_mul _ hdet, eucMulVec_one, map_neg,
      ← eucMulVec_mul, ← equivControlLaw_def] at hu'
  · rintro rfl
    rw [equivControlLaw_def, map_neg, ← eucMulVec_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, add_neg_cancel]

/-- Inside the boundary layer $\|C x_k\|_2 \le \phi$ with $\phi > 0$, `closedLoopStep` reduces to
linear evolution with state matrix `linearRegimeA`. -/
theorem closedLoopStep_eq_linearRegimeA_of_norm_le
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    {ρ φ : ℝ} (hφ : 0 < φ) (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p)
    (hs : ‖slidingSurface C xk‖ ≤ φ) :
    closedLoopStep AP AdP BP C K D ρ φ xk xdelay δk =
      eucMulVec (linearRegimeA AP BP K C ρ φ) xk + eucMulVec AdP xdelay + eucMulVec D δk := by
  rw [closedLoopStep_def, satEuclidean_eq_inv_smul_of_norm_le hφ hs, slidingSurface_def,
    linearRegimeA_def, Matrix.mul_add, Matrix.mul_smul, eucMulVec_sub_left, eucMulVec_sub_left,
    eucMulVec_add_left, eucMulVec_smul_left, map_smul, ← eucMulVec_mul, div_eq_mul_inv, mul_smul]
  abel

/-- On $\{x : C x = 0\}$, the saturation term vanishes in `closedLoopStep`. -/
theorem closedLoopStep_of_slidingSurface_eq_zero
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p)
    (hs : slidingSurface C xk = 0) :
    closedLoopStep AP AdP BP C K D ρ φ xk xdelay δk =
      eucMulVec (AP - BP * K) xk + eucMulVec AdP xdelay + eucMulVec D δk := by
  rw [closedLoopStep_def, hs, satEuclidean_zero, map_zero, smul_zero, sub_zero]

/-- On $\{x : C x = 0\}$, if `smcControlLaw` equals `equivControlLaw`, then `closedLoopStep`
coincides with `reducedStep`. -/
theorem closedLoopStep_eq_reducedStep_on_manifold [DecidableEq n] [DecidableEq m]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p)
    (hs : slidingSurface C xk = 0)
    (hLaw : smcControlLaw K C ρ φ xk = equivControlLaw BP C AP AdP D xk xdelay δk) :
    closedLoopStep AP AdP BP C K D ρ φ xk xdelay δk =
      reducedStep (reducedA BP C AP) (reducedAd BP C AdP) (reducedD BP C D) xk xdelay δk := by
  rw [smcControlLaw_def, hs, satEuclidean_zero, smul_zero, sub_zero] at hLaw
  rw [closedLoopStep_of_slidingSurface_eq_zero AP AdP BP C K D ρ φ xk xdelay δk hs,
    ← equivControlLaw_sub_eq_reducedStep BP C AP AdP D xk xdelay δk, ← hLaw, map_neg,
    eucMulVec_sub_left, eucMulVec_mul]; abel

end Steps

end EquivControl

/-! ### 2. Oblique Sliding Projection and Manifold Invariance -/

section SlidingProjection

section Algebraic

variable {m n p R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]
  {BP : Matrix n m R} {C : Matrix m n R}

/-- Under admissible actuation, $C \Pi = 0$ over any commutative ring. -/
theorem mul_slidingProj_eq_zero (hAdm : IsAdmissibleDeformation BP C) :
    C * slidingProj BP C = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hAdm)
  rw [slidingProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- Under admissible actuation, $\Pi B_P = 0$ over any commutative ring. -/
theorem slidingProj_mul_eq_zero (hAdm : IsAdmissibleDeformation BP C) :
    slidingProj BP C * BP = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isAdmissibleDeformation_iff.mp hAdm)
  calc slidingProj BP C * BP
      = BP - BP * ((C * BP)⁻¹ * (C * BP)) := by
          rw [slidingProj_def, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, sub_self]

/-- Under admissible actuation, $\Pi$ is idempotent ($\Pi^2 = \Pi$). -/
theorem slidingProj_mul_self (hAdm : IsAdmissibleDeformation BP C) :
    slidingProj BP C * slidingProj BP C = slidingProj BP C := by
  calc slidingProj BP C * slidingProj BP C
      = slidingProj BP C * (1 - BP * (C * BP)⁻¹ * C) := by rw [slidingProj_def]
    _ = slidingProj BP C - (slidingProj BP C * BP) * ((C * BP)⁻¹ * C) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = slidingProj BP C := by rw [slidingProj_mul_eq_zero hAdm, Matrix.zero_mul, sub_zero]

/-- `IsIdempotentElem` wrapper for `slidingProj` under admissible actuation. -/
theorem isIdempotentElem_slidingProj (hAdm : IsAdmissibleDeformation BP C) :
    IsIdempotentElem (slidingProj BP C) := slidingProj_mul_self hAdm

/-- Under admissible actuation, $C \bar{A} = 0$. -/
theorem mul_reducedA_eq_zero (hAdm : IsAdmissibleDeformation BP C) (AP : Matrix n n R) :
    C * reducedA BP C AP = 0 := by
  rw [reducedA_def, ← Matrix.mul_assoc, mul_slidingProj_eq_zero hAdm, Matrix.zero_mul]

/-- Under admissible actuation, $C \bar{A}_d = 0$. -/
theorem mul_reducedAd_eq_zero (hAdm : IsAdmissibleDeformation BP C) (AdP : Matrix n n R) :
    C * reducedAd BP C AdP = 0 := by
  rw [reducedAd_def, ← Matrix.mul_assoc, mul_slidingProj_eq_zero hAdm, Matrix.zero_mul]

/-- Under admissible actuation, $C \bar{D} = 0$. -/
theorem mul_reducedD_eq_zero (hAdm : IsAdmissibleDeformation BP C) (D : Matrix n p R) :
    C * reducedD BP C D = 0 := by
  rw [reducedD_def, ← Matrix.mul_assoc, mul_slidingProj_eq_zero hAdm, Matrix.zero_mul]

end Algebraic

section Trajectories

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
  {BP : Matrix n m ℝ} {C : Matrix m n ℝ}

/-- Every step of the reduced dynamics lands in $\{x : C x = 0\}$. -/
theorem slidingSurface_reducedStep_eq_zero (hAdm : IsAdmissibleDeformation BP C)
    (AP AdP : Matrix n n ℝ) (D : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    slidingSurface C
      (reducedStep (reducedA BP C AP) (reducedAd BP C AdP) (reducedD BP C D) xk xdelay δk) = 0 := by
  rw [slidingSurface_def, reducedStep_def, map_add, map_add, ← eucMulVec_mul, ← eucMulVec_mul,
    ← eucMulVec_mul, mul_reducedA_eq_zero hAdm, mul_reducedAd_eq_zero hAdm,
    mul_reducedD_eq_zero hAdm]; ext i; simp

/-- Along any reduced trajectory under admissible actuation, $s(k + 1) = C x(k + 1) = 0$. -/
theorem slidingSurface_succ_eq_zero_of_isReducedTrajectory (hAdm : IsAdmissibleDeformation BP C)
    {AP AdP : Matrix n n ℝ} {D : Matrix n p ℝ} {τ : ℕ}
    {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hTraj : IsReducedTrajectory (reducedA BP C AP) (reducedAd BP C AdP) (reducedD BP C D) τ x δ)
    (k : ℕ) : slidingSurface C (x ((k : ℤ) + 1)) = 0 := by
  rw [isReducedTrajectory_iff.mp hTraj k]
  exact slidingSurface_reducedStep_eq_zero hAdm AP AdP D (x k) (x ((k : ℤ) - τ)) (δ k)

/-- Positive invariance of $\{x : C x = 0\}$ along reduced trajectories when $C x(0) = 0$. -/
theorem slidingSurface_eq_zero_of_isReducedTrajectory (hAdm : IsAdmissibleDeformation BP C)
    {AP AdP : Matrix n n ℝ} {D : Matrix n p ℝ} {τ : ℕ}
    {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hTraj : IsReducedTrajectory (reducedA BP C AP) (reducedAd BP C AdP) (reducedD BP C D) τ x δ)
    (hx0 : slidingSurface C (x 0) = 0) : ∀ k : ℕ, slidingSurface C (x k) = 0
  | 0 => by simpa using hx0
  | k + 1 => by
      simpa [Nat.cast_add, Nat.cast_one] using
        slidingSurface_succ_eq_zero_of_isReducedTrajectory hAdm hTraj k

end Trajectories

/-- Explicit $2 \times 2$ witness confirming that `slidingProj` can be non-symmetric under
`IsAdmissibleDeformation`. -/
theorem exists_admissible_slidingProj_not_isSymm :
    ∃ (BP : Matrix (Fin 2) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      IsAdmissibleDeformation BP C ∧ slidingProj BP C * slidingProj BP C = slidingProj BP C ∧
        (slidingProj BP C)ᵀ ≠ slidingProj BP C := by
  let BP : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hCBP : C * BP = 1 := by ext i j; fin_cases i; fin_cases j; simp [BP, C, Matrix.mul_apply]
  have hAdm : IsAdmissibleDeformation BP C := isAdmissibleDeformation_iff.mpr (hCBP ▸ isUnit_one)
  refine ⟨BP, C, hAdm, slidingProj_mul_self hAdm, fun hsymm ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsymm
  simp [slidingProj_def, hCBP, BP, C, Matrix.mul_apply] at h01

end SlidingProjection

/-! ### 3. Telescoping of the Delay Functional and Quadratic Supply Form -/

section Telescoping

/-- Exact telescoping identity for the delay sum in `lyapunovKrasovskii`. -/
theorem lyapunovDelay_sum_telescope {n : Type*} [Fintype n]
    (Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    ∑ i : Fin τ,
        (⟪x (k + 1 - (i.1 + 1 : ℕ)), eucMulVec Y (x (k + 1 - (i.1 + 1 : ℕ)))⟫_ℝ -
          ⟪x (k - (i.1 + 1 : ℕ)), eucMulVec Y (x (k - (i.1 + 1 : ℕ)))⟫_ℝ) =
      ⟪x k, eucMulVec Y (x k)⟫_ℝ - ⟪x (k - τ), eucMulVec Y (x (k - τ))⟫_ℝ := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show k + 1 - ((τ + 1 : ℕ) : ℤ) = k - (τ : ℤ) by push_cast; ring]; push_cast; ring

/-- Boundary-only formula for `lyapunovDelta` obtained from telescoping the delay sum. -/
theorem lyapunovDelta_eq {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    lyapunovDelta X Y τ x k =
      ⟪x (k + 1), eucMulVec X (x (k + 1))⟫_ℝ - ⟪x k, eucMulVec X (x k)⟫_ℝ +
        ⟪x k, eucMulVec Y (x k)⟫_ℝ - ⟪x (k - τ), eucMulVec Y (x (k - τ))⟫_ℝ := by
  rw [lyapunovDelta_def, lyapunovKrasovskii_def, lyapunovKrasovskii_def]
  have hsum := lyapunovDelay_sum_telescope Y τ x k
  rw [Finset.sum_sub_distrib] at hsum; linarith

/-- Augmented state-delay-disturbance Euclidean vector
$\xi_k := [x(k)^\top,\, x(k - \tau)^\top,\, \delta(k)^\top]^\top$. -/
def augmentedStateVec {n p : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n)
    (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) : EuclideanSpace ℝ ((n ⊕ n) ⊕ p) :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (x k).ofLp (x ((k : ℤ) - τ)).ofLp) (δ k).ofLp)

theorem augmentedStateVec_def {n p : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n)
    (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    augmentedStateVec τ x δ k =
      WithLp.toLp 2 (Sum.elim (Sum.elim (x k).ofLp (x ((k : ℤ) - τ)).ofLp) (δ k).ofLp) := by rfl

@[simp]
theorem augmentedStateVec_ofLp {n p : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n)
    (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    (augmentedStateVec τ x δ k).ofLp =
      Sum.elim (Sum.elim (x k).ofLp (x ((k : ℤ) - τ)).ofLp) (δ k).ofLp := by rfl

/-- Unforced augmented state-delay Euclidean vector
$\xi_k^0 := [x(k)^\top,\, x(k - \tau)^\top]^\top \in \mathbb{R}^{n \oplus n}$. -/
def augmentedLeadingVec {n : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℕ) :
    EuclideanSpace ℝ (n ⊕ n) :=
  WithLp.toLp 2 (Sum.elim (x k).ofLp (x ((k : ℤ) - τ)).ofLp)

theorem augmentedLeadingVec_def {n : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℕ) :
    augmentedLeadingVec τ x k =
      WithLp.toLp 2 (Sum.elim (x k).ofLp (x ((k : ℤ) - τ)).ofLp) := by rfl

@[simp]
theorem augmentedLeadingVec_ofLp {n : Type*} (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℕ) :
    (augmentedLeadingVec τ x k).ofLp = Sum.elim (x k).ofLp (x ((k : ℤ) - τ)).ofLp := by rfl

/-- Squared Euclidean norm decomposition for `augmentedLeadingVec`. -/
theorem norm_sq_augmentedLeadingVec {n : Type*} [Fintype n]
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℕ) :
    ‖augmentedLeadingVec τ x k‖ ^ 2 = ‖x k‖ ^ 2 + ‖x ((k : ℤ) - τ)‖ ^ 2 := by
  simp [norm_sq_eq_dotProduct]

/-- Squared Euclidean norm decomposition for `augmentedStateVec`. -/
theorem norm_sq_augmentedStateVec {n p : Type*} [Fintype n] [Fintype p]
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    ‖augmentedStateVec τ x δ k‖ ^ 2 = ‖x k‖ ^ 2 + ‖x ((k : ℤ) - τ)‖ ^ 2 + ‖δ k‖ ^ 2 := by
  simp [norm_sq_eq_dotProduct, add_assoc]

/-- Supply quadratic-form identity $J_k = \langle \xi_k,\, \mathcal{M} \xi_k \rangle$ along
trajectories of the reduced dynamics. -/
theorem lyapunovSupplyJ_eq_quadratic_rawBMIMatrix {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (X Y : Matrix n n ℝ) (γ : ℝ) (τ : ℕ)
    {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ) (k : ℕ) :
    lyapunovSupplyJ X Y γ τ x δ k =
      ⟪augmentedStateVec τ x δ k,
        eucMulVec (rawBMIMatrix Abar Adbar Dbar X Y γ) (augmentedStateVec τ x δ k)⟫_ℝ := by
  rw [lyapunovSupplyJ_def, lyapunovDelta_eq, isReducedTrajectory_iff.mp hTraj k]
  conv_rhs =>
    rw [inner_eucMulVec_eq_dotProduct, rawBMIMatrix_def, Matrix.add_mulVec, dotProduct_add]
  have hF : reducedBlockRow Abar Adbar Dbar *ᵥ (augmentedStateVec τ x δ k).ofLp =
      (reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k)).ofLp := by
    simp [reducedBlockRow_def, reducedStep_def]
  have hq1 : (augmentedStateVec τ x δ k).ofLp ⬝ᵥ
        (((reducedBlockRow Abar Adbar Dbar)ᵀ * X * reducedBlockRow Abar Adbar Dbar) *ᵥ
          (augmentedStateVec τ x δ k).ofLp) =
      ⟪reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k),
        eucMulVec X (reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k))⟫_ℝ := by
    rw [inner_eucMulVec_eq_dotProduct, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hF]
  have hq2 : (augmentedStateVec τ x δ k).ofLp ⬝ᵥ
        (fullSupplyDiag X Y γ *ᵥ (augmentedStateVec τ x δ k).ofLp) =
      -⟪x k, eucMulVec X (x k)⟫_ℝ + ⟪x k, eucMulVec Y (x k)⟫_ℝ -
        ⟪x ((k : ℤ) - τ), eucMulVec Y (x ((k : ℤ) - τ))⟫_ℝ - γ ^ 2 * ‖δ k‖ ^ 2 := by
    simp [fullSupplyDiag_def, leadingSupplyDiag_def, Matrix.fromBlocks_mulVec,
      Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      inner_eucMulVec_eq_dotProduct, norm_sq_eq_dotProduct]; ring
  rw [hq1, hq2]; ring

/-- When $\delta(k) = 0$, the forward difference $\Delta V_k$ along a reduced trajectory equals
$\langle \xi_k^0,\, \mathcal{M}_0 \xi_k^0 \rangle$. -/
theorem lyapunovDelta_eq_quadratic_rawBMILeadingMatrix_of_zero {n p : Type*}
    [Fintype n] [Fintype p] (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (X Y : Matrix n n ℝ) (τ : ℕ)
    {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ) {k : ℕ} (hδk : δ k = 0) :
    lyapunovDelta X Y τ x k =
      ⟪augmentedLeadingVec τ x k,
        eucMulVec (rawBMILeadingMatrix Abar Adbar X Y) (augmentedLeadingVec τ x k)⟫_ℝ := by
  rw [lyapunovDelta_eq, isReducedTrajectory_iff.mp hTraj k]
  conv_rhs =>
    rw [inner_eucMulVec_eq_dotProduct, rawBMILeadingMatrix_def, Matrix.add_mulVec, dotProduct_add]
  have hstep : (reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k)).ofLp =
      Matrix.fromCols Abar Adbar *ᵥ (augmentedLeadingVec τ x k).ofLp := by
    simp [reducedStep_def, hδk]
  have hq1 : (augmentedLeadingVec τ x k).ofLp ⬝ᵥ
        (((Matrix.fromCols Abar Adbar)ᵀ * X * Matrix.fromCols Abar Adbar) *ᵥ
          (augmentedLeadingVec τ x k).ofLp) =
      ⟪reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k),
        eucMulVec X (reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k))⟫_ℝ := by
    rw [inner_eucMulVec_eq_dotProduct, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hstep]
  have hq2 : (augmentedLeadingVec τ x k).ofLp ⬝ᵥ
        (leadingSupplyDiag X Y *ᵥ (augmentedLeadingVec τ x k).ofLp) =
      -⟪x k, eucMulVec X (x k)⟫_ℝ + ⟪x k, eucMulVec Y (x k)⟫_ℝ -
        ⟪x ((k : ℤ) - τ), eucMulVec Y (x ((k : ℤ) - τ))⟫_ℝ := by
    simp [leadingSupplyDiag_def, Matrix.fromBlocks_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
      inner_eucMulVec_eq_dotProduct]; ring
  rw [hq1, hq2]; ring

end Telescoping

/-! ### 4. Main Stability Theorem: Schur Equivalence, Decay, and $\mathcal{L}_2$-Gain -/

section MainStability

/-- Symmetric block-shear congruence diagonalizing `-schurBMIMatrix` into
`diag(-rawBMIMatrix, X⁻¹)` for $X > 0$. -/
theorem blockShear_transpose_mul_neg_schurBMIMatrix_mul {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) {X : Matrix n n ℝ} (hX : X.PosDef)
    (Y : Matrix n n ℝ) (γ : ℝ) :
    let L : Matrix (((n ⊕ n) ⊕ p) ⊕ n) (((n ⊕ n) ⊕ p) ⊕ n) ℝ :=
      Matrix.fromBlocks 1 0 (X * reducedBlockRow Abar Adbar Dbar) 1
    Lᵀ * (-schurBMIMatrix Abar Adbar Dbar X Y γ) * L =
      Matrix.fromBlocks (-rawBMIMatrix Abar Adbar Dbar X Y γ) 0 0 X⁻¹ := by
  intro L; set F := reducedBlockRow Abar Adbar Dbar
  have hXT : Xᵀ = X := isHermitian_transpose_real hX.isHermitian
  have hleft : Lᵀ * (-schurBMIMatrix Abar Adbar Dbar X Y γ) =
      Matrix.fromBlocks (-rawBMIMatrix Abar Adbar Dbar X Y γ) 0 (-F) X⁻¹ := by
    dsimp only [L]
    simp only [schurBMIMatrix_def, rawBMIMatrix_def, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_mul, hXT,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
      zero_add, neg_neg]
    congr 1; · simp [Matrix.mul_assoc, neg_add_rev, add_comm]
    · rw [Matrix.mul_assoc, posDef_mul_inv_cancel hX, Matrix.mul_one, neg_add_cancel]
  rw [hleft]; dsimp only [L]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  congr 1; rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hX, Matrix.one_mul, neg_add_cancel]

/-- Schur-complement equivalence between `(-schurBMIMatrix ...).PosDef` and
`(-rawBMIMatrix ...).PosDef` when $X > 0$. -/
theorem posDef_neg_schurBMIMatrix_iff {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) {X : Matrix n n ℝ} (hX : X.PosDef)
    (Y : Matrix n n ℝ) (γ : ℝ) :
    (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef ↔
      (-rawBMIMatrix Abar Adbar Dbar X Y γ).PosDef := by
  cases nonempty_fintype p
  let L : Matrix (((n ⊕ n) ⊕ p) ⊕ n) (((n ⊕ n) ⊕ p) ⊕ n) ℝ :=
    Matrix.fromBlocks 1 0 (X * reducedBlockRow Abar Adbar Dbar) 1
  have hL : IsUnit L := isUnit_iff_exists.mpr
    ⟨Matrix.fromBlocks 1 0 (-(X * reducedBlockRow Abar Adbar Dbar)) 1,
      by simp [L, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one],
      by simp [L, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩
  have hcong : star L * (-schurBMIMatrix Abar Adbar Dbar X Y γ) * L =
      Matrix.fromBlocks (-rawBMIMatrix Abar Adbar Dbar X Y γ) 0 0 X⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact blockShear_transpose_mul_neg_schurBMIMatrix_mul Abar Adbar Dbar hX Y γ
  rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hL, hcong,
    Matrix.PosDef.fromBlocks_diagonal_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hX.inv⟩⟩

/-- Leading principal submatrix identity extracting `rawBMILeadingMatrix` from `rawBMIMatrix`. -/
theorem submatrix_inl_rawBMIMatrix {n p : Type*} [Fintype n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (X Y : Matrix n n ℝ) (γ : ℝ) :
    (rawBMIMatrix Abar Adbar Dbar X Y γ).submatrix Sum.inl Sum.inl =
      rawBMILeadingMatrix Abar Adbar X Y := by
  rw [rawBMIMatrix_def, rawBMILeadingMatrix_def, reducedBlockRow_def, fullSupplyDiag_def]
  ext i j; simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₁₁]

/-- Negative definiteness of `rawBMIMatrix` implies negative definiteness of
`rawBMILeadingMatrix`. -/
theorem posDef_neg_rawBMILeadingMatrix_of_rawBMIMatrix {n p : Type*} [Fintype n] [DecidableEq p]
    {Abar Adbar : Matrix n n ℝ} {Dbar : Matrix n p ℝ} {X Y : Matrix n n ℝ} {γ : ℝ}
    (hM : (-rawBMIMatrix Abar Adbar Dbar X Y γ).PosDef) :
    (-rawBMILeadingMatrix Abar Adbar X Y).PosDef := by
  have hsub := hM.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : n ⊕ n → _))
  rwa [show (-rawBMIMatrix Abar Adbar Dbar X Y γ).submatrix Sum.inl Sum.inl =
      -rawBMILeadingMatrix Abar Adbar X Y by
    rw [← submatrix_inl_rawBMIMatrix Abar Adbar Dbar X Y γ]; rfl] at hsub

/-- Negative definiteness of `schurBMIMatrix` with $X > 0$ implies negative definiteness of
`rawBMILeadingMatrix`. -/
theorem posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p] [DecidableEq p]
    {Abar Adbar : Matrix n n ℝ} {Dbar : Matrix n p ℝ} {X Y : Matrix n n ℝ} {γ : ℝ}
    (hX : X.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef) :
    (-rawBMILeadingMatrix Abar Adbar X Y).PosDef :=
  posDef_neg_rawBMILeadingMatrix_of_rawBMIMatrix
    ((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp hSchur)

private lemma minEigenvalue_mul_norm_sq_le_inner_eucMulVec {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (v : EuclideanSpace ℝ ι) : hS.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, eucMulVec S v⟫_ℝ := by
  rw [eucMulVec_eq_toEuclideanLin]
  simpa only [RCLike.re_to_real] using hS.minEigenvalue_mul_norm_sq_le_re_inner v

/-- Positivity $\mu_0 = \lambda_{\min}(-\mathcal{M}_0) > 0$ when `-rawBMILeadingMatrix > 0`. -/
theorem minEigenvalue_neg_rawBMILeadingMatrix_pos {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    {Abar Adbar X Y : Matrix n n ℝ} (hM0 : (-rawBMILeadingMatrix Abar Adbar X Y).PosDef) :
    0 < hM0.isHermitian.minEigenvalue := hM0.minEigenvalue_pos

/-- Positivity $\mu = \lambda_{\min}(-\mathcal{M}) > 0$ when `-rawBMIMatrix > 0`. -/
theorem minEigenvalue_neg_rawBMIMatrix_pos {n p : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p] [DecidableEq p]
    {Abar Adbar : Matrix n n ℝ} {Dbar : Matrix n p ℝ} {X Y : Matrix n n ℝ} {γ : ℝ}
    (hM : (-rawBMIMatrix Abar Adbar Dbar X Y γ).PosDef) :
    0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos

/-- Nonnegativity $V_k \ge 0$ of `lyapunovKrasovskii` for $X > 0$ and $Y > 0$. -/
theorem lyapunovKrasovskii_nonneg {n : Type*} [Fintype n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) : 0 ≤ lyapunovKrasovskii X Y τ x k := by
  rw [lyapunovKrasovskii_def]
  exact add_nonneg (inner_eucMulVec_nonneg_of_posDef hX (x k))
    (Finset.sum_nonneg fun _ _ ↦ inner_eucMulVec_nonneg_of_posDef hY _)

/-- Zero extended initial condition characterization: for $X, Y > 0$, $V_0 = 0$ iff $x(0) = 0$ and
$x(-(i + 1)) = 0$ for all $i \in \mathrm{Fin}\,\tau$. -/
theorem lyapunovKrasovskii_zero_eq_zero_iff {n : Type*} [Fintype n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) :
    lyapunovKrasovskii X Y τ x 0 = 0 ↔
      x 0 = 0 ∧ ∀ i : Fin τ, x (-(i.1 + 1 : ℕ)) = 0 := by
  rw [lyapunovKrasovskii_def]
  have h1 : 0 ≤ ⟪x 0, eucMulVec X (x 0)⟫_ℝ := inner_eucMulVec_nonneg_of_posDef hX (x 0)
  have h2 : ∀ i : Fin τ, 0 ≤ ⟪x (0 - (i.1 + 1 : ℕ)), eucMulVec Y (x (0 - (i.1 + 1 : ℕ)))⟫_ℝ :=
    fun _ ↦ inner_eucMulVec_nonneg_of_posDef hY _
  refine ⟨fun hV ↦ ?_, fun ⟨hx0, hxhist⟩ ↦ ?_⟩
  · have hs_nn := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ h2 i
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h2 i).mp (by linarith)
    refine ⟨eq_zero_of_inner_eucMulVec_eq_zero hX (by linarith), fun i ↦ ?_⟩
    simpa [zero_sub] using eq_zero_of_inner_eucMulVec_eq_zero hY (hterms i (Finset.mem_univ i))
  · have hsum :
        ∑ i : Fin τ, ⟪x (0 - (i.1 + 1 : ℕ)), eucMulVec Y (x (0 - (i.1 + 1 : ℕ)))⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show x (0 - (i.1 + 1 : ℕ)) = 0 by simpa [zero_sub] using hxhist i,
        map_zero, inner_zero_left]
    rw [hx0, map_zero, inner_zero_left, zero_add, hsum]

/-- Instantaneous level-set bound $\|x(k)\|_2 \le \sqrt{V_k / \lambda_{\min}(X)}$ for $X, Y > 0$. -/
theorem norm_le_sqrt_lyapunovKrasovskii_div_minEigenvalue {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    ‖x k‖ ≤ Real.sqrt (lyapunovKrasovskii X Y τ x k / hX.isHermitian.minEigenvalue) := by
  have hlam : 0 < hX.isHermitian.minEigenvalue := hX.minEigenvalue_pos
  have hlag : 0 ≤ ∑ i : Fin τ, ⟪x (k - (i.1 + 1 : ℕ)), eucMulVec Y (x (k - (i.1 + 1 : ℕ)))⟫_ℝ :=
    Finset.sum_nonneg fun _ _ ↦ inner_eucMulVec_nonneg_of_posDef hY _
  have hsq : ‖x k‖ ^ 2 ≤ lyapunovKrasovskii X Y τ x k / hX.isHermitian.minEigenvalue := by
    rw [le_div_iff₀ hlam, mul_comm, lyapunovKrasovskii_def]
    linarith [minEigenvalue_mul_norm_sq_le_inner_eucMulVec hX.isHermitian (x k)]
  exact (Real.sqrt_sq (norm_nonneg (x k))).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma sum_range_lyapunovDelta {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (N : ℕ) :
    ∑ k ∈ Finset.range N, lyapunovDelta X Y τ x k =
      lyapunovKrasovskii X Y τ x N - lyapunovKrasovskii X Y τ x 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, lyapunovDelta_def]; push_cast; ring

section TrajectoryBounds

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {Abar Adbar : Matrix n n ℝ} {Dbar : Matrix n p ℝ} {X Y : Matrix n n ℝ} {γ : ℝ}
  {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n}

/-- One-step monotone decrease $V_{k+1} \le V_k$ along unforced reduced trajectories. -/
theorem lyapunovKrasovskii_succ_le_of_schurBMIMatrix
    (hX : X.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) (k : ℕ) :
    lyapunovKrasovskii X Y τ x ((k : ℤ) + 1) ≤ lyapunovKrasovskii X Y τ x k := by
  have hM0 := posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur
  have hquad := lyapunovDelta_eq_quadratic_rawBMILeadingMatrix_of_zero
    Abar Adbar Dbar X Y τ hTraj (k := k) rfl
  have hnn := inner_eucMulVec_nonneg_of_posDef hM0 (augmentedLeadingVec τ x k)
  rw [eucMulVec_neg, inner_neg_right, ← hquad, lyapunovDelta_def] at hnn; linarith

/-- Multi-step monotonicity $V_k \le V_{k_0}$ for $k_0 \le k$ along unforced reduced trajectories.
-/
theorem lyapunovKrasovskii_le_of_le_of_schurBMIMatrix
    (hX : X.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) {k₀ k : ℕ} (hle : k₀ ≤ k) :
    lyapunovKrasovskii X Y τ x k ≤ lyapunovKrasovskii X Y τ x k₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction m with
  | zero => simp
  | succ m ih =>
    calc lyapunovKrasovskii X Y τ x ((k₀ + (m + 1) : ℕ) : ℤ)
        = lyapunovKrasovskii X Y τ x (((k₀ + m : ℕ) : ℤ) + 1) := by push_cast; ring_nf
      _ ≤ lyapunovKrasovskii X Y τ x (k₀ + m : ℕ) :=
          lyapunovKrasovskii_succ_le_of_schurBMIMatrix hX hSchur hTraj (k₀ + m)
      _ ≤ lyapunovKrasovskii X Y τ x k₀ := ih (Nat.le_add_right k₀ m)

/-- Step decay $\Delta V_k \le -\mu_0 \|x(k)\|_2^2$ along unforced reduced trajectories. -/
theorem lyapunovDelta_le_neg_mu0_mul_norm_sq_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) (k : ℕ) :
    lyapunovDelta X Y τ x k ≤
      -(posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur).isHermitian.minEigenvalue *
        ‖x k‖ ^ 2 := by
  set hM0 := posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur
  have hμ0 := hM0.minEigenvalue_pos
  have hquad := lyapunovDelta_eq_quadratic_rawBMILeadingMatrix_of_zero
    Abar Adbar Dbar X Y τ hTraj (k := k) rfl
  have hray := minEigenvalue_mul_norm_sq_le_inner_eucMulVec hM0.isHermitian
    (augmentedLeadingVec τ x k)
  rw [eucMulVec_neg, inner_neg_right, ← hquad, norm_sq_augmentedLeadingVec] at hray
  linarith [mul_nonneg hμ0.le (sq_nonneg ‖x ((k : ℤ) - τ)‖)]

/-- Uniform level-set state bound $\|x(k)\|_2 \le \sqrt{V_{k_0} / \lambda_{\min}(X)}$ for
$k \ge k_0$ along unforced reduced trajectories. -/
theorem norm_le_sqrt_lyapunovKrasovskii_of_le_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) {k₀ k : ℕ} (hle : k₀ ≤ k) :
    ‖x k‖ ≤ Real.sqrt (lyapunovKrasovskii X Y τ x k₀ / hX.isHermitian.minEigenvalue) := by
  have hV := lyapunovKrasovskii_le_of_le_of_schurBMIMatrix hX hSchur hTraj hle
  exact (norm_le_sqrt_lyapunovKrasovskii_div_minEigenvalue hX hY τ x k).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hV hX.minEigenvalue_pos.le))

/-- Finite-horizon $\ell_2$ energy bound $\mu_0 \sum_{k=0}^{N-1} \|x(k)\|_2^2 \le V_0$ along
unforced reduced trajectories. -/
theorem sum_range_norm_sq_le_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) (N : ℕ) :
    (posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur).isHermitian.minEigenvalue *
        ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 ≤ lyapunovKrasovskii X Y τ x 0 := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
    lyapunovDelta_le_neg_mu0_mul_norm_sq_of_schurBMIMatrix hX hSchur hTraj k
  rw [sum_range_lyapunovDelta, ← Finset.mul_sum] at hsum
  linarith [lyapunovKrasovskii_nonneg hX hY τ x N]

/-- Summability and infinite-horizon energy bound $\sum_{k=0}^\infty \|x(k)\|_2^2 \le V_0 / \mu_0$
for unforced reduced trajectories. -/
theorem summable_and_tsum_norm_sq_le_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) :
    Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
      (∑' k : ℕ, ‖x k‖ ^ 2) ≤ lyapunovKrasovskii X Y τ x 0 /
        (posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur).isHermitian.minEigenvalue := by
  have hμ0 := (posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur).minEigenvalue_pos
  have hbd : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 ≤
      lyapunovKrasovskii X Y τ x 0 /
        (posDef_neg_rawBMILeadingMatrix_of_schurBMIMatrix hX hSchur).isHermitian.minEigenvalue := by
    intro N; rw [le_div_iff₀ hμ0, mul_comm]
    exact sum_range_norm_sq_le_of_schurBMIMatrix hX hY hSchur hTraj N
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbd,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hbd⟩

/-- Asymptotic convergence $x(k) \to 0$ as $k \to \infty$ under the Schur BMI hypothesis. -/
theorem tendsto_zero_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x 0) :
    Filter.Tendsto (fun k : ℕ ↦ x k) Filter.atTop (nhds 0) := by
  have hsq0 := (summable_and_tsum_norm_sq_le_of_schurBMIMatrix hX hY hSchur hTraj).1
    |>.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt)

/-- Step dissipation inequality $\Delta V_k \le -\mu \|x(k)\|_2^2 + \gamma^2 \|\delta(k)\|_2^2$
along disturbed reduced trajectories when `-rawBMIMatrix > 0`. -/
theorem lyapunovDelta_le_step_dissipation [Nonempty n]
    (hM : (-rawBMIMatrix Abar Adbar Dbar X Y γ).PosDef) {δ : ℕ → EuclideanSpace ℝ p}
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ) (k : ℕ) :
    lyapunovDelta X Y τ x k ≤
      -hM.isHermitian.minEigenvalue * ‖x k‖ ^ 2 + γ ^ 2 * ‖δ k‖ ^ 2 := by
  have hμ := hM.minEigenvalue_pos
  have hJk := lyapunovSupplyJ_eq_quadratic_rawBMIMatrix Abar Adbar Dbar X Y γ τ hTraj k
  have hray := minEigenvalue_mul_norm_sq_le_inner_eucMulVec hM.isHermitian
    (augmentedStateVec τ x δ k)
  rw [eucMulVec_neg, inner_neg_right, ← hJk, norm_sq_augmentedStateVec, lyapunovSupplyJ_def]
    at hray
  linarith [mul_nonneg hμ.le (sq_nonneg ‖x ((k : ℤ) - τ)‖), mul_nonneg hμ.le (sq_nonneg ‖δ k‖)]

/-- Step dissipation inequality $\Delta V_k \le -\mu \|x(k)\|_2^2 + \gamma^2 \|\delta(k)\|_2^2$
under the Schur BMI hypothesis. -/
theorem lyapunovDelta_le_step_dissipation_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    {δ : ℕ → EuclideanSpace ℝ p} (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ) (k : ℕ) :
    lyapunovDelta X Y τ x k ≤
      -((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp
        hSchur).isHermitian.minEigenvalue * ‖x k‖ ^ 2 + γ ^ 2 * ‖δ k‖ ^ 2 :=
  lyapunovDelta_le_step_dissipation
    ((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp hSchur) hTraj k

/-- Cumulative finite-horizon $\mathcal{L}_2$-gain bound under `-rawBMIMatrix > 0`. -/
theorem cumulative_l2_gain_bound [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hM : (-rawBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    {δ : ℕ → EuclideanSpace ℝ p} (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, ‖x k‖ ^ 2 ≤
      (1 / hM.isHermitian.minEigenvalue) *
        (lyapunovKrasovskii X Y τ x 0 + γ ^ 2 * ∑ k ∈ Finset.Icc 0 N, ‖δ k‖ ^ 2) := by
  have hμ := hM.minEigenvalue_pos
  have hIcc : Finset.Icc 0 N = Finset.range (N + 1) := by ext k; simp
  rw [hIcc, one_div_mul_eq_div, le_div_iff₀ hμ, mul_comm]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N + 1)) ↦
    lyapunovDelta_le_step_dissipation hM hTraj k
  rw [sum_range_lyapunovDelta, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith [lyapunovKrasovskii_nonneg hX hY τ x (N + 1 : ℕ)]

/-- Cumulative finite-horizon $\mathcal{L}_2$-gain bound under the Schur BMI hypothesis. -/
theorem cumulative_l2_gain_bound_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    {δ : ℕ → EuclideanSpace ℝ p} (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, ‖x k‖ ^ 2 ≤
      (1 / ((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp
          hSchur).isHermitian.minEigenvalue) *
        (lyapunovKrasovskii X Y τ x 0 + γ ^ 2 * ∑ k ∈ Finset.Icc 0 N, ‖δ k‖ ^ 2) :=
  cumulative_l2_gain_bound hX hY
    ((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp hSchur) hTraj N

/-- Infinite-horizon $\ell_2$-gain bound $\sqrt{\sum \|x(k)\|_2^2} \le \frac{\gamma}{\sqrt{\mu}}
\sqrt{\sum \|\delta(k)\|_2^2}$ under zero extended initial conditions and `-rawBMIMatrix > 0`. -/
theorem summable_and_l2_gain_of_zero_init [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hM : (-rawBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hγ : 0 ≤ γ) {δ : ℕ → EuclideanSpace ℝ p}
    (hx0 : x 0 = 0) (hxhist : ∀ i : Fin τ, x (-(i.1 + 1 : ℕ)) = 0)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ)
    (hδ : Summable (fun k : ℕ ↦ ‖δ k‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
      Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2) ≤
        (γ / Real.sqrt hM.isHermitian.minEigenvalue) * Real.sqrt (∑' k : ℕ, ‖δ k‖ ^ 2) := by
  set μ := hM.isHermitian.minEigenvalue
  have hμ : 0 < μ := hM.minEigenvalue_pos
  have hV0 := (lyapunovKrasovskii_zero_eq_zero_iff hX hY τ x).mpr ⟨hx0, hxhist⟩
  have hbd : ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖x k‖ ^ 2 ≤ (γ ^ 2 / μ) * ∑' k : ℕ, ‖δ k‖ ^ 2 := by
    rintro (_ | N)
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (div_nonneg (sq_nonneg γ) hμ.le) (tsum_nonneg fun _ ↦ sq_nonneg _)
    · rw [show Finset.range (N + 1) = Finset.Icc 0 N by ext k; simp]
      have hcum := cumulative_l2_gain_bound hX hY hM hTraj N
      rw [hV0, zero_add] at hcum
      have hpart := hδ.sum_le_tsum (Finset.Icc 0 N) fun _ _ ↦ sq_nonneg _
      exact hcum.trans (by
        rw [one_div_mul_eq_div, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left hpart (div_nonneg (sq_nonneg γ) hμ.le))
  refine ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbd, ?_⟩
  have htsum := Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hbd
  calc Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2)
      ≤ Real.sqrt ((γ ^ 2 / μ) * ∑' k : ℕ, ‖δ k‖ ^ 2) := Real.sqrt_le_sqrt htsum
    _ = (γ / Real.sqrt μ) * Real.sqrt (∑' k : ℕ, ‖δ k‖ ^ 2) := by
        rw [Real.sqrt_mul (div_nonneg (sq_nonneg γ) hμ.le), Real.sqrt_div (sq_nonneg γ),
          Real.sqrt_sq hγ]

/-- Infinite-horizon $\ell_2$-gain bound under zero extended initial conditions and the Schur BMI
hypothesis. -/
theorem summable_and_l2_gain_of_zero_init_of_schurBMIMatrix [Nonempty n]
    (hX : X.PosDef) (hY : Y.PosDef) (hSchur : (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef)
    (hγ : 0 ≤ γ) {δ : ℕ → EuclideanSpace ℝ p}
    (hx0 : x 0 = 0) (hxhist : ∀ i : Fin τ, x (-(i.1 + 1 : ℕ)) = 0)
    (hTraj : IsReducedTrajectory Abar Adbar Dbar τ x δ)
    (hδ : Summable (fun k : ℕ ↦ ‖δ k‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
      Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2) ≤
        (γ / Real.sqrt ((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp
          hSchur).isHermitian.minEigenvalue) * Real.sqrt (∑' k : ℕ, ‖δ k‖ ^ 2) :=
  summable_and_l2_gain_of_zero_init hX hY
    ((posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX Y γ).mp hSchur) hγ hx0 hxhist hTraj hδ

end TrajectoryBounds

end MainStability

/-! ### 5. Tractable LMI Reformulation and Small-Gain Feasibility -/

section TractableLMI

private lemma isUnit_lmiCongruenceSigma {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    IsUnit (lmiCongruenceSigma (p := p) Q) :=
  isUnit_iff_exists.mpr ⟨lmiCongruenceSigma (p := p) Q⁻¹,
    by simp [lmiCongruenceSigma_def, Matrix.fromBlocks_multiply, posDef_mul_inv_cancel hQ,
      Matrix.fromBlocks_one],
    by simp [lmiCongruenceSigma_def, Matrix.fromBlocks_multiply, posDef_inv_mul_cancel hQ,
      Matrix.fromBlocks_one]⟩

/-- Block-diagonal congruence identity $\Sigma^\top \mathcal{S}_{\mathrm{BMI}}(Q^{-1},
Q^{-1} \tilde{Y} Q^{-1}) \Sigma = \mathcal{L}_{\mathrm{LMI}}(Q, \tilde{Y}, \gamma)$ for $Q > 0$. -/
theorem lmiCongruenceSigma_transpose_mul_schurBMIMatrix_inv_mul {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (Ytilde : Matrix n n ℝ) (γ : ℝ) :
    (lmiCongruenceSigma (p := p) Q)ᵀ *
        schurBMIMatrix Abar Adbar Dbar Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) γ *
        lmiCongruenceSigma (p := p) Q =
      tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ := by
  have hQT : Qᵀ = Q := isHermitian_transpose_real hQ.isHermitian
  have hQQinv : Q * Q⁻¹ = 1 := posDef_mul_inv_cancel hQ
  have hQinvQ : Q⁻¹ * Q = 1 := posDef_inv_mul_cancel hQ
  have hblk11 : Q * (-Q⁻¹ + Q⁻¹ * Ytilde * Q⁻¹) * Q = -Q + Ytilde := by
    calc Q * (-Q⁻¹ + Q⁻¹ * Ytilde * Q⁻¹) * Q
        = -(Q * Q⁻¹) * Q + (Q * Q⁻¹) * Ytilde * (Q⁻¹ * Q) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc]
      _ = -Q + Ytilde := by rw [hQQinv, hQinvQ, neg_one_mul, Matrix.one_mul, Matrix.mul_one]
  have hblk22 : Q * -(Q⁻¹ * Ytilde * Q⁻¹) * Q = -Ytilde := by
    calc Q * -(Q⁻¹ * Ytilde * Q⁻¹) * Q = -((Q * Q⁻¹) * Ytilde * (Q⁻¹ * Q)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -Ytilde := by rw [hQQinv, hQinvQ, Matrix.one_mul, Matrix.mul_one]
  have hF_right : reducedBlockRow Abar Adbar Dbar *
        Matrix.fromBlocks (Matrix.fromBlocks Q 0 0 Q) 0 0 (1 : Matrix p p ℝ) =
      Matrix.fromCols (Matrix.fromCols (Abar * Q) (Adbar * Q)) Dbar := by
    ext i j; rcases j with ((j1 | j2) | j3) <;>
      simp [reducedBlockRow_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hF_left : Matrix.fromBlocks (Matrix.fromBlocks Q 0 0 Q) 0 0 (1 : Matrix p p ℝ) *
        (reducedBlockRow Abar Adbar Dbar)ᵀ =
      Matrix.fromRows (Matrix.fromRows (Q * Abarᵀ) (Q * Adbarᵀ)) Dbarᵀ := by
    simpa [Matrix.transpose_mul, Matrix.fromBlocks_transpose, hQT, Matrix.transpose_fromCols]
      using congrArg Matrix.transpose hF_right
  rw [lmiCongruenceSigma_def, schurBMIMatrix_def, fullSupplyDiag_def, leadingSupplyDiag_def,
    tractableLMIMatrix_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one, hQT,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, posDef_inv_inv hQ, hblk11, hblk22, hF_left, hF_right]

/-- Forward congruence identity $\Sigma(X^{-1})^\top \mathcal{S}_{\mathrm{BMI}}(X, Y, \gamma)
\Sigma(X^{-1}) = \mathcal{L}_{\mathrm{LMI}}(X^{-1}, X^{-1} Y X^{-1}, \gamma)$ for $X > 0$. -/
theorem lmiCongruenceSigma_transpose_mul_schurBMIMatrix_mul {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    {X : Matrix n n ℝ} (hX : X.PosDef) (Y : Matrix n n ℝ) (γ : ℝ) :
    (lmiCongruenceSigma (p := p) X⁻¹)ᵀ * schurBMIMatrix Abar Adbar Dbar X Y γ *
        lmiCongruenceSigma (p := p) X⁻¹ =
      tractableLMIMatrix Abar Adbar Dbar X⁻¹ (X⁻¹ * Y * X⁻¹) γ := by
  have h := lmiCongruenceSigma_transpose_mul_schurBMIMatrix_inv_mul Abar Adbar Dbar hX.inv
    (X⁻¹ * Y * X⁻¹) γ
  have hY_rec : X * (X⁻¹ * Y * X⁻¹) * X = Y := by
    calc X * (X⁻¹ * Y * X⁻¹) * X = (X * X⁻¹) * Y * (X⁻¹ * X) := by simp only [Matrix.mul_assoc]
      _ = Y := by
          rw [posDef_mul_inv_cancel hX, posDef_inv_mul_cancel hX, Matrix.one_mul, Matrix.mul_one]
  rwa [posDef_inv_inv hX, hY_rec] at h

/-- Recovery and three-way BMI/LMI equivalence for $Q > 0$ and $\tilde{Y} > 0$. -/
theorem tractableLMI_recovery_posDef_and_equiv {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    {Q Ytilde : Matrix n n ℝ} (hQ : Q.PosDef) (hYtilde : Ytilde.PosDef) (γ : ℝ) :
    Q⁻¹.PosDef ∧ (Q⁻¹ * Ytilde * Q⁻¹).PosDef ∧
      ((-tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ).PosDef ↔
        (-schurBMIMatrix Abar Adbar Dbar Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) γ).PosDef) ∧
      ((-tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ).PosDef ↔
        (-rawBMIMatrix Abar Adbar Dbar Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) γ).PosDef) := by
  cases nonempty_fintype p
  have hX : Q⁻¹.PosDef := hQ.inv
  have hQT : Q⁻¹ᵀ = Q⁻¹ := isHermitian_transpose_real hX.isHermitian
  have hY : (Q⁻¹ * Ytilde * Q⁻¹).PosDef := by
    simpa [hQT] using
      hYtilde.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hX.isUnit)
  have hSig : IsUnit (lmiCongruenceSigma (p := p) Q) := isUnit_lmiCongruenceSigma hQ
  have hcong : star (lmiCongruenceSigma (p := p) Q) *
        (-schurBMIMatrix Abar Adbar Dbar Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) γ) *
        lmiCongruenceSigma (p := p) Q =
      -tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_neg, Matrix.neg_mul,
      lmiCongruenceSigma_transpose_mul_schurBMIMatrix_inv_mul Abar Adbar Dbar hQ Ytilde γ]
  have h1 : (-tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ).PosDef ↔
      (-schurBMIMatrix Abar Adbar Dbar Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) γ).PosDef := by
    rw [← hcong, Matrix.IsUnit.posDef_star_left_conjugate_iff hSig]
  exact ⟨hX, hY, h1, h1.trans (posDef_neg_schurBMIMatrix_iff Abar Adbar Dbar hX _ γ)⟩

/-- Existential feasibility equivalence between `tractableLMIMatrix` and `schurBMIMatrix`. -/
theorem exists_tractableLMI_iff {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (γ : ℝ) :
    (∃ Q Ytilde : Matrix n n ℝ,
        Q.PosDef ∧ Ytilde.PosDef ∧ (-tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ).PosDef) ↔
      (∃ X Y : Matrix n n ℝ,
        X.PosDef ∧ Y.PosDef ∧ (-schurBMIMatrix Abar Adbar Dbar X Y γ).PosDef) := by
  cases nonempty_fintype p
  refine ⟨fun ⟨Q, Ytilde, hQ, hYtilde, hLMI⟩ ↦ ?_, fun ⟨X, Y, hX, hY, hSchur⟩ ↦ ?_⟩
  · obtain ⟨hX, hY, h1, _⟩ := tractableLMI_recovery_posDef_and_equiv Abar Adbar Dbar hQ hYtilde γ
    exact ⟨Q⁻¹, Q⁻¹ * Ytilde * Q⁻¹, hX, hY, h1.mp hLMI⟩
  · have hQ : X⁻¹.PosDef := hX.inv
    have hXT : X⁻¹ᵀ = X⁻¹ := isHermitian_transpose_real hQ.isHermitian
    have hYtilde : (X⁻¹ * Y * X⁻¹).PosDef := by
      simpa [hXT] using hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hQ.isUnit)
    have hcong : star (lmiCongruenceSigma (p := p) X⁻¹) * (-schurBMIMatrix Abar Adbar Dbar X Y γ) *
          lmiCongruenceSigma (p := p) X⁻¹ =
        -tractableLMIMatrix Abar Adbar Dbar X⁻¹ (X⁻¹ * Y * X⁻¹) γ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_neg, Matrix.neg_mul,
        lmiCongruenceSigma_transpose_mul_schurBMIMatrix_mul Abar Adbar Dbar hX Y γ]
    exact ⟨X⁻¹, X⁻¹ * Y * X⁻¹, hQ, hYtilde,
      hcong ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_lmiCongruenceSigma hQ)).mpr
        hSchur⟩

section Feasibility

open scoped Matrix.Norms.L2Operator

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Trial-point feasibility: if $\varepsilon > 0$ and
$\|[\bar{A}\ \ \bar{A}_d\ \ \bar{D}]\|_{\mathrm{op}}^2 < \min(1 - \varepsilon,
\min(\varepsilon, \gamma^2))$, then $(Q, \tilde{Y}) = (I_n, \varepsilon I_n)$ is strictly
feasible. -/
theorem tractableLMI_trialPoint_posDef (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    {ε γ : ℝ} (hε0 : 0 < ε)
    (hF : ‖reducedBlockRow Abar Adbar Dbar‖ ^ 2 < min (1 - ε) (min ε (γ ^ 2))) :
    (1 : Matrix n n ℝ).PosDef ∧ (ε • (1 : Matrix n n ℝ)).PosDef ∧
      (-tractableLMIMatrix Abar Adbar Dbar 1 (ε • 1) γ).PosDef := by
  have hQ : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hYtilde : (ε • (1 : Matrix n n ℝ)).PosDef := hQ.smul hε0
  refine ⟨hQ, hYtilde, ?_⟩
  obtain ⟨_, _, _, hEquivRaw⟩ :=
    tractableLMI_recovery_posDef_and_equiv Abar Adbar Dbar hQ hYtilde γ
  have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := by simp
  rw [hEquivRaw, h1inv, Matrix.one_mul, Matrix.mul_one]
  set F := reducedBlockRow Abar Adbar Dbar; set c := min (1 - ε) (min ε (γ ^ 2))
  have hHerm : (-rawBMIMatrix Abar Adbar Dbar 1 (ε • 1) γ).IsHermitian := by
    rw [Matrix.IsHermitian, rawBMIMatrix_def, fullSupplyDiag_def, leadingSupplyDiag_def]
    simp [Matrix.fromBlocks_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let u : EuclideanSpace ℝ ((n ⊕ n) ⊕ p) := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun hu0 ↦ hv (congrArg WithLp.ofLp hu0))
  let v1 : n → ℝ := fun i ↦ v (Sum.inl (Sum.inl i))
  let v2 : n → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
  let v3 : p → ℝ := fun i ↦ v (Sum.inr i)
  have hv_elim : v = Sum.elim (Sum.elim v1 v2) v3 := by ext x; rcases x with ((i | j) | k) <;> rfl
  have hv_norm : ‖u‖ ^ 2 = v1 ⬝ᵥ v1 + v2 ⬝ᵥ v2 + v3 ⬝ᵥ v3 := by
    rw [norm_sq_eq_dotProduct]; change v ⬝ᵥ v = _; rw [hv_elim]; simp [add_assoc]
  have hFu_norm : (F *ᵥ v) ⬝ᵥ (F *ᵥ v) ≤ ‖F‖ ^ 2 * ‖u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (F.l2_opNorm_mulVec u) 2
    have hleft : ‖(EuclideanSpace.equiv n ℝ).symm (F *ᵥ u)‖ ^ 2 = (F *ᵥ v) ⬝ᵥ (F *ᵥ v) := by
      rw [norm_sq_eq_dotProduct]; rfl
    rwa [hleft, mul_pow] at hsq
  have hsupply : v ⬝ᵥ (fullSupplyDiag 1 (ε • 1) γ *ᵥ v) =
      (-1 + ε) * (v1 ⬝ᵥ v1) - ε * (v2 ⬝ᵥ v2) - γ ^ 2 * (v3 ⬝ᵥ v3) := by
    rw [hv_elim, fullSupplyDiag_def, leadingSupplyDiag_def]
    simp [Matrix.fromBlocks_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]; ring
  have hquad_eq : star v ⬝ᵥ ((-rawBMIMatrix Abar Adbar Dbar 1 (ε • 1) γ) *ᵥ v) =
      ((1 - ε) * (v1 ⬝ᵥ v1) + ε * (v2 ⬝ᵥ v2) + γ ^ 2 * (v3 ⬝ᵥ v3)) - (F *ᵥ v) ⬝ᵥ (F *ᵥ v) := by
    rw [star_trivial, rawBMIMatrix_def, Matrix.mul_one, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hsupply]; ring
  have hdiag_ge : c * ‖u‖ ^ 2 ≤ (1 - ε) * (v1 ⬝ᵥ v1) + ε * (v2 ⬝ᵥ v2) + γ ^ 2 * (v3 ⬝ᵥ v3) := by
    rw [hv_norm, mul_add, mul_add]
    exact add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v1 i)))
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v2 i))))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v3 i)))
  rw [hquad_eq]; linarith [mul_lt_mul_of_pos_right hF hu_pos]

/-- Midpoint small-gain specialization ($\varepsilon = 1/2$) for `tractableLMIMatrix`. -/
theorem tractableLMI_half_posDef (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) {γ : ℝ}
    (hF : ‖reducedBlockRow Abar Adbar Dbar‖ ^ 2 < 1 / 2)
    (hγ : ‖reducedBlockRow Abar Adbar Dbar‖ < γ) :
    (1 : Matrix n n ℝ).PosDef ∧ ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)).PosDef ∧ 0 < γ ∧
      (-tractableLMIMatrix Abar Adbar Dbar 1 ((1 / 2 : ℝ) • 1) γ).PosDef := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (norm_nonneg _) hγ
  have hγ_sq := pow_lt_pow_left₀ hγ (norm_nonneg _) two_ne_zero
  have hmin : ‖reducedBlockRow Abar Adbar Dbar‖ ^ 2 < min (1 - 1 / 2) (min (1 / 2) (γ ^ 2)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact lt_min hF (lt_min hF hγ_sq)
  obtain ⟨hQ, hYtilde, hLMI⟩ :=
    tractableLMI_trialPoint_posDef Abar Adbar Dbar (by norm_num : (0 : ℝ) < 1 / 2) hmin
  exact ⟨hQ, hYtilde, hγ_pos, hLMI⟩

end Feasibility

end TractableLMI

/-! ### 6. Rota–Baxter Deformed System Specializations (`m = n`) -/

section RotaBaxterStability

variable {n p : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p] [DecidableEq p]

/-- For a Rota–Baxter operator $P$ on $M_n(\mathbb{R})$ with $C P(B)$ invertible, solving
`tractableLMIMatrix` certifies manifold invariance, level-set bounds, $\ell_2$ summability, and
$x(k) \to 0$ when $\delta \equiv 0$. -/
theorem rotaBaxter_tractableLMI_asymptotic_stability
    {lam : ℝ} (P : RotaBaxterOperator lam (Matrix n n ℝ))
    (A Ad B C : Matrix n n ℝ) (D : Matrix n p ℝ) (hAdm : IsAdmissibleDeformation (P B) C)
    {Q Ytilde : Matrix n n ℝ} {γ : ℝ} (hQ : Q.PosDef) (hYtilde : Ytilde.PosDef)
    (hLMI : (-tractableLMIMatrix
      (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D) Q Ytilde γ).PosDef)
    {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n}
    (hTraj : IsReducedTrajectory
      (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D) τ x 0) :
    (∀ k : ℕ, slidingSurface C (x ((k : ℤ) + 1)) = 0) ∧
      (∀ k₀ k : ℕ, k₀ ≤ k → ‖x k‖ ≤ Real.sqrt
        (lyapunovKrasovskii Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) τ x k₀ /
          hQ.inv.isHermitian.minEigenvalue)) ∧
      Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
      Filter.Tendsto (fun k : ℕ ↦ x k) Filter.atTop (nhds 0) := by
  obtain ⟨hX, hY, hEquivSchur, _⟩ := tractableLMI_recovery_posDef_and_equiv
    (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D) hQ hYtilde γ
  have hSchur := hEquivSchur.mp hLMI
  exact ⟨slidingSurface_succ_eq_zero_of_isReducedTrajectory hAdm hTraj,
    fun _ _ hle ↦ norm_le_sqrt_lyapunovKrasovskii_of_le_of_schurBMIMatrix hX hY hSchur hTraj hle,
    (summable_and_tsum_norm_sq_le_of_schurBMIMatrix hX hY hSchur hTraj).1,
    tendsto_zero_of_schurBMIMatrix hX hY hSchur hTraj⟩

/-- For a Rota–Baxter operator $P$ on $M_n(\mathbb{R})$ with $C P(B)$ invertible, solving
`tractableLMIMatrix` certifies manifold invariance, cumulative $\mathcal{L}_2$-gain, and
infinite-horizon $\ell_2$-gain $\gamma / \sqrt{\mu}$ under zero extended initial conditions. -/
theorem rotaBaxter_tractableLMI_l2_gain
    {lam : ℝ} (P : RotaBaxterOperator lam (Matrix n n ℝ))
    (A Ad B C : Matrix n n ℝ) (D : Matrix n p ℝ) (hAdm : IsAdmissibleDeformation (P B) C)
    {Q Ytilde : Matrix n n ℝ} {γ : ℝ} (hQ : Q.PosDef) (hYtilde : Ytilde.PosDef) (hγ : 0 ≤ γ)
    (hLMI : (-tractableLMIMatrix
      (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D) Q Ytilde γ).PosDef)
    {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hTraj : IsReducedTrajectory
      (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D) τ x δ) :
    let hRaw : (-rawBMIMatrix
        (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D)
        Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) γ).PosDef :=
      (tractableLMI_recovery_posDef_and_equiv
        (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D)
        hQ hYtilde γ).2.2.2.mp hLMI
    let μ := hRaw.isHermitian.minEigenvalue
    (∀ k : ℕ, slidingSurface C (x ((k : ℤ) + 1)) = 0) ∧
      (∀ N : ℕ, ∑ k ∈ Finset.Icc 0 N, ‖x k‖ ^ 2 ≤
        (1 / μ) * (lyapunovKrasovskii Q⁻¹ (Q⁻¹ * Ytilde * Q⁻¹) τ x 0 +
          γ ^ 2 * ∑ k ∈ Finset.Icc 0 N, ‖δ k‖ ^ 2)) ∧
      (x 0 = 0 → (∀ i : Fin τ, x (-(i.1 + 1 : ℕ)) = 0) →
        Summable (fun k : ℕ ↦ ‖δ k‖ ^ 2) →
        Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) ∧
          Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2) ≤
            (γ / Real.sqrt μ) * Real.sqrt (∑' k : ℕ, ‖δ k‖ ^ 2)) := by
  obtain ⟨hX, hY, _, _⟩ := tractableLMI_recovery_posDef_and_equiv
    (reducedA (P B) C (P A)) (reducedAd (P B) C (P Ad)) (reducedD (P B) C D) hQ hYtilde γ
  intro hRaw μ
  exact ⟨slidingSurface_succ_eq_zero_of_isReducedTrajectory hAdm hTraj,
    fun N ↦ cumulative_l2_gain_bound hX hY hRaw hTraj N,
    fun hx0 hxhist hδ ↦ summable_and_l2_gain_of_zero_init hX hY hRaw hγ hx0 hxhist hTraj hδ⟩

end RotaBaxterStability

end Papers.arxiv_2605_08126
