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

public import Papers.arxiv_2605_08126.Defs
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quasi-Sliding Mode Reaching and Band Invariance

This module formalizes Section 4 (*Sliding Mode Control Framework*) of Marwa Ennaceur,
*"Study of Rota-Baxter Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures,
and Applications to Sliding Mode Control"* (`arXiv:2605.08126`), under standard Lean axioms:
closed-loop and sliding-surface dynamics, boundary-layer saturation bounds, uniform reaching-phase
state bounds with counterexamples and sharp repairs, Phase-1 contraction and finite-time reaching
at $T^*$ (including the $s^* = \phi$ boundary analysis), and Phase-2 positive band invariance.

## Main declarations

- `Papers.arxiv_2605_08126.closedLoopStep_eq_plant_smcControlLaw`,
  `Papers.arxiv_2605_08126.closedLoopTrajectory`,
  `Papers.arxiv_2605_08126.slidingPerturbationEta`,
  `Papers.arxiv_2605_08126.slidingSurface_step_eq_eta_sub`
- `Papers.arxiv_2605_08126.satEuclidean_of_norm_le`,
  `Papers.arxiv_2605_08126.norm_satEuclidean_le_div`,
  `Papers.arxiv_2605_08126.norm_satEuclidean_le_sqrt_card`
- `Papers.arxiv_2605_08126.reaching_r0_sufficient_counterexample_fin_two`,
  `Papers.arxiv_2605_08126.reaching_r0_sufficient_delay_counterexample_fin_one`,
  `Papers.arxiv_2605_08126.closedLoop_uniform_norm_and_eta_le_repaired`,
  `Papers.arxiv_2605_08126.closedLoop_uniform_norm_of_card_one_and_r0_le_rd0`
- `Papers.arxiv_2605_08126.slidingSurface_norm_step_le`,
  `Papers.arxiv_2605_08126.slidingSurface_iterated_contraction`,
  `Papers.arxiv_2605_08126.slidingSurface_reaching_at_reachingTimeBound`,
  `Papers.arxiv_2605_08126.slidingSurface_one_step_of_card_eq_one`,
  `Papers.arxiv_2605_08126.slidingSurface_boundary_sStar_eq_phi_counterexample_fin_two`
- `Papers.arxiv_2605_08126.slidingSurface_step_linear_of_norm_le`,
  `Papers.arxiv_2605_08126.slidingSurface_band_invariant`,
  `Papers.arxiv_2605_08126.rho_sufficient_mono_phi`

## Source correspondence & errata

`main.tex` (`arXiv:2605.08126`), Section 4; see `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_08126
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

private theorem eucMulVec_mul {l m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec (A * B) x = eucMulVec A (eucMulVec B x) := by ext i; simp [Matrix.mulVec_mulVec]

private theorem eucMulVec_sub_matrix {m n : Type*} [Fintype n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec (A - B) x = eucMulVec A x - eucMulVec B x := by ext i; simp [Matrix.sub_mulVec]

private theorem eucMulVec_smul_matrix {m n : Type*} [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec (c • A) x = c • eucMulVec A x := by ext i; simp [Matrix.smul_mulVec]

private theorem norm_eucMulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : ‖eucMulVec M x‖ ≤ ‖M‖ * ‖x‖ := by
  simpa [eucMulVec_def] using M.l2_opNorm_mulVec x

private theorem abs_apply_le_norm {m : Type*} [Fintype m]
    (s : EuclideanSpace ℝ m) (i : m) : |s i| ≤ ‖s‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖s j‖) (Finset.mem_univ i)

/-! ### 1. Closed-Loop Evolution and Sliding-Surface Dynamics -/

/-- Substituting $u_k = -K x_k - \rho\,\mathrm{sat}(C x_k / \phi)$ into the deformed plant
$A_P x_k + A_{d,P} x_{k-\tau} + B_P u_k + D \delta_k$ gives `closedLoopStep`. -/
theorem closedLoopStep_eq_plant_smcControlLaw {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    eucMulVec AP xk + eucMulVec AdP xdelay +
        eucMulVec BP (smcControlLaw K C ρ φ xk) + eucMulVec D δk =
      closedLoopStep AP AdP BP C K D ρ φ xk xdelay δk := by
  rw [smcControlLaw_def, closedLoopStep_def, map_sub, map_neg, map_smul,
    ← eucMulVec_mul, eucMulVec_sub_matrix]; abel

private def closedLoopForwardSeq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (τ : ℕ) (xInit : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) :
    ℕ → EuclideanSpace ℝ n
  | 0 => xInit 0
  | k + 1 =>
      let xk := closedLoopForwardSeq AP AdP BP C K D ρ φ τ xInit δ k
      let xdelay :=
        if _h : τ ≤ k then closedLoopForwardSeq AP AdP BP C K D ρ φ τ xInit δ (k - τ)
        else xInit ((k : ℤ) - τ)
      closedLoopStep AP AdP BP C K D ρ φ xk xdelay (δ k)

/-- Canonical $\mathbb{Z}$-indexed closed-loop trajectory matching `xInit` for $z \le 0$ and
evolving forward for $k \in \mathbb{N}$ via `closedLoopStep`. -/
def closedLoopTrajectory {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (τ : ℕ) (xInit : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) :
    ℤ → EuclideanSpace ℝ n :=
  fun z ↦ if 0 ≤ z then closedLoopForwardSeq AP AdP BP C K D ρ φ τ xInit δ z.toNat else xInit z

/-- `closedLoopTrajectory` coincides with the prescribed initial history `xInit` for $z \le 0$. -/
theorem closedLoopTrajectory_of_nonpos {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (τ : ℕ) (xInit : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p)
    {z : ℤ} (hz : z ≤ 0) :
    closedLoopTrajectory AP AdP BP C K D ρ φ τ xInit δ z = xInit z := by
  simp only [closedLoopTrajectory]; split_ifs with h0
  · obtain rfl : z = 0 := le_antisymm hz h0; simp [closedLoopForwardSeq]
  · rfl

/-- Every `closedLoopTrajectory` satisfies `IsClosedLoopTrajectory`. -/
theorem isClosedLoopTrajectory_closedLoopTrajectory {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (τ : ℕ) (xInit : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) :
    IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ
      (closedLoopTrajectory AP AdP BP C K D ρ φ τ xInit δ) δ := by
  rw [isClosedLoopTrajectory_iff]; intro k
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
  simp only [closedLoopTrajectory, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
    closedLoopForwardSeq]
  split_ifs with hτ hdelay
  · rw [show (k : ℤ) - τ = ((k - τ : ℕ) : ℤ) by omega, Int.toNat_natCast]
  all_goals first | omega | rfl

/-- Perturbation-plus-nominal sliding vector
$\eta_k := C(A_P - B_P K) x(k) + C A_{d,P} x(k - \tau) + C D \delta(k)$. -/
def slidingPerturbationEta {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    EuclideanSpace ℝ m :=
  eucMulVec (C * (AP - BP * K)) (x k) + eucMulVec (C * AdP) (x ((k : ℤ) - τ)) +
    eucMulVec (C * D) (δ k)

theorem slidingPerturbationEta_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    slidingPerturbationEta AP AdP BP C K D τ x δ k =
      eucMulVec (C * (AP - BP * K)) (x k) + eucMulVec (C * AdP) (x ((k : ℤ) - τ)) +
        eucMulVec (C * D) (δ k) := by rfl

/-- Expanded one-step sliding-surface evolution along any closed-loop trajectory. -/
theorem slidingSurface_step_eq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (k : ℕ) :
    slidingSurface C (x ((k : ℤ) + 1)) =
      eucMulVec (C * (AP - BP * K)) (x k) + eucMulVec (C * AdP) (x ((k : ℤ) - τ)) -
        ρ • eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x k))) +
        eucMulVec (C * D) (δ k) := by
  rw [isClosedLoopTrajectory_iff.mp htraj k, slidingSurface_def, closedLoopStep_def, map_add,
    map_sub, map_add, map_smul, ← eucMulVec_mul, ← eucMulVec_mul, ← eucMulVec_mul, ← eucMulVec_mul]

/-- Compact one-step sliding-surface evolution $s(k + 1) = \eta_k - \rho C B_P v_k$. -/
theorem slidingSurface_step_eq_eta_sub {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (k : ℕ) :
    slidingSurface C (x ((k : ℤ) + 1)) =
      slidingPerturbationEta AP AdP BP C K D τ x δ k -
        ρ • eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x k))) := by
  rw [slidingSurface_step_eq htraj k, slidingPerturbationEta_def]; abel

/-! ### 2. Boundary-Layer Saturation Estimates -/

/-- Scalar saturation acts linearly inside the boundary layer $|u| \le \phi > 0$. -/
theorem satScalar_of_abs_le {φ u : ℝ} (hφ : 0 < φ) (hu : |u| ≤ φ) : satScalar φ u = u / φ :=
  (eq_div_iff hφ.ne').mpr (by
    rw [satScalar_def, ite_eq_left_iff.mpr fun h ↦ (h hu).elim, div_mul_cancel₀ _ hφ.ne'])

/-- Scalar saturation evaluates to $1$ above the upper boundary $u > \phi > 0$. -/
theorem satScalar_of_lt {φ u : ℝ} (hφ : 0 < φ) (hu : φ < u) : satScalar φ u = 1 := by
  have hpos : 0 < u := lt_trans hφ hu
  have habs : ¬ |u| ≤ φ := not_le.mpr (hu.trans_eq (abs_of_pos hpos).symm)
  rw [satScalar_def, ite_eq_right_iff.mpr fun h ↦ (habs h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]

/-- Scalar saturation evaluates to $-1$ below the lower boundary $u < -\phi$ ($\phi > 0$). -/
theorem satScalar_of_lt_neg {φ u : ℝ} (hφ : 0 < φ) (hu : u < -φ) : satScalar φ u = -1 := by
  have hneg : u < 0 := by linarith
  have habs : ¬ |u| ≤ φ := by rw [abs_of_neg hneg]; linarith
  rw [satScalar_def, ite_eq_right_iff.mpr fun h ↦ (habs h).elim,
    ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hneg.le) h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hneg).elim]

/-- Global unit bound $|\mathrm{sat}(u / \phi)| \le 1$ for $\phi > 0$. -/
theorem abs_satScalar_le_one {φ u : ℝ} (hφ : 0 < φ) : |satScalar φ u| ≤ 1 := by
  rw [satScalar_def]; split_ifs with h1
  · rw [abs_div, abs_of_pos hφ]; exact (div_le_one hφ).mpr h1
  all_goals simp

/-- Componentwise contraction bound $|\mathrm{sat}(u / \phi)| \le |u| / \phi$ for $\phi > 0$. -/
theorem abs_satScalar_le_abs_div {φ u : ℝ} (hφ : 0 < φ) : |satScalar φ u| ≤ |u| / φ := by
  rw [satScalar_def]; split_ifs with h1 h2 h3
  · rw [abs_div, abs_of_pos hφ]
  · rw [abs_one]; exact (one_le_div hφ).mpr (not_le.mp h1).le
  · rw [abs_neg, abs_one]; exact (one_le_div hφ).mpr (not_le.mp h1).le
  · rw [abs_zero]; positivity

/-- Euclidean linear-regime reduction: when $\|s\|_2 \le \phi$ and $\phi > 0$,
$\mathrm{sat}(s / \phi) = \phi^{-1} s$. -/
theorem satEuclidean_of_norm_le {m : Type*} [Fintype m] {φ : ℝ} {s : EuclideanSpace ℝ m}
    (hφ : 0 < φ) (hs : ‖s‖ ≤ φ) : satEuclidean φ s = φ⁻¹ • s := by
  rw [eq_comm, inv_smul_eq_iff₀ hφ.ne']; ext i
  simp [satScalar_of_abs_le hφ ((abs_apply_le_norm s i).trans hs), mul_div_cancel₀ _ hφ.ne']

/-- Euclidean saturation contraction bound $\|\mathrm{sat}(s / \phi)\|_2 \le \|s\|_2 / \phi$. -/
theorem norm_satEuclidean_le_div {m : Type*} [Fintype m] {φ : ℝ} (hφ : 0 < φ)
    (s : EuclideanSpace ℝ m) : ‖satEuclidean φ s‖ ≤ ‖s‖ / φ := by
  refine (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hφ.le)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, div_pow, EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [satEuclidean_apply, Real.norm_eq_abs, Real.norm_eq_abs, ← div_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_satScalar_le_abs_div hφ) 2

/-- Sharp uniform $\ell_2$ bound $\|\mathrm{sat}(s / \phi)\|_2 \le \sqrt{\mathrm{card}(m)}$. -/
theorem norm_satEuclidean_le_sqrt_card {m : Type*} [Fintype m] {φ : ℝ} (hφ : 0 < φ)
    (s : EuclideanSpace ℝ m) : ‖satEuclidean φ s‖ ≤ Real.sqrt (Fintype.card m) := by
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ) ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
  rw [satEuclidean_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_satScalar_le_one hφ) 2

/-- On a scalar sliding surface ($\mathrm{card}(m) = 1$), $\|\mathrm{sat}(s / \phi)\|_2 \le 1$. -/
theorem norm_satEuclidean_le_one_of_card_eq_one {m : Type*} [Fintype m] {φ : ℝ}
    (hm : Fintype.card m = 1) (hφ : 0 < φ) (s : EuclideanSpace ℝ m) :
    ‖satEuclidean φ s‖ ≤ 1 := by simpa [hm] using norm_satEuclidean_le_sqrt_card hφ s

/-! ### 3. Uniform Reaching-Phase State Bounds and Counterexamples -/

/-- **Counterexample (multi-input Euclidean saturation norm)**: on `Fin 2` ($m = n = p = 2$), a
genuine closed-loop trajectory satisfies admissibility, $\|A_P - B_P K\|_{\mathrm{op}} < 1$, the
initial bounds, and the unscaled sufficient inequality for $r_0$, yet $\|x(1)\|_2 = \sqrt{2} >
r_0$ because $\|\mathrm{sat}(C x(0)/\phi)\|_2 = \sqrt{2} > 1$. -/
theorem reaching_r0_sufficient_counterexample_fin_two :
    ∃ (AP AdP BP C K D : Matrix (Fin 2) (Fin 2) ℝ) (ρ ρmax φ r0 rd0 δmax : ℝ) (τ : ℕ)
      (x : ℤ → EuclideanSpace ℝ (Fin 2)) (δ : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < τ ∧ 0 < φ ∧ 0 < ρ ∧ ρ ≤ ρmax ∧
      IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ ∧ IsAdmissibleDeformation BP C ∧
      ‖AP - BP * K‖ < 1 ∧ ‖x 0‖ ≤ r0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ τ → ‖x (-(j : ℤ))‖ ≤ rd0) ∧ (∀ k : ℕ, ‖δ k‖ ≤ δmax) ∧
      (‖AdP‖ * rd0 + ρmax * ‖BP‖ + δmax * ‖D‖) / (1 - ‖AP - BP * K‖) ≤ r0 ∧
      ‖x 1‖ = Real.sqrt 2 ∧ r0 < ‖x 1‖ := by
  let xInit : ℤ → EuclideanSpace ℝ (Fin 2) := fun z ↦
    if z = 0 then WithLp.toLp 2 ![-1 / 2, -1 / 2] else 0
  let δ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x := closedLoopTrajectory (n := Fin 2) (m := Fin 2) (p := Fin 2)
    0 0 1 1 0 0 1 (1 / 10) 1 xInit δ
  have htraj : IsClosedLoopTrajectory 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 10) 1 x δ :=
    isClosedLoopTrajectory_closedLoopTrajectory _ _ _ _ _ _ _ _ _ _ _
  have hx_le : ∀ {z : ℤ}, z ≤ 0 → x z = xInit z := fun hz ↦
    closedLoopTrajectory_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hz
  have hx0 : x 0 = WithLp.toLp 2 ![-1 / 2, -1 / 2] := by rw [hx_le le_rfl]; simp [xInit]
  have hx1 : x 1 = WithLp.toLp 2 ![1, 1] := by
    have hstep := isClosedLoopTrajectory_iff.mp htraj 0
    simp only [Nat.cast_zero, zero_add] at hstep; rw [hstep, closedLoopStep_def, hx0]
    have hsat : satScalar (10 : ℝ)⁻¹ (-1 / 2) = -1 :=
      satScalar_of_lt_neg (by norm_num) (by norm_num)
    ext i; fin_cases i <;> simp [δ, slidingSurface_def, eucMulVec_def, hsat]
  refine ⟨0, 0, 1, 1, 0, 0, 1, 1, 1 / 10, 11 / 10, 0, 0, 1, x, δ,
    by omega, by norm_num, by norm_num, le_rfl, htraj, by simp [isAdmissibleDeformation_iff],
    by simp, ?_, ?_, fun _ ↦ by simp [δ], by simp; norm_num, ?_, ?_⟩
  · rw [hx0]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  · intro j hj1 hjτ
    obtain rfl : j = 1 := by omega
    rw [hx_le (by omega)]; simp [xInit]
  · rw [hx1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  · rw [hx1]; refine (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num

/-- **Counterexample (post-activation delayed state with $r_{d,0} < r_0$)**: on `Fin 1` with
$\tau = 1$, $\rho = \rho_{\max} = 1/10 > 0$, and $r_{d,0} = 0 < 1 = r_0$, a genuine closed-loop
trajectory satisfies admissibility, $\|A_P - B_P K\|_{\mathrm{op}} = 1/10 < 1$, the initial
bounds, and the unmaxed condition for $r_0$, yet $\|x(2)\|_2 = 2 > r_0$ and
$\|\eta_1\|_2 = 2 > 1/10 = \alpha_0$. -/
theorem reaching_r0_sufficient_delay_counterexample_fin_one :
    ∃ (AP AdP BP C K D : Matrix (Fin 1) (Fin 1) ℝ) (ρ ρmax φ r0 rd0 δmax : ℝ) (τ : ℕ)
      (x : ℤ → EuclideanSpace ℝ (Fin 1)) (δ : ℕ → EuclideanSpace ℝ (Fin 1)),
      0 < τ ∧ 0 < φ ∧ 0 < ρ ∧ ρ ≤ ρmax ∧
      IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ ∧ IsAdmissibleDeformation BP C ∧
      ‖AP - BP * K‖ < 1 ∧ ‖x 0‖ ≤ r0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ τ → ‖x (-(j : ℤ))‖ ≤ rd0) ∧ (∀ k : ℕ, ‖δ k‖ ≤ δmax) ∧
      (‖AdP‖ * rd0 + ρmax * ‖BP‖ + δmax * ‖D‖) / (1 - ‖AP - BP * K‖) ≤ r0 ∧
      ‖x 2‖ = 2 ∧ r0 < ‖x 2‖ ∧
      alpha0Bound AP AdP BP C K D r0 rd0 δmax <
        ‖slidingPerturbationEta AP AdP BP C K D τ x δ 1‖ := by
  let AP : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
  let AdP : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let xInit : ℤ → EuclideanSpace ℝ (Fin 1) := fun z ↦ if z = 0 then WithLp.toLp 2 ![1] else 0
  let δ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x := closedLoopTrajectory (n := Fin 1) (m := Fin 1) (p := Fin 1)
    AP AdP 1 1 0 0 (1 / 10) (1 / 2) 1 xInit δ
  have htraj : IsClosedLoopTrajectory AP AdP (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 10) (1 / 2) 1 x δ :=
    isClosedLoopTrajectory_closedLoopTrajectory _ _ _ _ _ _ _ _ _ _ _
  have hx_le : ∀ {z : ℤ}, z ≤ 0 → x z = xInit z := fun hz ↦
    closedLoopTrajectory_of_nonpos _ _ _ _ _ _ _ _ _ _ _ hz
  have hx0 : x 0 = WithLp.toLp 2 ![1] := by rw [hx_le le_rfl]; simp [xInit]
  have hxm1 : x (-1) = 0 := by rw [hx_le (by omega)]; simp [xInit]
  have hx1 : x 1 = 0 := by
    have hstep0 := isClosedLoopTrajectory_iff.mp htraj 0
    norm_num at hstep0; rw [hstep0, closedLoopStep_def, hx0, hxm1]
    have hsat : satScalar (2⁻¹ : ℝ) 1 = 1 := satScalar_of_lt (by norm_num) (by norm_num)
    ext i; fin_cases i
    simp only [AP, AdP, δ, mul_zero, sub_zero, map_zero, add_zero, one_div, Fin.zero_eta,
      Fin.isValue, PiLp.sub_apply, eucMulVec_apply, PiLp.smul_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, satEuclidean_apply, slidingSurface_ofLp, Matrix.cons_val_fin_one,
      smul_eq_mul, PiLp.zero_apply, hsat]
    norm_num
  have hx2 : x 2 = WithLp.toLp 2 ![2] := by
    have hstep1 := isClosedLoopTrajectory_iff.mp htraj 1
    norm_num at hstep1; rw [hstep1, closedLoopStep_def, hx1, hx0]
    ext i; fin_cases i
    simp [AP, AdP, δ, slidingSurface_def, satEuclidean_def, satScalar_def, eucMulVec_def,
      Matrix.smul_mulVec]
  have hnorm2 : ‖(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]; rw [Real.sqrt_sq (by norm_num)]
  have hAP_norm : ‖AP‖ = 1 / 10 := by
    dsimp only [AP]; rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      Matrix.l2_opNorm_one, mul_one]
  refine ⟨AP, AdP, 1, 1, 0, 0, 1 / 10, 1 / 10, 1 / 2, 1, 0, 0, 1, x, δ,
    by omega, by norm_num, by norm_num, le_rfl, htraj, by simp [isAdmissibleDeformation_iff],
    by rw [Matrix.mul_zero, sub_zero, hAP_norm]; norm_num, ?_, ?_, fun _ ↦ by simp [δ],
    by rw [Matrix.mul_zero, sub_zero, hAP_norm, Matrix.l2_opNorm_one]; norm_num,
    by rw [hx2, hnorm2], by rw [hx2, hnorm2]; norm_num, ?_⟩
  · rw [hx0, EuclideanSpace.norm_eq, Fin.sum_univ_one]; norm_num
  · intro j hj1 hjτ
    obtain rfl : j = 1 := by omega
    rw [hx_le (by omega)]; simp [xInit]
  · have hη1 : slidingPerturbationEta (n := Fin 1) (m := Fin 1) (p := Fin 1)
        AP AdP 1 1 0 0 1 x δ 1 = WithLp.toLp 2 ![2] := by
      simp only [slidingPerturbationEta_def, sub_zero, one_mul]
      norm_num [hx1, hx0]
      ext i; fin_cases i; simp [AdP, δ, eucMulVec_def, Matrix.smul_mulVec]
    rw [alpha0Bound_def, Matrix.mul_zero, sub_zero, Matrix.one_mul, hAP_norm, hη1, hnorm2]
    norm_num

/-- **Sharp repaired uniform state and $\alpha_0$ bound**: along any closed-loop trajectory, if
$\|A_P - B_P K\|_{\mathrm{op}} r_0 + \|A_{d,P}\|_{\mathrm{op}} \max(r_0, r_{d,0}) +
\rho_{\max} \sqrt{\mathrm{card}(m)} \|B_P\|_{\mathrm{op}} + \delta_{\max} \|D\|_{\mathrm{op}}
\le r_0$, then $\|x(k)\|_2 \le r_0$, $\|x(k - \tau)\|_2 \le \max(r_0, r_{d,0})$, and
$\|\eta_k\|_2 \le \alpha_{0,\mathrm{rep}}$ hold for every $k \in \mathbb{N}$. -/
theorem closedLoop_uniform_norm_and_eta_le_repaired {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ ρmax φ r0 rd0 δmax : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ)
    (hφ : 0 < φ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρmax) (hx0 : ‖x 0‖ ≤ r0)
    (hxd : ∀ j : ℕ, 1 ≤ j → j ≤ τ → ‖x (-(j : ℤ))‖ ≤ rd0) (hδ : ∀ k : ℕ, ‖δ k‖ ≤ δmax)
    (hr0 : ‖AP - BP * K‖ * r0 + ‖AdP‖ * max r0 rd0 +
      ρmax * Real.sqrt (Fintype.card m) * ‖BP‖ + δmax * ‖D‖ ≤ r0) :
    (∀ k : ℕ, ‖x k‖ ≤ r0) ∧ (∀ k : ℕ, ‖x ((k : ℤ) - τ)‖ ≤ max r0 rd0) ∧
      (∀ k : ℕ, ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤
        alpha0BoundRepaired AP AdP BP C K D r0 rd0 δmax) := by
  have hstate : ∀ k : ℕ, ‖x k‖ ≤ r0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simpa using hx0
      | succ k =>
        have hdelay : ‖x ((k : ℤ) - τ)‖ ≤ max r0 rd0 := by
          by_cases hτ : τ ≤ k
          · rw [show (k : ℤ) - τ = ((k - τ : ℕ) : ℤ) by omega]
            exact (ih (k - τ) (by omega)).trans (le_max_left r0 rd0)
          · rw [show (k : ℤ) - τ = -((τ - k : ℕ) : ℤ) by omega]
            exact (hxd (τ - k) (by omega) (by omega)).trans (le_max_right r0 rd0)
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
          isClosedLoopTrajectory_iff.mp htraj k, closedLoopStep_def]
        have h1 := (norm_eucMulVec_le (AP - BP * K) (x k)).trans
          (mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_self k)) (norm_nonneg _))
        have h2 := (norm_eucMulVec_le AdP (x ((k : ℤ) - τ))).trans
          (mul_le_mul_of_nonneg_left hdelay (norm_nonneg _))
        have h3 : ‖ρ • eucMulVec BP (satEuclidean φ (slidingSurface C (x k)))‖ ≤
            ρmax * Real.sqrt (Fintype.card m) * ‖BP‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ0]
          have hbp := (norm_eucMulVec_le BP (satEuclidean φ (slidingSurface C (x k)))).trans
            (mul_le_mul_of_nonneg_left (norm_satEuclidean_le_sqrt_card hφ _) (norm_nonneg _))
          linarith [mul_le_mul hρ hbp (norm_nonneg _) (hρ0.trans hρ)]
        have h4 := (norm_eucMulVec_le D (δ k)).trans
          (mul_le_mul_of_nonneg_left (hδ k) (norm_nonneg D))
        have htri1 := norm_add_le
          (eucMulVec (AP - BP * K) (x k) + eucMulVec AdP (x ((k : ℤ) - τ)) -
            ρ • eucMulVec BP (satEuclidean φ (slidingSurface C (x k)))) (eucMulVec D (δ k))
        have htri2 := norm_sub_le
          (eucMulVec (AP - BP * K) (x k) + eucMulVec AdP (x ((k : ℤ) - τ)))
          (ρ • eucMulVec BP (satEuclidean φ (slidingSurface C (x k))))
        linarith [norm_add_le (eucMulVec (AP - BP * K) (x k)) (eucMulVec AdP (x ((k : ℤ) - τ)))]
  have hdelay_all : ∀ k : ℕ, ‖x ((k : ℤ) - τ)‖ ≤ max r0 rd0 := fun k ↦ by
    by_cases hτ : τ ≤ k
    · rw [show (k : ℤ) - τ = ((k - τ : ℕ) : ℤ) by omega]
      exact (hstate (k - τ)).trans (le_max_left r0 rd0)
    · rw [show (k : ℤ) - τ = -((τ - k : ℕ) : ℤ) by omega]
      exact (hxd (τ - k) (by omega) (by omega)).trans (le_max_right r0 rd0)
  refine ⟨hstate, hdelay_all, fun k ↦ ?_⟩
  rw [slidingPerturbationEta_def, alpha0BoundRepaired_def, alpha0Bound_def]
  have h1 := (norm_eucMulVec_le (C * (AP - BP * K)) (x k)).trans
    (mul_le_mul_of_nonneg_left (hstate k) (norm_nonneg _))
  have h2 := (norm_eucMulVec_le (C * AdP) (x ((k : ℤ) - τ))).trans
    (mul_le_mul_of_nonneg_left (hdelay_all k) (norm_nonneg _))
  have h3 := (norm_eucMulVec_le (C * D) (δ k)).trans
    (mul_le_mul_of_nonneg_left (hδ k) (norm_nonneg _))
  have htri1 := norm_add_le
    (eucMulVec (C * (AP - BP * K)) (x k) + eucMulVec (C * AdP) (x ((k : ℤ) - τ)))
    (eucMulVec (C * D) (δ k))
  linarith [norm_add_le (eucMulVec (C * (AP - BP * K)) (x k))
    (eucMulVec (C * AdP) (x ((k : ℤ) - τ)))]

/-- Quotient form of the sharp repaired uniform state bound under $\|A_P - B_P K\|_{\mathrm{op}}
< 1$. -/
theorem closedLoop_uniform_norm_of_opNorm_lt_one_repaired {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ ρmax φ r0 rd0 δmax : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ)
    (hφ : 0 < φ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρmax) (hx0 : ‖x 0‖ ≤ r0)
    (hxd : ∀ j : ℕ, 1 ≤ j → j ≤ τ → ‖x (-(j : ℤ))‖ ≤ rd0) (hδ : ∀ k : ℕ, ‖δ k‖ ≤ δmax)
    (hK : ‖AP - BP * K‖ < 1)
    (hr0 : (‖AdP‖ * max r0 rd0 + ρmax * Real.sqrt (Fintype.card m) * ‖BP‖ + δmax * ‖D‖) /
      (1 - ‖AP - BP * K‖) ≤ r0) :
    (∀ k : ℕ, ‖x k‖ ≤ r0) ∧ (∀ k : ℕ, ‖x ((k : ℤ) - τ)‖ ≤ max r0 rd0) ∧
      (∀ k : ℕ, ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤
        alpha0BoundRepaired AP AdP BP C K D r0 rd0 δmax) := by
  have hmul := (div_le_iff₀ (sub_pos.mpr hK)).mp hr0
  exact closedLoop_uniform_norm_and_eta_le_repaired htraj hφ hρ0 hρ hx0 hxd hδ (by linarith)

/-- When $\mathrm{card}(m) = 1$ and $r_0 \le r_{d,0}$, the paper's displayed sufficient inequality
for $r_0$ guarantees $\|x(k)\|_2 \le r_0$ and $\|\eta_k\|_2 \le \alpha_0$ for all $k \in
\mathbb{N}$. -/
theorem closedLoop_uniform_norm_of_card_one_and_r0_le_rd0 {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ ρmax φ r0 rd0 δmax : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hm : Fintype.card m = 1) (hrd : r0 ≤ rd0)
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ)
    (hφ : 0 < φ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρmax) (hx0 : ‖x 0‖ ≤ r0)
    (hxd : ∀ j : ℕ, 1 ≤ j → j ≤ τ → ‖x (-(j : ℤ))‖ ≤ rd0) (hδ : ∀ k : ℕ, ‖δ k‖ ≤ δmax)
    (hK : ‖AP - BP * K‖ < 1)
    (hr0 : (‖AdP‖ * rd0 + ρmax * ‖BP‖ + δmax * ‖D‖) / (1 - ‖AP - BP * K‖) ≤ r0) :
    (∀ k : ℕ, ‖x k‖ ≤ r0) ∧
      (∀ k : ℕ, ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤
        alpha0Bound AP AdP BP C K D r0 rd0 δmax) := by
  have hmax : max r0 rd0 = rd0 := max_eq_right hrd
  have hr0' : (‖AdP‖ * max r0 rd0 + ρmax * Real.sqrt (Fintype.card m) * ‖BP‖ + δmax * ‖D‖) /
      (1 - ‖AP - BP * K‖) ≤ r0 := by simpa [hmax, hm] using hr0
  obtain ⟨hx_all, _, hη_all⟩ :=
    closedLoop_uniform_norm_of_opNorm_lt_one_repaired htraj hφ hρ0 hρ hx0 hxd hδ hK hr0'
  exact ⟨hx_all, fun k ↦ by simpa [alpha0BoundRepaired_def, hmax] using hη_all k⟩

/-! ### 4. Proposition 4.2(a): Phase-1 Contraction, Reaching Time $T^*$, and Boundary Case -/

/-- One-step QSM contraction estimate $\|s(k + 1)\|_2 \le \alpha_0 + \beta \|s(k)\|_2$. -/
theorem slidingSurface_norm_step_le {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ α0 : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (hφ : 0 < φ) (hρ : 0 ≤ ρ) {k : ℕ}
    (hη : ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤ α0) :
    ‖slidingSurface C (x ((k : ℤ) + 1))‖ ≤
      α0 + qsmBeta (C * BP) ρ φ * ‖slidingSurface C (x k)‖ := by
  rw [slidingSurface_step_eq_eta_sub htraj k, qsmBeta_def]
  have htri := norm_sub_le (slidingPerturbationEta AP AdP BP C K D τ x δ k)
    (ρ • eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x k))))
  have hsmul : ‖ρ • eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x k)))‖ ≤
      ρ * ‖C * BP‖ / φ * ‖slidingSurface C (x k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ]
    have hmul := (norm_eucMulVec_le (C * BP) (satEuclidean φ (slidingSurface C (x k)))).trans
      (mul_le_mul_of_nonneg_left (norm_satEuclidean_le_div hφ _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hmul hρ).trans_eq (by ring)
  linarith

/-- Nonnegativity of $\beta = \rho \|C B_P\|_{\mathrm{op}} / \phi$ for $\rho \ge 0$, $\phi > 0$. -/
theorem qsmBeta_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (CBP : Matrix m m ℝ) {ρ φ : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 < φ) : 0 ≤ qsmBeta CBP ρ φ := by
  rw [qsmBeta_def]; positivity

/-- Exact characterization of strict contractivity $\beta < 1$ for $\phi > 0$. -/
theorem qsmBeta_lt_one_iff {m : Type*} [Fintype m] [DecidableEq m]
    {CBP : Matrix m m ℝ} {ρ φ : ℝ} (hφ : 0 < φ) : qsmBeta CBP ρ φ < 1 ↔ ρ * ‖CBP‖ < φ := by
  rw [qsmBeta_def, div_lt_one hφ]

/-- Strict contractivity and fixed-point bounds when $0 < \alpha_0 < \phi$, $\rho \ge 0$, and
$\rho \|C B_P\|_{\mathrm{op}} \le \phi - \alpha_0$. -/
theorem qsmBeta_and_fixedPoint_of_pos {m : Type*} [Fintype m] [DecidableEq m]
    {CBP : Matrix m m ℝ} {ρ φ α0 : ℝ}
    (hα0 : 0 < α0) (hαφ : α0 < φ) (hρ : 0 ≤ ρ) (hgain : ρ * ‖CBP‖ ≤ φ - α0) :
    0 ≤ qsmBeta CBP ρ φ ∧ qsmBeta CBP ρ φ < 1 ∧ qsmFixedPoint α0 (qsmBeta CBP ρ φ) ≤ φ ∧
      (qsmFixedPoint α0 (qsmBeta CBP ρ φ) < φ ↔ ρ * ‖CBP‖ < φ - α0) := by
  have hφ : 0 < φ := lt_trans hα0 hαφ
  have hβ1 : qsmBeta CBP ρ φ < 1 := (qsmBeta_lt_one_iff hφ).mpr (by linarith)
  have h1β : 0 < 1 - qsmBeta CBP ρ φ := sub_pos.mpr hβ1
  have hprod : φ * (1 - qsmBeta CBP ρ φ) = φ - ρ * ‖CBP‖ := by rw [qsmBeta_def]; field_simp
  refine ⟨qsmBeta_nonneg CBP hρ hφ, hβ1, ?_, ?_⟩
  · rw [qsmFixedPoint_def, div_le_iff₀ h1β, hprod]; linarith
  · rw [qsmFixedPoint_def, div_lt_iff₀ h1β, hprod]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict contractivity and $s^* < \phi$ allowing $\alpha_0 = 0$ whenever $0 \le \alpha_0$,
$\rho \ge 0$, and $\rho \|C B_P\|_{\mathrm{op}} < \phi - \alpha_0$. -/
theorem qsmBeta_and_fixedPoint_of_strict {m : Type*} [Fintype m] [DecidableEq m]
    {CBP : Matrix m m ℝ} {ρ φ α0 : ℝ}
    (hα0 : 0 ≤ α0) (hρ : 0 ≤ ρ) (hgain : ρ * ‖CBP‖ < φ - α0) :
    0 ≤ qsmBeta CBP ρ φ ∧ qsmBeta CBP ρ φ < 1 ∧ qsmFixedPoint α0 (qsmBeta CBP ρ φ) < φ := by
  have hφ : 0 < φ := by linarith [mul_nonneg hρ (norm_nonneg CBP)]
  have hβ1 : qsmBeta CBP ρ φ < 1 := (qsmBeta_lt_one_iff hφ).mpr (by linarith)
  have h1β : 0 < 1 - qsmBeta CBP ρ φ := sub_pos.mpr hβ1
  have hprod : φ * (1 - qsmBeta CBP ρ φ) = φ - ρ * ‖CBP‖ := by rw [qsmBeta_def]; field_simp
  refine ⟨qsmBeta_nonneg CBP hρ hφ, hβ1, ?_⟩
  rw [qsmFixedPoint_def, div_lt_iff₀ h1β, hprod]; linarith

/-- Iterated affine contraction toward $s^* = \alpha_0 / (1 - \beta)$:
$\|s(k)\|_2 - s^* \le \beta^k (\|s(0)\|_2 - s^*)$ for all $k \in \mathbb{N}$. -/
theorem slidingSurface_iterated_contraction {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ α0 : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (hφ : 0 < φ) (hρ : 0 ≤ ρ)
    (hη : ∀ k : ℕ, ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤ α0)
    (hβ1 : qsmBeta (C * BP) ρ φ < 1) (k : ℕ) :
    ‖slidingSurface C (x k)‖ - qsmFixedPoint α0 (qsmBeta (C * BP) ρ φ) ≤
      (qsmBeta (C * BP) ρ φ) ^ k *
        (‖slidingSurface C (x 0)‖ - qsmFixedPoint α0 (qsmBeta (C * BP) ρ φ)) := by
  set β := qsmBeta (C * BP) ρ φ; set sStar := qsmFixedPoint α0 β
  have hβ0 : 0 ≤ β := qsmBeta_nonneg (C * BP) hρ hφ
  have hfp : α0 + β * sStar = sStar := by
    simp only [sStar, qsmFixedPoint_def]; field_simp [(sub_pos.mpr hβ1).ne']; ring
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := slidingSurface_norm_step_le htraj hφ hρ (hη k)
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hstep
    calc
      ‖slidingSurface C (x (k + 1 : ℕ))‖ - sStar ≤ β * (‖slidingSurface C (x k)‖ - sStar) := by
        linarith
      _ ≤ β * (β ^ k * (‖slidingSurface C (x 0)‖ - sStar)) := mul_le_mul_of_nonneg_left ih hβ0
      _ = β ^ (k + 1) * (‖slidingSurface C (x 0)‖ - sStar) := by rw [pow_succ', mul_assoc]

/-- Immediate band membership at $k = 0$ when $\|s(0)\|_2 \le \phi$. -/
theorem slidingSurface_reaching_zero_of_norm_le {n m : Type*} [Fintype n] [Fintype m]
    {C : Matrix m n ℝ} {φ : ℝ} {x : ℤ → EuclideanSpace ℝ n}
    (hs0 : ‖slidingSurface C (x 0)‖ ≤ φ) : ∃ k ≤ 0, ‖slidingSurface C (x k)‖ ≤ φ := ⟨0, le_rfl, hs0⟩

/-- When $\beta = 0$ and $\alpha_0 < \phi$, the trajectory enters the interior of the QSM band in
one step ($\|s(1)\|_2 \le \alpha_0 < \phi$). -/
theorem slidingSurface_reaching_one_of_beta_eq_zero {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ α0 : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (hφ : 0 < φ) (hρ : 0 ≤ ρ)
    (hη0 : ‖slidingPerturbationEta AP AdP BP C K D τ x δ 0‖ ≤ α0)
    (hβ0 : qsmBeta (C * BP) ρ φ = 0) (hαφ : α0 < φ) :
    ‖slidingSurface C (x 1)‖ < φ ∧ ‖slidingSurface C (x 1)‖ ≤ φ := by
  have hstep := slidingSurface_norm_step_le htraj hφ hρ hη0
  simp only [Nat.cast_zero, zero_add, hβ0, zero_mul, add_zero] at hstep
  exact ⟨lt_of_le_of_lt hstep hαφ, (lt_of_le_of_lt hstep hαφ).le⟩

/-- **Finite-time QSM band entry at $T^*$**: when $\beta \in (0, 1)$ and $s^* < \phi < \|s(0)\|_2$,
$\|s(T^*)\|_2 \le \phi$ at $T^* = \mathrm{reachingTimeBound}(\|s(0)\|_2, \phi, s^*, \beta)$. -/
theorem slidingSurface_reaching_at_reachingTimeBound {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ α0 : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (hφ : 0 < φ) (hρ : 0 ≤ ρ)
    (hη : ∀ k : ℕ, ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤ α0)
    (hβ0 : 0 < qsmBeta (C * BP) ρ φ) (hβ1 : qsmBeta (C * BP) ρ φ < 1)
    (hsφ : qsmFixedPoint α0 (qsmBeta (C * BP) ρ φ) < φ) (hφs0 : φ < ‖slidingSurface C (x 0)‖) :
    let β := qsmBeta (C * BP) ρ φ; let sStar := qsmFixedPoint α0 β
    let T := reachingTimeBound ‖slidingSurface C (x 0)‖ φ sStar β
    ‖slidingSurface C (x T)‖ ≤ φ ∧ ∃ k ≤ T, ‖slidingSurface C (x k)‖ ≤ φ := by
  dsimp only; set β := qsmBeta (C * BP) ρ φ; set sStar := qsmFixedPoint α0 β
  set s0 := ‖slidingSurface C (x 0)‖; let T := reachingTimeBound s0 φ sStar β
  have hiter := slidingSurface_iterated_contraction htraj hφ hρ hη hβ1 T
  have hden_pos : 0 < φ - sStar := sub_pos.mpr hsφ
  have hnum_pos : 0 < s0 - sStar := sub_pos.mpr (lt_trans hsφ hφs0)
  have hceil : Real.log ((s0 - sStar) / (φ - sStar)) / Real.log (1 / β) ≤ (T : ℝ) := by
    rw [show T = _ from reachingTimeBound_def s0 φ sStar β]; exact Nat.le_ceil _
  have hmul_log := (div_le_iff₀ (Real.log_pos (one_lt_one_div hβ0 hβ1))).mp hceil
  have hlog_pow : Real.log (β ^ T) ≤ Real.log ((φ - sStar) / (s0 - sStar)) := by
    rw [Real.log_pow, Real.log_div hden_pos.ne' hnum_pos.ne']
    rw [Real.log_div hnum_pos.ne' hden_pos.ne', one_div, Real.log_inv] at hmul_log; linarith
  have hpow_le := (Real.log_le_log_iff (pow_pos hβ0 T) (div_pos hden_pos hnum_pos)).mp hlog_pow
  have hprod_le : β ^ T * (s0 - sStar) ≤ φ - sStar := (le_div_iff₀ hnum_pos).mp hpow_le
  have hT_le : ‖slidingSurface C (x T)‖ ≤ φ := by linarith
  exact ⟨hT_le, T, le_rfl, hT_le⟩

/-- **Combined end-to-end reaching theorem**: wiring the sharp repaired state-bound hypotheses and
strict gain condition $\rho \|C B_P\|_{\mathrm{op}} < \phi - \alpha_{0,\mathrm{rep}}$ directly to
finite-time QSM band entry. -/
theorem closedLoop_repaired_reaching {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ ρmax φ r0 rd0 δmax : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ)
    (hφ : 0 < φ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρmax) (hx0 : ‖x 0‖ ≤ r0)
    (hxd : ∀ j : ℕ, 1 ≤ j → j ≤ τ → ‖x (-(j : ℤ))‖ ≤ rd0) (hδ : ∀ k : ℕ, ‖δ k‖ ≤ δmax)
    (hr0 : ‖AP - BP * K‖ * r0 + ‖AdP‖ * max r0 rd0 +
      ρmax * Real.sqrt (Fintype.card m) * ‖BP‖ + δmax * ‖D‖ ≤ r0)
    (hgain : ρ * ‖C * BP‖ < φ - alpha0BoundRepaired AP AdP BP C K D r0 rd0 δmax) :
    let α0 := alpha0BoundRepaired AP AdP BP C K D r0 rd0 δmax
    let β := qsmBeta (C * BP) ρ φ; let sStar := qsmFixedPoint α0 β
    ∃ k ≤ max 1 (reachingTimeBound ‖slidingSurface C (x 0)‖ φ sStar β),
      ‖slidingSurface C (x k)‖ ≤ φ := by
  dsimp only; set α0 := alpha0BoundRepaired AP AdP BP C K D r0 rd0 δmax
  set β := qsmBeta (C * BP) ρ φ; set sStar := qsmFixedPoint α0 β
  obtain ⟨_, _, hη⟩ := closedLoop_uniform_norm_and_eta_le_repaired htraj hφ hρ0 hρ hx0 hxd hδ hr0
  obtain ⟨hβ0, hβ1, hsφ⟩ :=
    qsmBeta_and_fixedPoint_of_strict ((norm_nonneg _).trans (hη 0)) hρ0 hgain
  by_cases hs0 : ‖slidingSurface C (x 0)‖ ≤ φ
  · exact ⟨0, Nat.zero_le _, hs0⟩
  · push Not at hs0
    rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
    · have hαφ : α0 < φ := by linarith [mul_nonneg hρ0 (norm_nonneg (C * BP))]
      exact ⟨1, le_max_left _ _,
        (slidingSurface_reaching_one_of_beta_eq_zero htraj hφ hρ0 (hη 0) hβ_zero.symm hαφ).2⟩
    · obtain ⟨hT, _⟩ :=
        slidingSurface_reaching_at_reachingTimeBound htraj hφ hρ0 hη hβ_pos hβ1 hsφ hs0
      exact ⟨reachingTimeBound ‖slidingSurface C (x 0)‖ φ sStar β, le_max_right _ _, hT⟩

/-- **Scalar-surface one-step band entry in the boundary case $s^* = \phi$**: when
$\mathrm{card}(m) = 1$, $\phi > 0$, $\rho \ge 0$,
$\rho \|C B_P\|_{\mathrm{op}} \le \phi - \alpha_0$, and $\|\eta_0\|_2 \le \alpha_0$, one always
has $\|s(1)\|_2 \le \phi$ in a single step (including at $s^* = \phi$). -/
theorem slidingSurface_one_step_of_card_eq_one {n m p : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ α0 : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (hm : Fintype.card m = 1) (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ)
    (hφ : 0 < φ) (hρ : 0 ≤ ρ) (hgain : ρ * ‖C * BP‖ ≤ φ - α0)
    (hη0 : ‖slidingPerturbationEta AP AdP BP C K D τ x δ 0‖ ≤ α0) :
    ‖slidingSurface C (x 1)‖ ≤ φ := by
  have hstep := slidingSurface_step_eq_eta_sub htraj 0
  simp only [Nat.cast_zero, zero_add] at hstep; rw [hstep]
  have htri := norm_sub_le (slidingPerturbationEta AP AdP BP C K D τ x δ 0)
    (ρ • eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x 0))))
  have hsat := norm_satEuclidean_le_one_of_card_eq_one hm hφ (slidingSurface C (x 0))
  have hbp : ‖eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x 0)))‖ ≤ ‖C * BP‖ := by
    linarith [(norm_eucMulVec_le (C * BP) (satEuclidean φ (slidingSurface C (x 0)))).trans
      (mul_le_mul_of_nonneg_left hsat (norm_nonneg _))]
  have hsmul : ‖ρ • eucMulVec (C * BP) (satEuclidean φ (slidingSurface C (x 0)))‖ ≤
      ρ * ‖C * BP‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ]; exact mul_le_mul_of_nonneg_left hbp hρ
  linarith

private def boundaryCounterexampleSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.sqrt 2 / 4 + boundaryCounterexampleSeq k / 2

private theorem boundaryCounterexampleSeq_bounds (k : ℕ) :
    Real.sqrt 2 / 2 < boundaryCounterexampleSeq k ∧ boundaryCounterexampleSeq k ≤ 1 := by
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  induction k with
  | zero => simp only [boundaryCounterexampleSeq]; exact ⟨by linarith, le_rfl⟩
  | succ k ih =>
    simp only [boundaryCounterexampleSeq]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- **Counterexample (boundary case $s^* = \phi$ on `Fin 2`)**: on `Fin 2` ($m = n = p = 2$) with
$\alpha_0 = 1/2 < 1 = \phi$ and $\rho \|C B_P\|_{\mathrm{op}} = \phi - \alpha_0 = 1/2$ ($s^* =
\phi = 1$), a genuine closed-loop trajectory satisfies admissibility, $\|\eta_k\|_2 \le \alpha_0$
for all $k$, and $\|s(0)\|_2 > \phi$, yet $\|s(k)\|_2 > \phi$ for **every** $k \in \mathbb{N}$. -/
theorem slidingSurface_boundary_sStar_eq_phi_counterexample_fin_two :
    ∃ (AP AdP BP C K D : Matrix (Fin 2) (Fin 2) ℝ) (ρ φ α0 : ℝ) (τ : ℕ)
      (x : ℤ → EuclideanSpace ℝ (Fin 2)) (δ : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < τ ∧ 0 < α0 ∧ α0 < φ ∧ 0 < ρ ∧
      IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ ∧ IsAdmissibleDeformation BP C ∧
      ρ * ‖C * BP‖ = φ - α0 ∧ qsmFixedPoint α0 (qsmBeta (C * BP) ρ φ) = φ ∧
      (∀ k : ℕ, ‖slidingPerturbationEta AP AdP BP C K D τ x δ k‖ ≤ α0) ∧
      φ < ‖slidingSurface C (x 0)‖ ∧ φ < ‖slidingSurface C (x 1)‖ ∧
      (∀ k : ℕ, φ < ‖slidingSurface C (x k)‖) := by
  let xInit : ℤ → EuclideanSpace ℝ (Fin 2) := fun z ↦
    if z = 0 then WithLp.toLp 2 (fun _ ↦ 1) else 0
  let δ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun _ ↦ (-1 : ℝ) ^ (k + 1) * (Real.sqrt 2 / 4))
  let x := closedLoopTrajectory (n := Fin 2) (m := Fin 2) (p := Fin 2)
    0 0 1 1 0 1 (1 / 2) 1 1 xInit δ
  have htraj : IsClosedLoopTrajectory 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) 1 1 x δ :=
    isClosedLoopTrajectory_closedLoopTrajectory _ _ _ _ _ _ _ _ _ _ _
  have hneg_sq : ∀ n : ℕ, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx_formula : ∀ k : ℕ,
      x k = WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ) ^ k * boundaryCounterexampleSeq k) := fun k ↦ by
    induction k with
    | zero =>
      have hx0 : x 0 = xInit 0 := closedLoopTrajectory_of_nonpos _ _ _ _ _ _ _ _ _ _ _ le_rfl
      rw [Nat.cast_zero, hx0]; simp [xInit, boundaryCounterexampleSeq]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
        isClosedLoopTrajectory_iff.mp htraj k, closedLoopStep_def, ih]
      have hb := boundaryCounterexampleSeq_bounds k
      have habs : |(-1 : ℝ) ^ k * boundaryCounterexampleSeq k| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (lt_trans (by positivity) hb.1)]; exact hb.2
      have hsat : satScalar 1 ((-1 : ℝ) ^ k * boundaryCounterexampleSeq k) =
          (-1 : ℝ) ^ k * boundaryCounterexampleSeq k := by
        simpa using satScalar_of_abs_le one_pos habs
      ext i
      simp only [δ, boundaryCounterexampleSeq, slidingSurface_def, eucMulVec_def,
        satEuclidean_def, sub_self, mul_zero, Matrix.zero_mulVec, Matrix.one_mulVec]
      simp [hsat, pow_succ]; ring
  have hs_gt : ∀ k : ℕ,
      (1 : ℝ) < ‖slidingSurface (1 : Matrix (Fin 2) (Fin 2) ℝ) (x k)‖ := fun k ↦ by
    have hsurf : slidingSurface (1 : Matrix (Fin 2) (Fin 2) ℝ) (x k) = x k := by
      ext i; simp [slidingSurface_def, eucMulVec_def]
    rw [hsurf, hx_formula k]
    refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, hneg_sq, one_mul]
    have hb := (boundaryCounterexampleSeq_bounds k).1
    have hsq : (Real.sqrt 2 / 2) ^ 2 < (boundaryCounterexampleSeq k) ^ 2 :=
      (sq_lt_sq₀ (by positivity) ((by positivity : (0 : ℝ) < Real.sqrt 2 / 2).trans hb).le).mpr hb
    have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  refine ⟨0, 0, 1, 1, 0, 1, 1 / 2, 1, 1 / 2, 1, x, δ,
    by omega, by norm_num, by norm_num, by norm_num, htraj, by simp [isAdmissibleDeformation_iff],
    by simp; norm_num, by simp [qsmFixedPoint_def, qsmBeta_def]; norm_num, ?_,
    hs_gt 0, by simpa using hs_gt 1, hs_gt⟩
  intro k
  have hη : slidingPerturbationEta (n := Fin 2) (m := Fin 2) (p := Fin 2)
      0 0 1 1 0 1 1 x δ k = δ k := by ext i; simp [slidingPerturbationEta_def, eucMulVec_def]
  rw [hη]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [δ, Real.norm_eq_abs, sq_abs, mul_pow, hneg_sq, one_mul, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-! ### 5. Proposition 4.2(b): Phase-2 Band Invariance and Parameter Monotonicity -/

/-- Inside the QSM band ($\|s(k)\|_2 \le \phi$, $\phi > 0$), saturation acts linearly and
$s(k + 1) = \Phi_\rho x(k) + C A_{d,P} x(k - \tau) + C D \delta(k)$. -/
theorem slidingSurface_step_linear_of_norm_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ)
    (hφ : 0 < φ) {k : ℕ} (hs : ‖slidingSurface C (x k)‖ ≤ φ) :
    slidingSurface C (x ((k : ℤ) + 1)) =
      eucMulVec (phiRho AP BP K C ρ φ) (x k) + eucMulVec (C * AdP) (x ((k : ℤ) - τ)) +
        eucMulVec (C * D) (δ k) := by
  rw [slidingSurface_step_eq htraj k, satEuclidean_of_norm_le hφ hs, slidingSurface_def,
    phiRho_def, eucMulVec_sub_matrix, eucMulVec_smul_matrix, map_smul, smul_smul,
    ← div_eq_mul_inv, ← eucMulVec_mul (C * BP) C]; abel

/-- One-step positive band invariance under $\|\Phi_\rho\|_{\mathrm{op}} r +
\|C A_{d,P}\|_{\mathrm{op}} r + \delta_{\max} \|C D\|_{\mathrm{op}} \le \phi$. -/
theorem slidingSurface_band_invariant_step {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [DecidableEq p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ r δmax : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (hφ : 0 < φ)
    (hinv : ‖phiRho AP BP K C ρ φ‖ * r + ‖C * AdP‖ * r + δmax * ‖C * D‖ ≤ φ) {k : ℕ}
    (hxk : ‖x k‖ ≤ r) (hxd : ‖x ((k : ℤ) - τ)‖ ≤ r) (hδk : ‖δ k‖ ≤ δmax)
    (hsk : ‖slidingSurface C (x k)‖ ≤ φ) : ‖slidingSurface C (x ((k : ℤ) + 1))‖ ≤ φ := by
  rw [slidingSurface_step_linear_of_norm_le htraj hφ hsk]
  have h1 := (norm_eucMulVec_le (phiRho AP BP K C ρ φ) (x k)).trans
    (mul_le_mul_of_nonneg_left hxk (norm_nonneg _))
  have h2 := (norm_eucMulVec_le (C * AdP) (x ((k : ℤ) - τ))).trans
    (mul_le_mul_of_nonneg_left hxd (norm_nonneg _))
  have h3 := (norm_eucMulVec_le (C * D) (δ k)).trans
    (mul_le_mul_of_nonneg_left hδk (norm_nonneg _))
  have htri1 := norm_add_le
    (eucMulVec (phiRho AP BP K C ρ φ) (x k) + eucMulVec (C * AdP) (x ((k : ℤ) - τ)))
    (eucMulVec (C * D) (δ k))
  linarith [norm_add_le (eucMulVec (phiRho AP BP K C ρ φ) (x k))
    (eucMulVec (C * AdP) (x ((k : ℤ) - τ)))]

/-- Inductive positive band invariance: once $\|s(k_0)\|_2 \le \phi$, $\|s(k)\|_2 \le \phi$ holds
for all $k \ge k_0$. -/
theorem slidingSurface_band_invariant {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [DecidableEq p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ r δmax : ℝ} {τ k0 : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p}
    (htraj : IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ) (hφ : 0 < φ)
    (hinv : ‖phiRho AP BP K C ρ φ‖ * r + ‖C * AdP‖ * r + δmax * ‖C * D‖ ≤ φ)
    (hx : ∀ k ≥ k0, ‖x k‖ ≤ r) (hxd : ∀ k ≥ k0, ‖x ((k : ℤ) - τ)‖ ≤ r)
    (hδ : ∀ k ≥ k0, ‖δ k‖ ≤ δmax) (hs0 : ‖slidingSurface C (x k0)‖ ≤ φ) :
    ∀ k ≥ k0, ‖slidingSurface C (x k)‖ ≤ φ := by
  refine Nat.le_induction hs0 fun k hk ih ↦ ?_
  rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
  exact slidingSurface_band_invariant_step htraj hφ hinv (hx k hk) (hxd k hk) (hδ k hk) ih

/-- Increasing $\phi_1 \le \phi_2$ relaxes $\rho \|C B_P\|_{\mathrm{op}} \le \phi - \alpha_0$. -/
theorem rho_sufficient_mono_phi {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {C : Matrix m n ℝ} {BP : Matrix n m ℝ} {ρ α0 φ1 φ2 : ℝ}
    (hφ : φ1 ≤ φ2) (h1 : ρ * ‖C * BP‖ ≤ φ1 - α0) : ρ * ‖C * BP‖ ≤ φ2 - α0 := by linarith

/-- Decreasing $\rho_2 \le \rho_1$ relaxes $\rho \|C B_P\|_{\mathrm{op}} \le \phi - \alpha_0$. -/
theorem rho_sufficient_anti_rho {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {C : Matrix m n ℝ} {BP : Matrix n m ℝ} {ρ1 ρ2 φ α0 : ℝ}
    (hρ : ρ2 ≤ ρ1) (h1 : ρ1 * ‖C * BP‖ ≤ φ - α0) : ρ2 * ‖C * BP‖ ≤ φ - α0 :=
  (mul_le_mul_of_nonneg_right hρ (norm_nonneg _)).trans h1

/-- Operator-norm bound $\|\Phi_\rho - C(A_P - B_P K)\|_{\mathrm{op}} \le
(|\rho| / \phi) \|C B_P C\|_{\mathrm{op}}$ for $\phi > 0$. -/
theorem norm_phiRho_sub_nominal_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (AP : Matrix n n ℝ) (BP : Matrix n m ℝ) (K C : Matrix m n ℝ) {ρ φ : ℝ} (hφ : 0 < φ) :
    ‖phiRho AP BP K C ρ φ - C * (AP - BP * K)‖ ≤ (|ρ| / φ) * ‖C * BP * C‖ := by
  rw [show phiRho AP BP K C ρ φ - C * (AP - BP * K) = -((ρ / φ) • (C * BP * C)) by
    rw [phiRho_def]; abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hφ]

end Papers.arxiv_2605_08126
