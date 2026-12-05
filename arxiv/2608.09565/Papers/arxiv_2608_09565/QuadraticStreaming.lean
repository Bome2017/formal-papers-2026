module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2608_09565.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Streaming Quadratic Losses and Metropolis–Hastings Mixing Matrices

Analytical streaming quadratic loss model, closed-form temporally weighted global minimizer,
clamped-box minimizer boundedness, root-mean-squared tracking error, Metropolis–Hastings mixing
matrices on connected simple graphs, and a concrete 3-agent path-graph witness for
`arXiv:2608.09565v1` under standard Lean axioms.

## Source correspondence

- `quadraticSampleLoss`, `hasGradientAt_quadraticSampleLoss`, `gradient_quadraticSampleLoss`,
  `strongConvexOn_quadraticSampleLoss`, `norm_gradient_quadraticSampleLoss_sub_le`,
  `isMinOn_quadraticSampleLoss_center`, `isMinOn_quadraticSampleLoss_iff`,
  `posSemidef_diagonal_sub_smul_one`, `posSemidef_smul_one_sub_diagonal`: streaming quadratic
  loss, smoothness, strong convexity, and diagonal case (`\label{sec:numerics}`,
  `\label{eq:num_local_quad}`).
- `clampCoord`, `isSmoothStronglyConvexLoss_quadraticSampleLoss`,
  `isSmoothStronglyConvexLoss_diagonal_quadratic`,
  `hasBoundedSampleMinimizers_quadraticSampleLoss`: clamped box evolution and standing loss
  assumptions (`\label{sec:numerics}`, `\label{ass:smooth_sc}`, `\label{ass:bounded_minimizers}`).
- `weightedPrecisionMatrix`, `weightedInformationVec`, `posDef_weightedPrecisionMatrix`,
  `globalMinimizer_quadratic_eq`, `rmsTrackingError`: closed-form global minimizer and multi-run
  RMS tracking error (`\label{sec:numerics}`, `\label{eq:TE_define}`).
- `metropolisHastingsMatrix`, `isMixingMatrix_metropolisHastingsMatrix`, `pathGraph3`:
  Metropolis–Hastings mixing matrix and 3-agent path-graph witness (`\label{sec:numerics}`,
  `\label{eq:num_metropolis}`, `\label{eq:mixing_matrix_assump}`).
-/

public section

namespace Papers.arxiv_2608_09565

open scoped Matrix InnerProductSpace

variable {N d : ℕ}

/-! ### Streaming quadratic sample loss and smoothness/strong-convexity properties -/

/-- Local quadratic sample loss $\frac{1}{2} \langle \mathbf{w} - \mathbf{c},
\mathbf{A}(\mathbf{w} - \mathbf{c}) \rangle$ on $\mathbb{R}^d$. -/
noncomputable def quadraticSampleLoss (A : Matrix (Fin d) (Fin d) ℝ) (c w : LocalVec d) : ℝ :=
  (1 / 2 : ℝ) * ⟪w - c, A.toEuclideanLin (w - c)⟫_ℝ
theorem quadraticSampleLoss_def (A : Matrix (Fin d) (Fin d) ℝ) (c : LocalVec d) :
    quadraticSampleLoss A c = fun w ↦ (1 / 2 : ℝ) * ⟪w - c, A.toEuclideanLin (w - c)⟫_ℝ := by
  rfl
@[simp] theorem quadraticSampleLoss_apply (A : Matrix (Fin d) (Fin d) ℝ) (c w : LocalVec d) :
    quadraticSampleLoss A c w = (1 / 2 : ℝ) * ⟪w - c, A.toEuclideanLin (w - c)⟫_ℝ := by rfl
theorem quadraticSampleLoss_self (A : Matrix (Fin d) (Fin d) ℝ) (c : LocalVec d) :
    quadraticSampleLoss A c c = 0 := by simp [quadraticSampleLoss_apply]

private theorem dotProduct_ofLp_self {k : ℕ} (z : LocalVec k) : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq z
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
private theorem inner_toEuclideanLin_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : LocalVec d) : ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
private theorem isSymm_of_sub_smul_one_posSemidef {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμA : (A - μ • 1).PosSemidef) : A.IsSymm :=
  sub_add_cancel A (μ • 1) ▸
    (Matrix.isHermitian_iff_isSymm.mp hμA.isHermitian).add (Matrix.isSymm_one.smul μ)
private theorem posSemidef_of_sub_smul_one_posSemidef {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hμA : (A - μ • 1).PosSemidef) : A.PosSemidef := by
  simpa using hμA.add (Matrix.PosSemidef.one.smul hμ)
private theorem mul_norm_sq_le_inner_of_sub_posSemidef {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμA : (A - μ • 1).PosSemidef) (z : LocalVec d) :
    μ * ‖z‖ ^ 2 ≤ ⟪z, A.toEuclideanLin z⟫_ℝ := by
  have h0 := hμA.dotProduct_mulVec_nonneg z.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self, sub_nonneg] at h0
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] using h0
private theorem inner_le_mul_norm_sq_of_sub_posSemidef {A : Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hAL : (L • 1 - A).PosSemidef) (z : LocalVec d) :
    ⟪z, A.toEuclideanLin z⟫_ℝ ≤ L * ‖z‖ ^ 2 := by
  have h0 := hAL.dotProduct_mulVec_nonneg z.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self, sub_nonneg] at h0
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] using h0
private theorem inner_quad_sub_sub {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : LocalVec d) (s : ℝ) :
    ⟪u - s • v, A.toEuclideanLin (u - s • v)⟫_ℝ = ⟪u, A.toEuclideanLin u⟫_ℝ -
      2 * (s * ⟪A.toEuclideanLin u, v⟫_ℝ) + s * (s * ⟪v, A.toEuclideanLin v⟫_ℝ) := by
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  rw [inner_toEuclideanLin_symm hA u v, real_inner_comm v (A.toEuclideanLin u)]; ring

/-- `quadraticSampleLoss A c` is everywhere differentiable on `LocalVec d`. -/
theorem differentiable_quadraticSampleLoss (A : Matrix (Fin d) (Fin d) ℝ) (c : LocalVec d) :
    Differentiable ℝ (quadraticSampleLoss A c) :=
  ((differentiable_id.sub (differentiable_const c)).inner ℝ
    (A.toEuclideanLin.toContinuousLinearMap.differentiable.comp
      (differentiable_id.sub (differentiable_const c)))).const_mul (1 / 2 : ℝ)
/-- For symmetric `A`, the gradient of `quadraticSampleLoss A c` at `w` is `A(w - c)`. -/
theorem hasGradientAt_quadraticSampleLoss {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (c w : LocalVec d) :
    HasGradientAt (quadraticSampleLoss A c) (A.toEuclideanLin (w - c)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Llin := A.toEuclideanLin.toContinuousLinearMap
  have hu : HasFDerivAt (fun x : LocalVec d ↦ x - c) (ContinuousLinearMap.id ℝ (LocalVec d)) w :=
    (hasFDerivAt_id w).sub_const c
  refine ((hu.inner ℝ (show HasFDerivAt (fun x ↦ A.toEuclideanLin (x - c)) Llin w from
    Llin.hasFDerivAt.comp w hu)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [one_div, map_sub, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', fderivInnerCLM_apply, smul_eq_mul, sub_apply,
    InnerProductSpace.toDual_apply_apply, Llin]
  rw [← inner_sub_left, ← map_sub]
  linarith [inner_toEuclideanLin_symm hA (w - c) h, real_inner_comm h (A.toEuclideanLin (w - c))]
/-- Explicit gradient formula for `quadraticSampleLoss` under symmetric `A`. -/
@[simp] theorem gradient_quadraticSampleLoss {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (c w : LocalVec d) : gradient (quadraticSampleLoss A c) w = A.toEuclideanLin (w - c) :=
  (hasGradientAt_quadraticSampleLoss hA c w).gradient

/-- If `A - μ • 1` is positive semidefinite, `quadraticSampleLoss A c` is `μ`-strongly convex. -/
theorem strongConvexOn_quadraticSampleLoss {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμA : (A - μ • 1).PosSemidef) (c : LocalVec d) :
    StrongConvexOn Set.univ μ (quadraticSampleLoss A c) := by
  have hA : A.IsSymm := isSymm_of_sub_smul_one_posSemidef hμA
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadraticSampleLoss_apply]
  have hcomb : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
    _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hquad : ∀ u v : LocalVec d,
      a * ((1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) +
          b * ((1 / 2 : ℝ) * ⟪v, A.toEuclideanLin v⟫_ℝ) -
          (1 / 2 : ℝ) * ⟪a • u + b • v, A.toEuclideanLin (a • u + b • v)⟫_ℝ =
        a * b * ((1 / 2 : ℝ) * ⟪u - v, A.toEuclideanLin (u - v)⟫_ℝ) := fun u v ↦ by
    have hb1 : b = 1 - a := by linarith
    subst hb1
    rw [map_add, map_smul, map_smul, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    simp_rw [real_inner_smul_left, real_inner_smul_right]
    rw [inner_toEuclideanLin_symm hA u v, real_inner_comm v (A.toEuclideanLin u)]; ring
  have hq := hquad (x - c) (y - c)
  rw [← hcomb, show (x - c) - (y - c) = x - y by abel] at hq
  linarith [mul_le_mul_of_nonneg_left
    (by linarith [mul_norm_sq_le_inner_of_sub_posSemidef hμA (x - y)] :
      μ / 2 * ‖x - y‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ)
    (mul_nonneg ha hb)]
/-- $L$-Lipschitz continuity of the gradient of `quadraticSampleLoss A c`. -/
theorem norm_gradient_quadraticSampleLoss_sub_le {A : Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hA0 : A.PosSemidef) (hAL : (L • 1 - A).PosSemidef) (c x y : LocalVec d) :
    ‖gradient (quadraticSampleLoss A c) x - gradient (quadraticSampleLoss A c) y‖ ≤
      L * ‖x - y‖ := by
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA0.isHermitian
  rw [gradient_quadraticSampleLoss hSymm, gradient_quadraticSampleLoss hSymm, ← map_sub,
    show (x - c) - (y - c) = x - y by abel]
  set z := x - y
  by_cases hz : z = 0
  · simp [hz]
  have hA0' : (A - (0 : ℝ) • 1).PosSemidef := by rw [zero_smul, sub_zero]; exact hA0
  have hL : 0 ≤ L := by
    have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    nlinarith [mul_norm_sq_le_inner_of_sub_posSemidef hA0' z,
      inner_le_mul_norm_sq_of_sub_posSemidef hAL z]
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · have hhi := hAL.dotProduct_mulVec_nonneg z.ofLp
    simp only [zero_smul, zero_sub, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] at hhi
    have hzero : A *ᵥ z.ofLp = 0 :=
      hA0.dotProduct_mulVec_zero_iff.mp (le_antisymm hhi (hA0.dotProduct_mulVec_nonneg z.ofLp))
    have haz : A.toEuclideanLin z = 0 := by ext j; simp [Matrix.toLpLin_apply, hzero]
    simp [haz]
  · let g := A.toEuclideanLin z
    have h1 : 0 ≤ ⟪z - L⁻¹ • g, A.toEuclideanLin (z - L⁻¹ • g)⟫_ℝ := by
      linarith [mul_norm_sq_le_inner_of_sub_posSemidef hA0' (z - L⁻¹ • g)]
    rw [inner_quad_sub_sub hSymm z g L⁻¹, real_inner_self_eq_norm_sq g] at h1
    have h3 : L⁻¹ * (L⁻¹ * ⟪g, A.toEuclideanLin g⟫_ℝ) ≤ L⁻¹ * ‖g‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (inner_le_mul_norm_sq_of_sub_posSemidef hAL g)
        (inv_nonneg.mpr hLpos.le)
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hLpos.le)
      rwa [inv_mul_cancel_left₀ hLpos.ne'] at this
    have h4 : L⁻¹ * ‖g‖ ^ 2 ≤ ⟪z, g⟫_ℝ := by change 0 ≤ ⟪z, g⟫_ℝ - _ + _ at h1; linarith
    have h5 : ‖g‖ ^ 2 ≤ L * ⟪z, g⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left h4 hLpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at this
    have hmul : ‖g‖ * ‖g‖ ≤ (L * ‖z‖) * ‖g‖ := by
      linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm z g) hLpos.le, sq ‖g‖]
    rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right hmul hpos

/-- The center `c` minimizes `quadraticSampleLoss A c` over `Set.univ` when `A` is PSD. -/
theorem isMinOn_quadraticSampleLoss_center {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (c : LocalVec d) : IsMinOn (quadraticSampleLoss A c) Set.univ c := by
  intro w _; change quadraticSampleLoss A c c ≤ quadraticSampleLoss A c w
  rw [quadraticSampleLoss_self, quadraticSampleLoss_apply]
  have hA' : (A - (0 : ℝ) • 1).PosSemidef := by rw [zero_smul, sub_zero]; exact hA
  linarith [mul_norm_sq_le_inner_of_sub_posSemidef hA' (w - c)]
/-- Under strong convexity, `c` is the unique global minimizer of `quadraticSampleLoss A c`. -/
theorem isMinOn_quadraticSampleLoss_iff {A : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hμA : (A - μ • 1).PosSemidef) (c w : LocalVec d) :
    IsMinOn (quadraticSampleLoss A c) Set.univ w ↔ w = c := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ isMinOn_quadraticSampleLoss_center
    (posSemidef_of_sub_smul_one_posSemidef hμ.le hμA) c⟩
  have hc : quadraticSampleLoss A c w ≤ quadraticSampleLoss A c c := hw (Set.mem_univ c)
  rw [quadraticSampleLoss_self, quadraticSampleLoss_apply] at hc
  have hsq : ‖w - c‖ ^ 2 ≤ 0 := by nlinarith [mul_norm_sq_le_inner_of_sub_posSemidef hμA (w - c)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
/-- Diagonal specialization: `(Matrix.diagonal lam - μ • 1).PosSemidef` when `μ ≤ lam j`. -/
theorem posSemidef_diagonal_sub_smul_one {lam : Fin d → ℝ} {μ : ℝ}
    (hlam : ∀ j : Fin d, μ ≤ lam j) : (Matrix.diagonal lam - μ • 1).PosSemidef := by
  have heq : Matrix.diagonal lam - μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun j ↦ lam j - μ) := by ext i j; by_cases hij : i = j <;> simp [hij]
  exact heq ▸ Matrix.posSemidef_diagonal_iff.mpr fun j ↦ sub_nonneg.mpr (hlam j)
/-- Diagonal specialization: `(L • 1 - Matrix.diagonal lam).PosSemidef` when `lam j ≤ L`. -/
theorem posSemidef_smul_one_sub_diagonal {lam : Fin d → ℝ} {L : ℝ}
    (hlam : ∀ j : Fin d, lam j ≤ L) : (L • 1 - Matrix.diagonal lam).PosSemidef := by
  have heq : L • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal lam =
      Matrix.diagonal (fun j ↦ L - lam j) := by ext i j; by_cases hij : i = j <;> simp [hij]
  exact heq ▸ Matrix.posSemidef_diagonal_iff.mpr fun j ↦ sub_nonneg.mpr (hlam j)

/-! ### Clamped coordinate evolution and standing loss assumptions -/

/-- Coordinate clamping onto $[-C_{\max}, C_{\max}]$. -/
def clampCoord (Cmax x : ℝ) : ℝ := max (-Cmax) (min x Cmax)
theorem clampCoord_def : clampCoord = fun Cmax x ↦ max (-Cmax) (min x Cmax) := by rfl
@[simp] theorem clampCoord_apply (Cmax x : ℝ) :
    clampCoord Cmax x = max (-Cmax) (min x Cmax) := by rfl
theorem neg_le_clampCoord (Cmax x : ℝ) : -Cmax ≤ clampCoord Cmax x :=
  le_max_left (-Cmax) (min x Cmax)
theorem clampCoord_le {Cmax : ℝ} (hC : 0 ≤ Cmax) (x : ℝ) : clampCoord Cmax x ≤ Cmax :=
  max_le (neg_le_self hC) (min_le_right x Cmax)
theorem abs_clampCoord_le {Cmax : ℝ} (hC : 0 ≤ Cmax) (x : ℝ) : |clampCoord Cmax x| ≤ Cmax :=
  abs_le.mpr ⟨neg_le_clampCoord Cmax x, clampCoord_le hC x⟩
/-- Euclidean norm bound `‖v‖ ≤ √d * Cmax` for any vector in `[-Cmax, Cmax]^d`. -/
theorem norm_le_sqrt_mul_of_abs_ofLp_le {v : LocalVec d} {Cmax : ℝ}
    (hC : 0 ≤ Cmax) (hv : ∀ j : Fin d, |v.ofLp j| ≤ Cmax) : ‖v‖ ≤ Real.sqrt d * Cmax := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * Cmax) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ j : Fin d, ‖v.ofLp j‖ ^ 2
        ≤ ∑ _ : Fin d, Cmax ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hv j)
      _ = (d : ℝ) * Cmax ^ 2 := by simp
  exact le_of_sq_le_sq hsq (by positivity)

/-- Streaming quadratic losses with spectra in `[μ, L]` satisfy `IsSmoothStronglyConvexLoss`. -/
theorem isSmoothStronglyConvexLoss_quadraticSampleLoss
    (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ) (c : Fin N → ℕ → LocalVec d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : ∀ n t, 1 ≤ t → (A n t - μ • 1).PosSemidef)
    (hAL : ∀ n t, 1 ≤ t → (L • 1 - A n t).PosSemidef) :
    IsSmoothStronglyConvexLoss (fun n t ↦ quadraticSampleLoss (A n t) (c n t)) μ L where
  mu_pos := hμ; mu_le_L := hμL
  differentiable n t _ := differentiable_quadraticSampleLoss (A n t) (c n t)
  strongConvexOn n t ht := strongConvexOn_quadraticSampleLoss (hμA n t ht) (c n t)
  lipschitz_grad n t ht x y := norm_gradient_quadraticSampleLoss_sub_le
    (posSemidef_of_sub_smul_one_posSemidef hμ.le (hμA n t ht)) (hAL n t ht) (c n t) x y
/-- Diagonal streaming quadratic losses with eigenvalues in `[μ, L]` satisfy
`IsSmoothStronglyConvexLoss`. -/
theorem isSmoothStronglyConvexLoss_diagonal_quadratic
    (lam : Fin N → ℕ → Fin d → ℝ) (c : Fin N → ℕ → LocalVec d) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlam : ∀ n t, 1 ≤ t → ∀ j : Fin d, μ ≤ lam n t j ∧ lam n t j ≤ L) :
    IsSmoothStronglyConvexLoss
      (fun n t ↦ quadraticSampleLoss (Matrix.diagonal (lam n t)) (c n t)) μ L :=
  isSmoothStronglyConvexLoss_quadraticSampleLoss _ c hμ hμL
    (fun n t ht ↦ posSemidef_diagonal_sub_smul_one fun j ↦ (hlam n t ht j).1)
    (fun n t ht ↦ posSemidef_smul_one_sub_diagonal fun j ↦ (hlam n t ht j).2)
/-- Streaming quadratic losses with centers in `[-Cmax, Cmax]^d` satisfy
`HasBoundedSampleMinimizers` with bound `√d * Cmax`. -/
theorem hasBoundedSampleMinimizers_quadraticSampleLoss [NeZero d]
    (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ) (c : Fin N → ℕ → LocalVec d) {Cmax : ℝ}
    (hC : 0 < Cmax) (hA : ∀ n t, 1 ≤ t → (A n t).PosSemidef)
    (hc : ∀ n t, 1 ≤ t → ∀ j : Fin d, |(c n t).ofLp j| ≤ Cmax) :
    HasBoundedSampleMinimizers
      (fun n t ↦ quadraticSampleLoss (A n t) (c n t)) (Real.sqrt d * Cmax) :=
  hasBoundedSampleMinimizers_iff.mpr
    ⟨mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) hC, fun n t ht ↦
      ⟨c n t, isMinOn_quadraticSampleLoss_center (hA n t ht) (c n t),
        norm_le_sqrt_mul_of_abs_ofLp_le hC.le (hc n t ht)⟩⟩
/-- Coordinate-clamped centers satisfy `HasBoundedSampleMinimizers` with bound `√d * Cmax`. -/
theorem hasBoundedSampleMinimizers_quadraticSampleLoss_of_clampCoord [NeZero d]
    (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ) (c : Fin N → ℕ → LocalVec d)
    (raw : Fin N → ℕ → Fin d → ℝ) {Cmax : ℝ} (hC : 0 < Cmax)
    (hA : ∀ n t, 1 ≤ t → (A n t).PosSemidef)
    (hc : ∀ n t, 1 ≤ t → ∀ j : Fin d, (c n t).ofLp j = clampCoord Cmax (raw n t j)) :
    HasBoundedSampleMinimizers
      (fun n t ↦ quadraticSampleLoss (A n t) (c n t)) (Real.sqrt d * Cmax) :=
  hasBoundedSampleMinimizers_quadraticSampleLoss A c hC hA fun n t ht j ↦ by
    rw [hc n t ht j]; exact abs_clampCoord_le hC.le _

/-! ### Closed-form temporally weighted global minimizer and RMS tracking error -/

/-- Temporally weighted network precision matrix
$\sum_{i=1}^t a_i(t) \sum_{n=1}^N \mathbf{A}_{n,i}$. -/
noncomputable def weightedPrecisionMatrix (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, A n i
theorem weightedPrecisionMatrix_def (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → ℕ → ℝ) :
    weightedPrecisionMatrix A a = fun t ↦ ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, A n i := by
  rfl
@[simp] theorem weightedPrecisionMatrix_apply (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ) :
    weightedPrecisionMatrix A a t = ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, A n i := by rfl
/-- Temporally weighted network information vector
$\sum_{i=1}^t a_i(t) \sum_{n=1}^N \mathbf{A}_{n,i} \mathbf{c}_{n,i}$. -/
noncomputable def weightedInformationVec (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin N → ℕ → LocalVec d) (a : ℕ → ℕ → ℝ) (t : ℕ) : LocalVec d :=
  ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, (A n i).toEuclideanLin (c n i)
theorem weightedInformationVec_def (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin N → ℕ → LocalVec d) (a : ℕ → ℕ → ℝ) : weightedInformationVec A c a =
      fun t ↦ ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, (A n i).toEuclideanLin (c n i) := by rfl
@[simp] theorem weightedInformationVec_apply (A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin N → ℕ → LocalVec d) (a : ℕ → ℕ → ℝ) (t : ℕ) : weightedInformationVec A c a t =
      ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, (A n i).toEuclideanLin (c n i) := by rfl

private theorem posSemidef_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Under simplex weights and `(A n i - μ • 1).PosSemidef` (`0 < μ`), `weightedPrecisionMatrix`
is positive definite for every `t ≥ 1`. -/
theorem posDef_weightedPrecisionMatrix [NeZero N] {A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {a : ℕ → ℕ → ℝ} {t : ℕ} {μ : ℝ} (ha : IsSimplexWeight a) (ht : 1 ≤ t) (hμ : 0 < μ)
    (hμA : ∀ n : Fin N, ∀ i ∈ Finset.Icc 1 t, (A n i - μ • 1).PosSemidef) :
    (weightedPrecisionMatrix A a t).PosDef := by
  have hpsd : (∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, (A n i - μ • 1)).PosSemidef :=
    posSemidef_sum _ fun i hi ↦ (posSemidef_sum _ fun n _ ↦ hμA n i hi).smul (ha.nonneg hi)
  have hpd : (((N : ℝ) * μ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) hμ)
  have hsum1 : ∑ i ∈ Finset.Icc 1 t, a t i • ∑ _ : Fin N, (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      ((N : ℝ) * μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_mul, ha.sum_eq_one ht, one_mul]
  have hdecomp : weightedPrecisionMatrix A a t = ((N : ℝ) * μ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, (A n i - μ • 1) := by
    rw [weightedPrecisionMatrix_apply, ← hsum1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← smul_add, ← Finset.sum_add_distrib]
      exact congrArg (a t i • ·)
        (Finset.sum_congr rfl fun n _ ↦ (add_sub_cancel (μ • 1) (A n i)).symm)
  exact hdecomp ▸ hpd.add_posSemidef hpsd
/-- Invertibility of `weightedPrecisionMatrix` for `t ≥ 1`. -/
theorem isUnit_weightedPrecisionMatrix [NeZero N] {A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {a : ℕ → ℕ → ℝ} {t : ℕ} {μ : ℝ} (ha : IsSimplexWeight a) (ht : 1 ≤ t) (hμ : 0 < μ)
    (hμA : ∀ n : Fin N, ∀ i ∈ Finset.Icc 1 t, (A n i - μ • 1).PosSemidef) :
    IsUnit (weightedPrecisionMatrix A a t) :=
  (posDef_weightedPrecisionMatrix ha ht hμ hμA).isUnit

private theorem weightedGlobalLoss_quadratic_sub [NeZero N]
    {A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ} (c : Fin N → ℕ → LocalVec d)
    {a : ℕ → ℕ → ℝ} {t : ℕ} {μ : ℝ} (ha : IsSimplexWeight a) (ht : 1 ≤ t) (hμ : 0 < μ)
    (hμA : ∀ n : Fin N, ∀ i ∈ Finset.Icc 1 t, (A n i - μ • 1).PosSemidef) (w : LocalVec d) :
    let ℓ := fun n i ↦ quadraticSampleLoss (A n i) (c n i)
    let P := weightedPrecisionMatrix A a t
    let wStar := P⁻¹.toEuclideanLin (weightedInformationVec A c a t)
    weightedGlobalLoss ℓ a t w - weightedGlobalLoss ℓ a t wStar =
      ((N : ℝ)⁻¹ / 2) * ⟪w - wStar, P.toEuclideanLin (w - wStar)⟫_ℝ := by
  set ℓ := fun n i ↦ quadraticSampleLoss (A n i) (c n i)
  set P := weightedPrecisionMatrix A a t
  set wStar := P⁻¹.toEuclideanLin (weightedInformationVec A c a t)
  have hPwStar : P.toEuclideanLin wStar = weightedInformationVec A c a t := by
    have hmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P
      ((Matrix.isUnit_iff_isUnit_det P).mp (isUnit_weightedPrecisionMatrix ha ht hμ hμA))
    change P.toEuclideanLin (P⁻¹.toEuclideanLin _) = _
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hmul, Matrix.toLpLin_one]; rfl
  have hPapp : ∀ u : LocalVec d, P.toEuclideanLin u =
      ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N, (A n i).toEuclideanLin u := fun u ↦ by
    ext j; simp [P, weightedPrecisionMatrix_apply, Matrix.toLpLin_apply]
  have hlin_sum : ∑ i ∈ Finset.Icc 1 t, a t i • ∑ n : Fin N,
      (A n i).toEuclideanLin (wStar - c n i) = 0 := by
    rw [← sub_eq_zero.mpr hPwStar, hPapp wStar, weightedInformationVec_apply]
    simp_rw [map_sub, Finset.sum_sub_distrib, smul_sub, Finset.sum_sub_distrib]
  have hquad_sum : ∑ i ∈ Finset.Icc 1 t, a t i * ∑ n : Fin N,
      ⟪w - wStar, (A n i).toEuclideanLin (w - wStar)⟫_ℝ =
      ⟪w - wStar, P.toEuclideanLin (w - wStar)⟫_ℝ := by
    rw [hPapp (w - wStar), inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, inner_sum]
  change weightedGlobalLoss ℓ a t w - weightedGlobalLoss ℓ a t wStar =
    ((N : ℝ)⁻¹ / 2) * ⟪w - wStar, P.toEuclideanLin (w - wStar)⟫_ℝ
  rw [weightedGlobalLoss_apply, weightedGlobalLoss_apply, ← Finset.sum_sub_distrib]
  have hstep : ∀ i ∈ Finset.Icc 1 t,
      a t i * centralizedLoss ℓ i w - a t i * centralizedLoss ℓ i wStar =
      (N : ℝ)⁻¹ * ⟪a t i • ∑ n : Fin N, (A n i).toEuclideanLin (wStar - c n i), w - wStar⟫_ℝ +
        ((N : ℝ)⁻¹ / 2) * (a t i * ∑ n : Fin N,
          ⟪w - wStar, (A n i).toEuclideanLin (w - wStar)⟫_ℝ) := fun i hi ↦ by
    rw [centralizedLoss_apply, centralizedLoss_apply, real_inner_smul_left, sum_inner]
    have hsum_n : (∑ n : Fin N, ℓ n i w) - ∑ n : Fin N, ℓ n i wStar =
        (∑ n : Fin N, ⟪(A n i).toEuclideanLin (wStar - c n i), w - wStar⟫_ℝ) +
          (1 / 2 : ℝ) * ∑ n : Fin N, ⟪w - wStar, (A n i).toEuclideanLin (w - wStar)⟫_ℝ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hSym := isSymm_of_sub_smul_one_posSemidef (hμA n i hi)
      dsimp only [ℓ]
      rw [quadraticSampleLoss_apply, quadraticSampleLoss_apply,
        show w - c n i = (wStar - c n i) + (w - wStar) by abel, map_add, inner_add_left,
        inner_add_right, inner_add_right,
        inner_toEuclideanLin_symm hSym (wStar - c n i) (w - wStar),
        real_inner_comm ((A n i).toEuclideanLin (wStar - c n i)) (w - wStar)]
      ring
    linear_combination a t i * (N : ℝ)⁻¹ * hsum_n
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    hlin_sum, inner_zero_left, mul_zero, zero_add, ← Finset.mul_sum, hquad_sum]

/-- Closed-form vector `(weightedPrecisionMatrix A a t)⁻¹ (weightedInformationVec A c a t)`
minimizes `weightedGlobalLoss` over `Set.univ`. -/
theorem isMinOn_weightedGlobalLoss_quadratic [NeZero N]
    {A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ} (c : Fin N → ℕ → LocalVec d)
    {a : ℕ → ℕ → ℝ} {t : ℕ} {μ : ℝ} (ha : IsSimplexWeight a) (ht : 1 ≤ t) (hμ : 0 < μ)
    (hμA : ∀ n : Fin N, ∀ i ∈ Finset.Icc 1 t, (A n i - μ • 1).PosSemidef) :
    IsMinOn (weightedGlobalLoss (fun n i ↦ quadraticSampleLoss (A n i) (c n i)) a t) Set.univ
      ((weightedPrecisionMatrix A a t)⁻¹.toEuclideanLin (weightedInformationVec A c a t)) := by
  set P := weightedPrecisionMatrix A a t
  set wStar := P⁻¹.toEuclideanLin (weightedInformationVec A c a t)
  intro w _; change weightedGlobalLoss _ a t wStar ≤ weightedGlobalLoss _ a t w
  have hsub := weightedGlobalLoss_quadratic_sub c ha ht hμ hμA w
  have hPpsd : (P - (0 : ℝ) • 1).PosSemidef := by
    rw [zero_smul, sub_zero]; exact (posDef_weightedPrecisionMatrix ha ht hμ hμA).posSemidef
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹ / 2)
    (by linarith [mul_norm_sq_le_inner_of_sub_posSemidef hPpsd (w - wStar)] :
      0 ≤ ⟪w - wStar, P.toEuclideanLin (w - wStar)⟫_ℝ)]
/-- Exact closed-form formula for the temporally weighted global minimizer
$\overline{\mathbf{w}}_t^*$ of streaming quadratic losses. -/
theorem globalMinimizer_quadratic_eq [NeZero N]
    {A : Fin N → ℕ → Matrix (Fin d) (Fin d) ℝ} (c : Fin N → ℕ → LocalVec d)
    {a : ℕ → ℕ → ℝ} {t : ℕ} {μ : ℝ} (ha : IsSimplexWeight a) (ht : 1 ≤ t) (hμ : 0 < μ)
    (hμA : ∀ n : Fin N, ∀ i ∈ Finset.Icc 1 t, (A n i - μ • 1).PosSemidef) :
    globalMinimizer (fun n i ↦ quadraticSampleLoss (A n i) (c n i)) a t =
      (weightedPrecisionMatrix A a t)⁻¹.toEuclideanLin (weightedInformationVec A c a t) := by
  set ℓ := fun n i ↦ quadraticSampleLoss (A n i) (c n i)
  set P := weightedPrecisionMatrix A a t
  set wStar := P⁻¹.toEuclideanLin (weightedInformationVec A c a t)
  set gMin := globalMinimizer ℓ a t
  have hle : weightedGlobalLoss ℓ a t gMin ≤ weightedGlobalLoss ℓ a t wStar :=
    (globalMinimizer_spec ⟨wStar, isMinOn_weightedGlobalLoss_quadratic c ha ht hμ hμA⟩)
      (Set.mem_univ wStar)
  have hsub := weightedGlobalLoss_quadratic_sub c ha ht hμ hμA gMin
  have hNpos : 0 < (N : ℝ)⁻¹ / 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); positivity
  have hquad_le : ⟪gMin - wStar, P.toEuclideanLin (gMin - wStar)⟫_ℝ ≤ 0 := by
    by_contra! hgt; linarith [mul_pos hNpos hgt]
  by_contra hne
  have hpos := (posDef_weightedPrecisionMatrix ha ht hμ hμA).dotProduct_mulVec_pos
    (show (gMin - wStar).ofLp ≠ 0 from fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)))
  have heq : star (gMin - wStar).ofLp ⬝ᵥ (P *ᵥ (gMin - wStar).ofLp) =
      ⟪gMin - wStar, P.toEuclideanLin (gMin - wStar)⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  linarith

/-- Root-mean-squared (RMS) tracking error $\sqrt{\frac{1}{R} \sum_{r=1}^R \mathrm{TE}_r(t)^2}$
across `R` realizations. -/
noncomputable def rmsTrackingError {R : ℕ} (te : Fin R → ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.sqrt ((R : ℝ)⁻¹ * ∑ r : Fin R, (te r t) ^ 2)
theorem rmsTrackingError_def {R : ℕ} (te : Fin R → ℕ → ℝ) :
    rmsTrackingError te = fun t ↦ Real.sqrt ((R : ℝ)⁻¹ * ∑ r : Fin R, (te r t) ^ 2) := by rfl
@[simp] theorem rmsTrackingError_apply {R : ℕ} (te : Fin R → ℕ → ℝ) (t : ℕ) :
    rmsTrackingError te t = Real.sqrt ((R : ℝ)⁻¹ * ∑ r : Fin R, (te r t) ^ 2) := by rfl
theorem rmsTrackingError_nonneg {R : ℕ} (te : Fin R → ℕ → ℝ) (t : ℕ) :
    0 ≤ rmsTrackingError te t := Real.sqrt_nonneg _
theorem rmsTrackingError_const {R : ℕ} [NeZero R] (v : ℕ → ℝ) (t : ℕ) :
    rmsTrackingError (fun _ : Fin R ↦ v) t = |v t| := by
  rw [rmsTrackingError_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne R)), one_mul,
    Real.sqrt_sq_eq_abs]
theorem rmsTrackingError_const_of_nonneg {R : ℕ} [NeZero R] {v : ℕ → ℝ} {t : ℕ}
    (hv : 0 ≤ v t) : rmsTrackingError (fun _ : Fin R ↦ v) t = v t := by
  rw [rmsTrackingError_const, abs_of_nonneg hv]

/-! ### Metropolis–Hastings mixing matrix on connected simple graphs -/

/-- Metropolis–Hastings mixing matrix associated with a simple graph `G` on `Fin N`. -/
noncomputable def metropolisHastingsMatrix (G : SimpleGraph (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ Finset.univ.erase i,
      if G.Adj i k then 1 / (1 + (max (G.degree i) (G.degree k) : ℝ)) else 0
    else if G.Adj i j then 1 / (1 + (max (G.degree i) (G.degree j) : ℝ)) else 0
private theorem metropolisHastingsMatrix_of_adj_ncard (G : SimpleGraph (Fin N)) {i j : Fin N}
    (hadj : G.Adj i j) : metropolisHastingsMatrix G i j =
      1 / (1 + (max (G.neighborSet i).ncard (G.neighborSet j).ncard : ℝ)) := by
  classical simp [metropolisHastingsMatrix, G.ne_of_adj hadj, hadj, SimpleGraph.ncard_neighborSet]
theorem metropolisHastingsMatrix_of_adj (G : SimpleGraph (Fin N)) {i j : Fin N}
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] (hadj : G.Adj i j) :
    metropolisHastingsMatrix G i j = 1 / (1 + (max (G.degree i) (G.degree j) : ℝ)) := by
  rw [metropolisHastingsMatrix_of_adj_ncard G hadj, SimpleGraph.ncard_neighborSet,
    SimpleGraph.ncard_neighborSet]
theorem metropolisHastingsMatrix_of_not_adj (G : SimpleGraph (Fin N)) {i j : Fin N}
    (hne : i ≠ j) (hnadj : ¬ G.Adj i j) : metropolisHastingsMatrix G i j = 0 := by
  classical simp [metropolisHastingsMatrix, hne, hnadj]
theorem metropolisHastingsMatrix_diag (G : SimpleGraph (Fin N)) (i : Fin N) :
    metropolisHastingsMatrix G i i =
      1 - ∑ j ∈ Finset.univ.erase i, metropolisHastingsMatrix G i j := by
  classical
  simp only [metropolisHastingsMatrix, Matrix.of_apply, ↓reduceIte]
  exact congrArg (1 - ·) (Finset.sum_congr rfl fun j hj ↦ by
    simp [(Finset.ne_of_mem_erase hj).symm])

/-- Symmetry of the Metropolis–Hastings matrix. -/
theorem isSymm_metropolisHastingsMatrix (G : SimpleGraph (Fin N)) :
    (metropolisHastingsMatrix G).IsSymm := by
  classical
  ext i j; simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [metropolisHastingsMatrix_of_adj G hadj, metropolisHastingsMatrix_of_adj G hadj.symm,
        max_comm]
    · rw [metropolisHastingsMatrix_of_not_adj G hij hadj,
        metropolisHastingsMatrix_of_not_adj G (Ne.symm hij) (fun h ↦ hadj h.symm)]
/-- Positive off-diagonal weight on every edge of `G`. -/
theorem metropolisHastingsMatrix_pos_of_adj (G : SimpleGraph (Fin N)) {i j : Fin N}
    (hadj : G.Adj i j) : 0 < metropolisHastingsMatrix G i j := by
  rw [metropolisHastingsMatrix_of_adj_ncard G hadj]; positivity
/-- Strict positivity of every diagonal entry of `metropolisHastingsMatrix G`. -/
theorem metropolisHastingsMatrix_diag_pos (G : SimpleGraph (Fin N)) (i : Fin N) :
    0 < metropolisHastingsMatrix G i i := by
  classical
  rw [metropolisHastingsMatrix_diag]
  have hfilt : G.neighborFinset i = (Finset.univ.erase i).filter (G.Adj i) := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩, fun h ↦ h.2⟩
  have hsub : ∑ j ∈ Finset.univ.erase i, metropolisHastingsMatrix G i j =
      ∑ j ∈ G.neighborFinset i, 1 / (1 + (max (G.degree i) (G.degree j) : ℝ)) := by
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hadj : G.Adj i j
    · simp [hadj, metropolisHastingsMatrix_of_adj G hadj]
    · simp [hadj, metropolisHastingsMatrix_of_not_adj G (Finset.ne_of_mem_erase hj).symm hadj]
  have hle : ∑ j ∈ G.neighborFinset i, 1 / (1 + (max (G.degree i) (G.degree j) : ℝ)) ≤
      (G.degree i : ℝ) / (1 + (G.degree i : ℝ)) := by
    calc ∑ j ∈ G.neighborFinset i, 1 / (1 + (max (G.degree i) (G.degree j) : ℝ))
        ≤ ∑ _ ∈ G.neighborFinset i, 1 / (1 + (G.degree i : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le (by positivity) (by
            have : (G.degree i : ℝ) ≤ (max (G.degree i) (G.degree j) : ℝ) := by
              exact_mod_cast le_max_left (G.degree i) (G.degree j)
            linarith)
      _ = (G.degree i : ℝ) / (1 + (G.degree i : ℝ)) := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
            mul_one_div]
  have hlt : (G.degree i : ℝ) / (1 + (G.degree i : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  linarith
/-- Entrywise nonnegativity of `metropolisHastingsMatrix G`. -/
theorem metropolisHastingsMatrix_nonneg (G : SimpleGraph (Fin N)) (i j : Fin N) :
    0 ≤ metropolisHastingsMatrix G i j := by
  by_cases hij : i = j
  · subst hij; exact (metropolisHastingsMatrix_diag_pos G i).le
  · by_cases hadj : G.Adj i j
    · exact (metropolisHastingsMatrix_pos_of_adj G hadj).le
    · rw [metropolisHastingsMatrix_of_not_adj G hij hadj]
/-- Row-stochasticity `metropolisHastingsMatrix G *ᵥ 1 = 1`. -/
@[simp] theorem metropolisHastingsMatrix_mulVec_one (G : SimpleGraph (Fin N)) :
    metropolisHastingsMatrix G *ᵥ 1 = 1 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisHastingsMatrix_diag]; ring

private theorem dotProduct_one_add_smul_mulVec_eq {M : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : M.IsSymm) (hOne : M *ᵥ 1 = 1) {s : ℝ} (hs : s ^ 2 = 1) (x : Fin N → ℝ) :
    x ⬝ᵥ ((1 + s • M) *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, M i j * (x i + s * x j) ^ 2 := by
  have hrow : ∀ i : Fin N, ∑ j : Fin N, M i j = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hOne i
  have h1 : ∑ i : Fin N, ∑ j : Fin N, M i j * x i ^ 2 = ∑ i : Fin N, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hrow i, one_mul]
  have h2 : ∑ i : Fin N, ∑ j : Fin N, M i j * x j ^ 2 = ∑ j : Fin N, x j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hcol : ∑ i : Fin N, M i j = 1 := by simpa [hSymm.apply] using hrow j
      rw [← Finset.sum_mul, hcol, one_mul]
  have h3 : ∑ i : Fin N, ∑ j : Fin N, M i j * (x i * x j) = x ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpt : ∀ i j : Fin N, M i j * (x i + s * x j) ^ 2 =
      M i j * x i ^ 2 + (2 * s) * (M i j * (x i * x j)) + M i j * x j ^ 2 := fun i j ↦ by
    linear_combination M i j * x j ^ 2 * hs
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, show x ⬝ᵥ x = ∑ i : Fin N, x i ^ 2 by simp [dotProduct, sq]]
  ring
/-- Positive semidefiniteness of `1 - metropolisHastingsMatrix G`. -/
theorem posSemidef_one_sub_metropolisHastingsMatrix (G : SimpleGraph (Fin N)) :
    (1 - metropolisHastingsMatrix G).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_one.sub (isSymm_metropolisHastingsMatrix G)), fun x ↦ ?_⟩
  have hsub : x ⬝ᵥ ((1 - metropolisHastingsMatrix G) *ᵥ x) = (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N, metropolisHastingsMatrix G i j * (x i - x j) ^ 2 := by
    simpa [sub_eq_add_neg] using dotProduct_one_add_smul_mulVec_eq
      (isSymm_metropolisHastingsMatrix G) (metropolisHastingsMatrix_mulVec_one G)
      (s := -1) (by norm_num) x
  rw [star_trivial, hsub]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (metropolisHastingsMatrix_nonneg G i j) (sq_nonneg _))
/-- Positive definiteness of `1 + metropolisHastingsMatrix G`. -/
theorem posDef_one_add_metropolisHastingsMatrix (G : SimpleGraph (Fin N)) :
    (1 + metropolisHastingsMatrix G).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_one.add (isSymm_metropolisHastingsMatrix G)), fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin N, x k ≠ 0 := Function.ne_iff.mp hx
  have hadd : x ⬝ᵥ ((1 + metropolisHastingsMatrix G) *ᵥ x) = (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N, metropolisHastingsMatrix G i j * (x i + x j) ^ 2 := by
    simpa using dotProduct_one_add_smul_mulVec_eq (isSymm_metropolisHastingsMatrix G)
      (metropolisHastingsMatrix_mulVec_one G) (s := 1) (by norm_num) x
  rw [star_trivial, hadd]
  refine mul_pos (by positivity) (lt_of_lt_of_le (lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun j ↦ metropolisHastingsMatrix G k j * (x k + x j) ^ 2)
      (fun j _ ↦ mul_nonneg (metropolisHastingsMatrix_nonneg G k j) (sq_nonneg _))
      (Finset.mem_univ k)))
    (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin N, metropolisHastingsMatrix G i j * (x i + x j) ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (metropolisHastingsMatrix_nonneg G i j) (sq_nonneg _))
      (Finset.mem_univ k)))
  rw [show (x k + x k) ^ 2 = 4 * x k ^ 2 by ring]
  exact mul_pos (metropolisHastingsMatrix_diag_pos G k)
    (mul_pos (by positivity) (sq_pos_of_ne_zero hk))

/-- On a connected graph, fixed points of `metropolisHastingsMatrix G` are constant vectors. -/
theorem eq_const_of_metropolisHastingsMatrix_mulVec_eq [NeZero N] {G : SimpleGraph (Fin N)}
    (hG : G.Connected) {v : Fin N → ℝ} (hv : metropolisHastingsMatrix G *ᵥ v = v) :
    ∃ c : ℝ, v = fun _ ↦ c := by
  have hsub : v ⬝ᵥ ((1 - metropolisHastingsMatrix G) *ᵥ v) = (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N, metropolisHastingsMatrix G i j * (v i - v j) ^ 2 := by
    simpa [sub_eq_add_neg] using dotProduct_one_add_smul_mulVec_eq
      (isSymm_metropolisHastingsMatrix G) (metropolisHastingsMatrix_mulVec_one G)
      (s := -1) (by norm_num) v
  have hzero : (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N, metropolisHastingsMatrix G i j * (v i - v j) ^ 2 = 0 := by
    rw [← hsub, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self, dotProduct_zero]
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (metropolisHastingsMatrix_nonneg G i j) (sq_nonneg _)).mp (by linarith)
  have hadj_eq : ∀ {i j : Fin N}, G.Adj i j → v i = v j := fun {i j} hadj ↦ by
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (metropolisHastingsMatrix_nonneg G i k) (sq_nonneg _)).mp
      (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hinner with hm0 | hsq0
    · exact absurd hm0 (metropolisHastingsMatrix_pos_of_adj G hadj).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hwalk_eq : ∀ {i j : Fin N}, G.Walk i j → v i = v j := by
    intro i j p; induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  exact ⟨v i₀, funext fun j ↦ let ⟨p⟩ := hG j i₀; hwalk_eq p⟩
/-- For every connected graph `G` on `Fin N` (`N ≥ 1`), `metropolisHastingsMatrix G` is a valid
symmetric doubly-stochastic mixing matrix satisfying `IsMixingMatrix`. -/
theorem isMixingMatrix_metropolisHastingsMatrix [NeZero N] {G : SimpleGraph (Fin N)}
    (hG : G.Connected) : IsMixingMatrix (metropolisHastingsMatrix G) := by
  let hH : (metropolisHastingsMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_metropolisHastingsMatrix G)
  refine IsMixingMatrix.of_eigenvalues (isSymm_metropolisHastingsMatrix G)
    (metropolisHastingsMatrix_mulVec_one G)
    (fun v hv ↦ eq_const_of_metropolisHastingsMatrix_mulVec_eq hG hv) (fun i ↦ ?_) (fun i ↦ ?_)
  · let u := hH.eigenvectorBasis i
    have hnorm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hnorm
    have hdot1 : u.ofLp ⬝ᵥ u.ofLp = 1 := by rw [dotProduct_ofLp_self, hnorm, one_pow]
    have hpos := (posDef_one_add_metropolisHastingsMatrix G).dotProduct_mulVec_pos hu_ne
    rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, hH.mulVec_eigenvectorBasis,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hdot1, mul_one] at hpos
    linarith
  · let u := hH.eigenvectorBasis i
    have hdot1 : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      rw [dotProduct_ofLp_self, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hnonneg := (posSemidef_one_sub_metropolisHastingsMatrix G).dotProduct_mulVec_nonneg u.ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hH.mulVec_eigenvectorBasis,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot1, mul_one] at hnonneg
    linarith

/-! ### Concrete 3-agent path-graph witness -/

/-- Undirected 3-agent path graph `0 — 1 — 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩
@[simp] theorem pathGraph3_adj_iff (i j : Fin 3) :
    pathGraph3.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl
/-- The 3-agent path graph `pathGraph3` is connected. -/
theorem connected_pathGraph3 : pathGraph3.Connected := by
  have h1 : ∀ i : Fin 3, pathGraph3.Reachable 1 i := fun i ↦ by
    fin_cases i
    · exact SimpleGraph.Adj.reachable (by simp : pathGraph3.Adj 1 0)
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by simp : pathGraph3.Adj 1 2)
  exact ⟨fun i j ↦ (h1 i).symm.trans (h1 j)⟩
/-- `metropolisHastingsMatrix pathGraph3` is a valid mixing matrix. -/
theorem isMixingMatrix_metropolisHastingsMatrix_pathGraph3 :
    IsMixingMatrix (metropolisHastingsMatrix pathGraph3) :=
  isMixingMatrix_metropolisHastingsMatrix connected_pathGraph3

private theorem metropolisHastingsMatrix_pathGraph3_entries :
    let M := metropolisHastingsMatrix pathGraph3
    M 0 0 = 2 / 3 ∧ M 0 1 = 1 / 3 ∧ M 0 2 = 0 ∧
    M 1 0 = 1 / 3 ∧ M 1 1 = 1 / 3 ∧ M 1 2 = 1 / 3 ∧
    M 2 0 = 0 ∧ M 2 1 = 1 / 3 ∧ M 2 2 = 2 / 3 := by
  have hdeg : ∀ (i : Fin 3) (s : Finset (Fin 3)), (∀ j, pathGraph3.Adj i j ↔ j ∈ s) →
      (pathGraph3.neighborSet i).ncard = s.card := fun i s hs ↦ by
    rw [show pathGraph3.neighborSet i = (s : Set (Fin 3)) by
      ext j; simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, hs j], Set.ncard_coe_finset]
  have hdeg0 := hdeg 0 {1} fun j ↦ by fin_cases j <;> simp
  have hdeg1 := hdeg 1 {0, 2} fun j ↦ by fin_cases j <;> simp
  have hdeg2 := hdeg 2 {1} fun j ↦ by fin_cases j <;> simp
  have hsym := isSymm_metropolisHastingsMatrix pathGraph3
  have h01 : metropolisHastingsMatrix pathGraph3 0 1 = 1 / 3 := by
    rw [metropolisHastingsMatrix_of_adj_ncard pathGraph3 (by simp : pathGraph3.Adj 0 1),
      hdeg0, hdeg1]; norm_num
  have h10 : metropolisHastingsMatrix pathGraph3 1 0 = 1 / 3 := by
    simpa [Matrix.transpose_apply, h01] using hsym.apply 0 1
  have h12 : metropolisHastingsMatrix pathGraph3 1 2 = 1 / 3 := by
    rw [metropolisHastingsMatrix_of_adj_ncard pathGraph3 (by simp : pathGraph3.Adj 1 2),
      hdeg1, hdeg2]; norm_num
  have h21 : metropolisHastingsMatrix pathGraph3 2 1 = 1 / 3 := by
    simpa [Matrix.transpose_apply, h12] using hsym.apply 1 2
  have h02 : metropolisHastingsMatrix pathGraph3 0 2 = 0 :=
    metropolisHastingsMatrix_of_not_adj pathGraph3 (by decide) (by simp)
  have h20 : metropolisHastingsMatrix pathGraph3 2 0 = 0 :=
    metropolisHastingsMatrix_of_not_adj pathGraph3 (by decide) (by simp)
  have hd0 := metropolisHastingsMatrix_diag pathGraph3 0
  have hd1 := metropolisHastingsMatrix_diag pathGraph3 1
  have hd2 := metropolisHastingsMatrix_diag pathGraph3 2
  rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    Finset.sum_pair (by decide)] at hd0
  rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    Finset.sum_pair (by decide)] at hd1
  rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    Finset.sum_pair (by decide)] at hd2
  exact ⟨by linarith, h01, h02, h10, by linarith, h12, h20, h21, by linarith⟩
/-- `metropolisHastingsMatrix pathGraph3` is positive semidefinite (spectrum `{1, 2/3, 0}`). -/
theorem posSemidef_metropolisHastingsMatrix_pathGraph3 :
    (metropolisHastingsMatrix pathGraph3).PosSemidef := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    metropolisHastingsMatrix_pathGraph3_entries
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_metropolisHastingsMatrix pathGraph3),
    fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (metropolisHastingsMatrix pathGraph3 *ᵥ x) =
      (1 / 3 : ℝ) * (x 0 + x 1 + x 2) ^ 2 + (1 / 3 : ℝ) * (x 0 - x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring
  rw [hquad]; positivity
/-- Non-triviality witness: `(1 - M) * M ≠ 0` on `pathGraph3` (not a complete consensus graph). -/
theorem one_sub_mul_metropolisHastingsMatrix_pathGraph3_ne_zero :
    (1 - metropolisHastingsMatrix pathGraph3) * metropolisHastingsMatrix pathGraph3 ≠ 0 := by
  obtain ⟨h00, h01, h02, h10, _, _, h20, _, _⟩ := metropolisHastingsMatrix_pathGraph3_entries
  intro hzero
  have hentry : ((1 - metropolisHastingsMatrix pathGraph3) *
      metropolisHastingsMatrix pathGraph3) 0 0 = 0 := by rw [hzero]; rfl
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three,
    ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    h00, h01, h02, h10, h20] at hentry
  norm_num at hentry
/-- Commuting non-triviality witness: `M * (1 - M) ≠ 0` on `pathGraph3`. -/
theorem metropolisHastingsMatrix_pathGraph3_mul_one_sub_ne_zero :
    metropolisHastingsMatrix pathGraph3 * (1 - metropolisHastingsMatrix pathGraph3) ≠ 0 := by
  rw [show metropolisHastingsMatrix pathGraph3 * (1 - metropolisHastingsMatrix pathGraph3) =
    (1 - metropolisHastingsMatrix pathGraph3) * metropolisHastingsMatrix pathGraph3 by
    simp [mul_sub, sub_mul]]
  exact one_sub_mul_metropolisHastingsMatrix_pathGraph3_ne_zero

end Papers.arxiv_2608_09565

end
