module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2603_06872.KoopmanSemiflow
public import Papers.arxiv_2603_06872.ReproducingKernel

/-!
# Lions Variational Formulations, Anchored Solvers, and Kernel-Section Linearity

Formalization under standard Lean axioms of Lions's variational framework for Koopman transport
eigenfunction approximation, inhomogeneous and anchored nontriviality formulations, the
unregularized nullspace characterization, and reproducing-derivative PDE linearity of finite kernel
expansions from `arXiv:2603.06872v1` (all declarations in `namespace Papers.arxiv_2603_06872`):

1. **Tikhonov convexity and `WithLp 2` product operator combinators**: strict convexity of
   `ContinuousLinearMap.tikhonovFunctional` for positive regularization weight and `WithLp 2`
   block-operator norms and adjoints (`pairL2CLM`).
2. **Regularized, inhomogeneous, hard-anchored, and soft-anchored Lions problems**: coercivity,
   strict convexity, and unique global minimization of `lionsObjective` via
   `ContinuousLinearMap.tikhonovFunctional`; inhomogeneous homological solver `inhomLionsMinimizer`
   with adjoint normal equation and nontriviality; hard-anchored affine solver
   `hardAnchoredLionsMinimizer` via `ContinuousLinearMap.tikhonovMinimizerOn`; and soft
   gradient-anchored objective `anchoredLionsObjective` via `WithLp 2` product Hilbert spaces with
   Euler–Lagrange operator normal equation and nontriviality.
3. **Unregularized Lions variational problem**: convexity, global minimizer existence (`0`), exact
   kernel characterization `IsMinOn (unregLionsObjective L) Set.univ φ ↔ φ ∈ LinearMap.ker L`, and
   exact non-uniqueness equivalence `LinearMap.ker L ≠ ⊥ ↔ ¬ ∃! φ, IsMinOn …`.
4. **Reproducing-derivative kernel-section linearity**: analytical Fréchet derivative and
   first-order Koopman `transportOp` linearity for finite kernel-section expansions
   `kernelSectionSum` and scalar RKHS section combinations `rkhsSectionSum`.

## Main declarations

* `strictConvexOn_tikhonovFunctional`, `pairL2CLM`, `norm_pairL2CLM_sq`, `norm_pairL2CLM_sub_sq`,
  `adjoint_pairL2CLM_apply`: strict convexity of Tikhonov functionals and `WithLp 2` block
  operators.
* `lionsObjective`, `lionsObjective_eq_tikhonovFunctional`, `lionsObjective_coercive`,
  `strictConvexOn_lionsObjective`, `isMinOn_lionsObjective_iff`,
  `existsUnique_isMinOn_lionsObjective`: regularized homogeneous Lions variational problem.
* `inhomLionsObjective`, `inhomLionsMinimizer`, `existsUnique_isMinOn_inhomLionsObjective`,
  `inhomLionsMinimizer_normal_eq`, `inhomLionsMinimizer_ne_zero`, `hardAnchoredLionsMinimizer`,
  `existsUnique_isMinOn_lionsObjective_affine`, `hardAnchoredLionsMinimizer_ne_zero`,
  `anchoredLionsObjective`, `anchoredLionsMinimizer`, `existsUnique_isMinOn_anchoredLionsObjective`,
  `anchoredLionsMinimizer_normal_eq`, `anchoredLionsMinimizer_ne_zero`: nontrivial inhomogeneous,
  hard-anchored, and soft-anchored Lions solvers.
* `unregLionsObjective`, `convexOn_unregLionsObjective`, `isMinOn_unregLionsObjective_zero`,
  `isMinOn_unregLionsObjective_iff_mem_ker`,
  `ker_ne_bot_iff_not_existsUnique_isMinOn_unregLionsObjective`: unregularized Lions problem.
* `kernelSectionSum`, `fderiv_kernelSectionSum`, `transportOp_kernelSectionSum`, `rkhsSectionSum`,
  `rkhsSectionSum_apply`, `fderiv_rkhsSectionSum`, `transportOp_rkhsSectionSum`: analytical
  gradient and Koopman PDE residual linearity for finite kernel-section expansions.

## Source correspondence

* `main_koopman.tex` (`arXiv:2603.06872v1`):
  - Section 4.1 (Theorem 4.1, lines 846–896; hard and soft anchoring, lines 1001, 1080, 1143,
    1644): `lionsObjective`, `lionsObjective_eq_tikhonovFunctional`, `lionsObjective_coercive`,
    `strictConvexOn_lionsObjective`, `isMinOn_lionsObjective_iff`,
    `existsUnique_isMinOn_lionsObjective`, `inhomLionsObjective`, `inhomLionsMinimizer`,
    `existsUnique_isMinOn_inhomLionsObjective`, `inhomLionsMinimizer_normal_eq`,
    `inhomLionsMinimizer_ne_zero`, `hardAnchoredLionsMinimizer`,
    `existsUnique_isMinOn_lionsObjective_affine`, `hardAnchoredLionsMinimizer_ne_zero`,
    `anchoredLionsObjective`, `anchoredLionsMinimizer`,
    `existsUnique_isMinOn_anchoredLionsObjective`, `anchoredLionsMinimizer_normal_eq`,
    `anchoredLionsMinimizer_ne_zero`.
  - Section 4.1 (Proposition 4.2, lines 899–909): `unregLionsObjective`,
    `convexOn_unregLionsObjective`, `isMinOn_unregLionsObjective_zero`,
    `exists_isMinOn_unregLionsObjective`, `isMinOn_unregLionsObjective_iff_mem_ker`,
    `ker_ne_bot_iff_not_existsUnique_isMinOn_unregLionsObjective`.
  - Sections 4.2 & 4.3 (kernel-section expansion and reproducing-derivative PDE residual, lines
    1064–1077 & 1131–1135, eq. 1070): `kernelSectionSum`, `fderiv_kernelSectionSum`,
    `transportOp_kernelSectionSum`, `rkhsSectionSum`, `rkhsSectionSum_apply`,
    `fderiv_rkhsSectionSum`, `transportOp_rkhsSectionSum`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_06872

open ContinuousLinearMap InnerProductSpace MeasureTheory RKHS Set
open scoped BigOperators InnerProductSpace

/-! ### 1. Tikhonov Convexity and `WithLp 2` Product Operator Combinators -/

section TikhonovToolkit
variable {H K K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℝ K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℝ K₂]

private lemma norm_affine_comb_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    hb]; ring

private lemma tikhonovFunctional_affine_comb (L : H →L[ℝ] K) (y : K) (F : H) (β : ℝ) (u v : H)
    {a b : ℝ} (hab : a + b = 1) :
    L.tikhonovFunctional y F β (a • u + b • v) =
      a * L.tikhonovFunctional y F β u + b * L.tikhonovFunctional y F β v -
        a * b * (‖L (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2) := by
  have hy : y = (a + b) • y := by rw [hab, one_smul]
  have hF0 : F = (a + b) • F := by rw [hab, one_smul]
  have hL : L (a • u + b • v) - y = a • (L u - y) + b • (L v - y) := by
    conv_lhs => rw [map_add, map_smul, map_smul, hy, add_smul]
    rw [smul_sub, smul_sub]; abel
  have hF : a • u + b • v - F = a • (u - F) + b • (v - F) := by
    conv_lhs => rw [hF0, add_smul]
    rw [smul_sub, smul_sub]; abel
  have hdiffL : (L u - y) - (L v - y) = L (u - v) := by rw [map_sub]; abel
  have hdiffF : (u - F) - (v - F) = u - v := by abel
  rw [tikhonovFunctional_def, tikhonovFunctional_def, tikhonovFunctional_def, hL, hF,
    norm_affine_comb_sq _ _ hab, norm_affine_comb_sq _ _ hab, hdiffL, hdiffF]; ring

private lemma convexOn_tikhonovFunctional (L : H →L[ℝ] K) (y : K) (F : H) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (L.tikhonovFunctional y F β) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, tikhonovFunctional_affine_comb L y F β u v hab]
  have hnn : 0 ≤ a * b * (‖L (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2) := by positivity
  linarith

/-- Strict convexity of `L.tikhonovFunctional y F β` on `Set.univ` whenever `0 < β`. -/
theorem strictConvexOn_tikhonovFunctional (L : H →L[ℝ] K) (y : K) (F : H)
    {β : ℝ} (hβ : 0 < β) : StrictConvexOn ℝ Set.univ (L.tikhonovFunctional y F β) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, tikhonovFunctional_affine_comb L y F β u v hab]
  have huv_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  have hpos : 0 < a * b * (‖L (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2) :=
    mul_pos (mul_pos ha hb) (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hβ huv_pos))
  linarith

private lemma tikhonovMinimizer_zero_zero [CompleteSpace H] (L : H →L[ℝ] K) {β : ℝ} (hβ : 0 < β) :
    L.tikhonovMinimizer hβ 0 0 = 0 :=
  (L.eq_tikhonovMinimizer_of_variational hβ fun _ ↦ by simp).symm

/-- Continuous linear block operator `u ↦ WithLp.toLp 2 (A u, C u)` into the Hilbert direct sum
`WithLp 2 (K₁ × K₂)`. -/
def pairL2CLM (A : H →L[ℝ] K₁) (C : H →L[ℝ] K₂) : H →L[ℝ] WithLp 2 (K₁ × K₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ K₁ K₂).symm.toContinuousLinearMap.comp (A.prod C)

/-- Definitional formula for `pairL2CLM`. -/
theorem pairL2CLM_def (A : H →L[ℝ] K₁) (C : H →L[ℝ] K₂) :
    pairL2CLM A C =
      (WithLp.prodContinuousLinearEquiv 2 ℝ K₁ K₂).symm.toContinuousLinearMap.comp (A.prod C) := by
  rfl

@[simp, grind =] theorem pairL2CLM_apply (A : H →L[ℝ] K₁) (C : H →L[ℝ] K₂) (u : H) :
    pairL2CLM A C u = WithLp.toLp 2 (A u, C u) := by rfl

/-- Squared `WithLp 2` norm identity `‖pairL2CLM A (√w • C) u‖ ^ 2 = ‖A u‖ ^ 2 + w * ‖C u‖ ^ 2`
for `0 ≤ w`. -/
theorem norm_pairL2CLM_sq (A : H →L[ℝ] K₁) (C : H →L[ℝ] K₂) {w : ℝ} (hw : 0 ≤ w) (u : H) :
    ‖pairL2CLM A (Real.sqrt w • C) u‖ ^ 2 = ‖A u‖ ^ 2 + w * ‖C u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖A u‖ ^ 2 + ‖Real.sqrt w • C u‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg w), mul_pow, Real.sq_sqrt hw]

/-- Shifted squared `WithLp 2` norm identity for `pairL2CLM A (√w • C)` with `0 ≤ w`. -/
theorem norm_pairL2CLM_sub_sq (A : H →L[ℝ] K₁) (C : H →L[ℝ] K₂) {w : ℝ} (hw : 0 ≤ w)
    (y₁ : K₁) (y₂ : K₂) (u : H) :
    ‖pairL2CLM A (Real.sqrt w • C) u - WithLp.toLp 2 (y₁, Real.sqrt w • y₂)‖ ^ 2 =
      ‖A u - y₁‖ ^ 2 + w * ‖C u - y₂‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖A u - y₁‖ ^ 2 + ‖Real.sqrt w • C u - Real.sqrt w • y₂‖ ^ 2 = _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg w), mul_pow, Real.sq_sqrt hw]

/-- Hilbert-space adjoint formula `(pairL2CLM A C)† (y₁, y₂) = A† y₁ + C† y₂`. -/
theorem adjoint_pairL2CLM_apply [CompleteSpace H] [CompleteSpace K₁] [CompleteSpace K₂]
    (A : H →L[ℝ] K₁) (C : H →L[ℝ] K₂) (y₁ : K₁) (y₂ : K₂) :
    (pairL2CLM A C).adjoint (WithLp.toLp 2 (y₁, y₂)) = A.adjoint y₁ + C.adjoint y₂ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [adjoint_inner_left, WithLp.prod_inner_apply, inner_add_left, A.adjoint_inner_left,
    C.adjoint_inner_left]; rfl

private lemma adjoint_smul_real [CompleteSpace H] [CompleteSpace K] (c : ℝ) (B : H →L[ℝ] K) :
    (c • B).adjoint = c • B.adjoint := by simp
end TikhonovToolkit

/-! ### 2. Regularized, Inhomogeneous, Hard-Anchored, and Soft-Anchored Lions Problems -/

section RegularizedLions
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Regularized homogeneous Lions variational objective `‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2` for a bounded
Koopman-transport residual operator `L : H →L[ℝ] Lp ℝ 2 μ` and regularization weight `η : ℝ`. -/
def lionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) (η : ℝ) (φ : H) : ℝ := ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2

/-- Definitional formula for `lionsObjective`. -/
theorem lionsObjective_def (L : H →L[ℝ] Lp ℝ 2 μ) (η : ℝ) (φ : H) :
    lionsObjective L η φ = ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 := by rfl

@[simp, grind =] theorem lionsObjective_apply (L : H →L[ℝ] Lp ℝ 2 μ) (η : ℝ) (φ : H) :
    lionsObjective L η φ = ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 := by rfl

/-- Identification of `lionsObjective L η` with `L.tikhonovFunctional 0 0 η`. -/
theorem lionsObjective_eq_tikhonovFunctional (L : H →L[ℝ] Lp ℝ 2 μ) (η : ℝ) (φ : H) :
    lionsObjective L η φ = L.tikhonovFunctional 0 0 η φ := by
  rw [lionsObjective_def, tikhonovFunctional_def, sub_zero, sub_zero]

/-- Coercivity lower bound `η * ‖φ‖ ^ 2 ≤ lionsObjective L η φ`. -/
theorem lionsObjective_coercive (L : H →L[ℝ] Lp ℝ 2 μ) (η : ℝ) (φ : H) :
    η * ‖φ‖ ^ 2 ≤ lionsObjective L η φ := by rw [lionsObjective_def]; linarith [sq_nonneg ‖L φ‖]

/-- Strict convexity of `lionsObjective L η` on `Set.univ` for every `0 < η`. -/
theorem strictConvexOn_lionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ Set.univ (lionsObjective L η) :=
  funext (lionsObjective_eq_tikhonovFunctional L η) ▸ strictConvexOn_tikhonovFunctional L 0 0 hη

/-- Exact characterization of global minimizers of `lionsObjective L η` when `0 < η`. -/
theorem isMinOn_lionsObjective_iff (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ} (hη : 0 < η) (φ : H) :
    IsMinOn (lionsObjective L η) Set.univ φ ↔ φ = 0 := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have h0 : lionsObjective L η φ ≤ 0 := by simpa [lionsObjective_def] using hmin 0
    have hsq : ‖φ‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((lionsObjective_coercive L η φ).trans h0)
      hη
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl ψ
    simp only [lionsObjective_def, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    positivity

/-- Existence and uniqueness of the global minimizer of `lionsObjective L η` for `0 < η`,
coinciding with `L.tikhonovMinimizer hη 0 0 = 0`. -/
theorem existsUnique_isMinOn_lionsObjective [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) :
    L.tikhonovMinimizer hη 0 0 = 0 ∧
      IsMinOn (lionsObjective L η) Set.univ (L.tikhonovMinimizer hη 0 0) ∧
      ∃! φStar : H, IsMinOn (lionsObjective L η) Set.univ φStar := by
  have hz : L.tikhonovMinimizer hη 0 0 = 0 := tikhonovMinimizer_zero_zero L hη
  exact ⟨hz, (isMinOn_lionsObjective_iff L hη _).mpr hz, 0,
    (isMinOn_lionsObjective_iff L hη 0).mpr rfl,
    fun y hy ↦ (isMinOn_lionsObjective_iff L hη y).mp hy⟩

/-! #### (a) Homological inhomogeneous Lions variational problem -/

/-- Inhomogeneous Lions variational objective `‖L h - g‖ ^ 2 + η * ‖h‖ ^ 2` for `g : Lp ℝ 2 μ`. -/
def inhomLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) (g : Lp ℝ 2 μ) (η : ℝ) (h : H) : ℝ :=
  ‖L h - g‖ ^ 2 + η * ‖h‖ ^ 2

/-- Definitional formula for `inhomLionsObjective`. -/
theorem inhomLionsObjective_def (L : H →L[ℝ] Lp ℝ 2 μ) (g : Lp ℝ 2 μ) (η : ℝ) (h : H) :
    inhomLionsObjective L g η h = ‖L h - g‖ ^ 2 + η * ‖h‖ ^ 2 := by rfl

@[simp, grind =] theorem inhomLionsObjective_apply (L : H →L[ℝ] Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (η : ℝ) (h : H) : inhomLionsObjective L g η h = ‖L h - g‖ ^ 2 + η * ‖h‖ ^ 2 := by rfl

/-- Identification of `inhomLionsObjective L g η` with `L.tikhonovFunctional g 0 η`. -/
theorem inhomLionsObjective_eq_tikhonovFunctional (L : H →L[ℝ] Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (η : ℝ) (h : H) : inhomLionsObjective L g η h = L.tikhonovFunctional g 0 η h := by
  rw [inhomLionsObjective_def, tikhonovFunctional_def, sub_zero]

/-- Strict convexity of `inhomLionsObjective L g η` on `Set.univ` for `0 < η`. -/
theorem strictConvexOn_inhomLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) : StrictConvexOn ℝ Set.univ (inhomLionsObjective L g η) :=
  funext (inhomLionsObjective_eq_tikhonovFunctional L g η) ▸
    strictConvexOn_tikhonovFunctional L g 0 hη

/-- Unique global minimizer `L.tikhonovMinimizer hη g 0` of `inhomLionsObjective L g η`. -/
def inhomLionsMinimizer [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ} (hη : 0 < η)
    (g : Lp ℝ 2 μ) : H := L.tikhonovMinimizer hη g 0

/-- Definitional formula for `inhomLionsMinimizer`. -/
theorem inhomLionsMinimizer_def [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ} (hη : 0 < η)
    (g : Lp ℝ 2 μ) : inhomLionsMinimizer L hη g = L.tikhonovMinimizer hη g 0 := by rfl

/-- Existence and uniqueness of the global minimizer of `inhomLionsObjective L g η`, attained at
`inhomLionsMinimizer L hη g`. -/
theorem existsUnique_isMinOn_inhomLionsObjective [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) (g : Lp ℝ 2 μ) :
    IsMinOn (inhomLionsObjective L g η) Set.univ (inhomLionsMinimizer L hη g) ∧
      ∃! hStar : H, IsMinOn (inhomLionsObjective L g η) Set.univ hStar := by
  have hfun : inhomLionsObjective L g η = L.tikhonovFunctional g 0 η :=
    funext (inhomLionsObjective_eq_tikhonovFunctional L g η)
  simp only [hfun, isMinOn_univ_iff, inhomLionsMinimizer_def]
  exact ⟨L.tikhonovFunctional_tikhonovMinimizer_le hη g 0,
    L.existsUnique_forall_le_tikhonovFunctional hη g 0⟩

/-- Adjoint normal equation `L† (L hStar) + η • hStar = L† g` for `inhomLionsMinimizer`. -/
theorem inhomLionsMinimizer_normal_eq [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) (g : Lp ℝ 2 μ) :
    L.adjoint (L (inhomLionsMinimizer L hη g)) + η • inhomLionsMinimizer L hη g = L.adjoint g := by
  simpa only [inhomLionsMinimizer_def, smul_zero, add_zero] using
    L.tikhonovMinimizer_normal_eq hη g 0

/-- Whenever `L.adjoint g ≠ 0`, `inhomLionsMinimizer L hη g ≠ 0`. -/
theorem inhomLionsMinimizer_ne_zero [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) {g : Lp ℝ 2 μ} (hg : L.adjoint g ≠ 0) :
    inhomLionsMinimizer L hη g ≠ 0 := fun h0 ↦ hg <| by
  have hnorm := inhomLionsMinimizer_normal_eq L hη g
  rw [h0, map_zero, map_zero, smul_zero, add_zero] at hnorm; exact hnorm.symm

/-! #### (b) Hard-anchored affine subspace Lions problem -/

section HardAnchored
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unique minimizer of `lionsObjective L η` over `{φ : H | B φ = B u₀} = u₀ + LinearMap.ker B`. -/
def hardAnchoredLionsMinimizer [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ} (hη : 0 < η)
    (B : H →L[ℝ] F) (u₀ : H) : H :=
  have : CompleteSpace (LinearMap.ker (B : H →ₗ[ℝ] F)) := B.isClosed_ker.completeSpace_coe
  L.tikhonovMinimizerOn hη (LinearMap.ker (B : H →ₗ[ℝ] F)) u₀ 0 0

/-- Definitional formula for `hardAnchoredLionsMinimizer`. -/
theorem hardAnchoredLionsMinimizer_def [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ}
    (hη : 0 < η) (B : H →L[ℝ] F) (u₀ : H) :
    let _ : CompleteSpace (LinearMap.ker (B : H →ₗ[ℝ] F)) := B.isClosed_ker.completeSpace_coe
    hardAnchoredLionsMinimizer L hη B u₀ =
      L.tikhonovMinimizerOn hη (LinearMap.ker (B : H →ₗ[ℝ] F)) u₀ 0 0 := by rfl

/-- The hard-anchored Lions minimizer satisfies `B φStar = B u₀`. -/
@[simp, grind =] theorem hardAnchoredLionsMinimizer_apply_anchor [CompleteSpace H]
    (L : H →L[ℝ] Lp ℝ 2 μ) {η : ℝ} (hη : 0 < η) (B : H →L[ℝ] F) (u₀ : H) :
    B (hardAnchoredLionsMinimizer L hη B u₀) = B u₀ := by
  let _ : CompleteSpace (LinearMap.ker (B : H →ₗ[ℝ] F)) := B.isClosed_ker.completeSpace_coe
  have hmem := L.tikhonovMinimizerOn_sub_mem hη (LinearMap.ker (B : H →ₗ[ℝ] F)) u₀ 0 0
  rw [LinearMap.mem_ker] at hmem
  change B (hardAnchoredLionsMinimizer L hη B u₀ - u₀) = 0 at hmem
  rwa [map_sub, sub_eq_zero] at hmem

/-- Existence and uniqueness of the minimizer of `lionsObjective L η` on `{φ : H | B φ = B u₀}`,
attained at `hardAnchoredLionsMinimizer L hη B u₀`. -/
theorem existsUnique_isMinOn_lionsObjective_affine [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) (B : H →L[ℝ] F) (u₀ : H) :
    IsMinOn (lionsObjective L η) {φ : H | B φ = B u₀} (hardAnchoredLionsMinimizer L hη B u₀) ∧
      ∃! φStar : H, B φStar = B u₀ ∧ IsMinOn (lionsObjective L η) {φ : H | B φ = B u₀} φStar := by
  let _ : CompleteSpace (LinearMap.ker (B : H →ₗ[ℝ] F)) := B.isClosed_ker.completeSpace_coe
  have hker_iff (v : H) : v - u₀ ∈ LinearMap.ker (B : H →ₗ[ℝ] F) ↔ B v = B u₀ := by
    change B (v - u₀) = 0 ↔ B v = B u₀; rw [map_sub, sub_eq_zero]
  have hfun : lionsObjective L η = L.tikhonovFunctional 0 0 η :=
    funext (lionsObjective_eq_tikhonovFunctional L η)
  have hex := L.existsUnique_forall_le_tikhonovFunctional_affine hη
    (LinearMap.ker (B : H →ₗ[ℝ] F)) u₀ 0 0
  have hmin : IsMinOn (lionsObjective L η) {φ : H | B φ = B u₀}
      (hardAnchoredLionsMinimizer L hη B u₀) := by
    rw [isMinOn_iff, hfun]; exact fun v hv ↦
      L.tikhonovFunctional_tikhonovMinimizerOn_le hη _ u₀ 0 0 ((hker_iff v).mpr hv)
  refine ⟨hmin, hardAnchoredLionsMinimizer L hη B u₀,
    ⟨hardAnchoredLionsMinimizer_apply_anchor L hη B u₀, hmin⟩, fun φ ⟨hBφ, hφmin⟩ ↦ ?_⟩
  refine hex.unique ⟨(hker_iff φ).mpr hBφ, fun v hv ↦ ?_⟩
    ⟨L.tikhonovMinimizerOn_sub_mem hη _ u₀ 0 0,
      fun v hv ↦ L.tikhonovFunctional_tikhonovMinimizerOn_le hη _ u₀ 0 0 hv⟩
  rw [← hfun]; exact isMinOn_iff.mp hφmin v ((hker_iff v).mp hv)

/-- Whenever `B u₀ ≠ 0`, `hardAnchoredLionsMinimizer L hη B u₀ ≠ 0`. -/
theorem hardAnchoredLionsMinimizer_ne_zero [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    {η : ℝ} (hη : 0 < η) (B : H →L[ℝ] F) {u₀ : H} (hu₀ : B u₀ ≠ 0) :
    hardAnchoredLionsMinimizer L hη B u₀ ≠ 0 := fun h0 ↦ hu₀ <| by
  have hB := hardAnchoredLionsMinimizer_apply_anchor L hη B u₀
  rw [h0, map_zero] at hB; exact hB.symm
end HardAnchored

/-! #### (c) Soft gradient-anchored Lions / MKL variational problem -/

section SoftAnchored
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Soft gradient-anchored Lions / MKL objective `‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2`. -/
def anchoredLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (eL : V) (η γc : ℝ) (φ : H) :
    ℝ := ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2

/-- Definitional formula for `anchoredLionsObjective`. -/
theorem anchoredLionsObjective_def (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (eL : V)
    (η γc : ℝ) (φ : H) : anchoredLionsObjective L B eL η γc φ =
      ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2 := by rfl

@[simp, grind =] theorem anchoredLionsObjective_apply (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V)
    (eL : V) (η γc : ℝ) (φ : H) : anchoredLionsObjective L B eL η γc φ =
      ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2 := by rfl

/-- Combined operator `H →L[ℝ] WithLp 2 (Lp ℝ 2 μ × V)` sending `φ` to `(L φ, √γc • B φ)`. -/
def anchoredLionsOp (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (γc : ℝ) :
    H →L[ℝ] WithLp 2 (Lp ℝ 2 μ × V) := pairL2CLM L (Real.sqrt γc • B)

/-- Definitional formula for `anchoredLionsOp`. -/
theorem anchoredLionsOp_def (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (γc : ℝ) :
    anchoredLionsOp L B γc = pairL2CLM L (Real.sqrt γc • B) := by rfl

@[simp, grind =] theorem anchoredLionsOp_apply (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (γc : ℝ)
    (φ : H) : anchoredLionsOp L B γc φ = WithLp.toLp 2 (L φ, Real.sqrt γc • B φ) := by rfl

/-- Representation of `anchoredLionsObjective` as a single Tikhonov functional on
`WithLp 2 (Lp ℝ 2 μ × V)` for `0 ≤ γc`. -/
theorem anchoredLionsObjective_eq_tikhonovFunctional (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V)
    (eL : V) (η : ℝ) {γc : ℝ} (hγc : 0 ≤ γc) (φ : H) :
    anchoredLionsObjective L B eL η γc φ =
      (anchoredLionsOp L B γc).tikhonovFunctional (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0 η φ := by
  rw [anchoredLionsObjective_def, tikhonovFunctional_def, anchoredLionsOp_def,
    norm_pairL2CLM_sub_sq L B hγc 0 eL φ, sub_zero, sub_zero]; ring

/-- Coercivity lower bound `η * ‖φ‖ ^ 2 ≤ anchoredLionsObjective L B eL η γc φ` for `0 ≤ γc`. -/
theorem anchoredLionsObjective_coercive (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (eL : V)
    (η : ℝ) {γc : ℝ} (hγc : 0 ≤ γc) (φ : H) :
    η * ‖φ‖ ^ 2 ≤ anchoredLionsObjective L B eL η γc φ := by
  rw [anchoredLionsObjective_def]
  have hnn : 0 ≤ γc * ‖B φ - eL‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖L φ‖]

/-- Strict convexity of `anchoredLionsObjective L B eL η γc` on `Set.univ` for `0 < η, 0 ≤ γc`. -/
theorem strictConvexOn_anchoredLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (eL : V)
    {η γc : ℝ} (hη : 0 < η) (hγc : 0 ≤ γc) :
    StrictConvexOn ℝ Set.univ (anchoredLionsObjective L B eL η γc) :=
  funext (anchoredLionsObjective_eq_tikhonovFunctional L B eL η hγc) ▸
    strictConvexOn_tikhonovFunctional (anchoredLionsOp L B γc) _ 0 hη

/-- Unique global minimizer of `anchoredLionsObjective L B eL η γc` for `0 < η`. -/
def anchoredLionsMinimizer [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (eL : V)
    {η : ℝ} (hη : 0 < η) (γc : ℝ) : H :=
  (anchoredLionsOp L B γc).tikhonovMinimizer hη (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0

/-- Definitional formula for `anchoredLionsMinimizer`. -/
theorem anchoredLionsMinimizer_def [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V)
    (eL : V) {η : ℝ} (hη : 0 < η) (γc : ℝ) : anchoredLionsMinimizer L B eL hη γc =
      (anchoredLionsOp L B γc).tikhonovMinimizer hη
        (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0 := by rfl

/-- Existence and uniqueness of the global minimizer of `anchoredLionsObjective L B eL η γc` for
`0 < η` and `0 ≤ γc`, attained at `anchoredLionsMinimizer L B eL hη γc`. -/
theorem existsUnique_isMinOn_anchoredLionsObjective [CompleteSpace H] (L : H →L[ℝ] Lp ℝ 2 μ)
    (B : H →L[ℝ] V) (eL : V) {η γc : ℝ} (hη : 0 < η) (hγc : 0 ≤ γc) :
    IsMinOn (anchoredLionsObjective L B eL η γc) Set.univ (anchoredLionsMinimizer L B eL hη γc) ∧
      ∃! φStar : H, IsMinOn (anchoredLionsObjective L B eL η γc) Set.univ φStar := by
  have hfun : anchoredLionsObjective L B eL η γc =
      (anchoredLionsOp L B γc).tikhonovFunctional (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0 η :=
    funext (anchoredLionsObjective_eq_tikhonovFunctional L B eL η hγc)
  simp only [hfun, isMinOn_univ_iff, anchoredLionsMinimizer_def]
  exact ⟨(anchoredLionsOp L B γc).tikhonovFunctional_tikhonovMinimizer_le hη _ 0,
    (anchoredLionsOp L B γc).existsUnique_forall_le_tikhonovFunctional hη _ 0⟩

/-- Euler–Lagrange operator normal equation
`(L† ∘L L + γc • (B† ∘L B) + η • 1) φStar = γc • B† eL` for `anchoredLionsMinimizer`. -/
theorem anchoredLionsMinimizer_normal_eq [CompleteSpace H] [CompleteSpace V]
    (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) (eL : V) {η γc : ℝ} (hη : 0 < η) (hγc : 0 ≤ γc) :
    (L.adjoint ∘L L + γc • (B.adjoint ∘L B) + η • (1 : H →L[ℝ] H))
        (anchoredLionsMinimizer L B eL hη γc) = γc • B.adjoint eL := by
  set φStar := anchoredLionsMinimizer L B eL hη γc
  have hnorm := (anchoredLionsOp L B γc).tikhonovMinimizer_normal_eq hη
    (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0
  change (anchoredLionsOp L B γc).adjoint (anchoredLionsOp L B γc φStar) + η • φStar =
    (anchoredLionsOp L B γc).adjoint (WithLp.toLp 2 (0, Real.sqrt γc • eL)) + η • (0 : H) at hnorm
  rw [anchoredLionsOp_def, pairL2CLM_apply, adjoint_pairL2CLM_apply, adjoint_pairL2CLM_apply,
    adjoint_smul_real, map_zero, zero_add, smul_zero, add_zero] at hnorm
  simp only [smul_apply, map_smul, smul_smul, Real.mul_self_sqrt hγc] at hnorm
  rw [add_apply, add_apply, comp_apply, smul_apply, comp_apply, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  exact hnorm

/-- Whenever `0 < γc` and `B.adjoint eL ≠ 0`, `anchoredLionsMinimizer L B eL hη γc ≠ 0`. -/
theorem anchoredLionsMinimizer_ne_zero [CompleteSpace H] [CompleteSpace V]
    (L : H →L[ℝ] Lp ℝ 2 μ) (B : H →L[ℝ] V) {eL : V} {η γc : ℝ} (hη : 0 < η) (hγc : 0 < γc)
    (heL : B.adjoint eL ≠ 0) : anchoredLionsMinimizer L B eL hη γc ≠ 0 := fun h0 ↦ by
  have hnorm := anchoredLionsMinimizer_normal_eq L B eL hη hγc.le
  rw [h0, map_zero] at hnorm; exact smul_ne_zero hγc.ne' heL hnorm.symm
end SoftAnchored
end RegularizedLions

/-! ### 3. Unregularized Lions Variational Problem (`η = 0`) -/

section UnregularizedLions
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unregularized Lions variational objective `‖L φ‖ ^ 2` (`η = 0`). -/
def unregLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) (φ : H) : ℝ := ‖L φ‖ ^ 2

/-- Definitional formula for `unregLionsObjective`. -/
theorem unregLionsObjective_def (L : H →L[ℝ] Lp ℝ 2 μ) (φ : H) :
    unregLionsObjective L φ = ‖L φ‖ ^ 2 := by rfl

@[simp, grind =] theorem unregLionsObjective_apply (L : H →L[ℝ] Lp ℝ 2 μ) (φ : H) :
    unregLionsObjective L φ = ‖L φ‖ ^ 2 := by rfl

/-- At `η = 0`, `lionsObjective L 0` reduces to `unregLionsObjective L`. -/
theorem lionsObjective_zero_param (L : H →L[ℝ] Lp ℝ 2 μ) (φ : H) :
    lionsObjective L 0 φ = unregLionsObjective L φ := by simp

/-- Convexity of `unregLionsObjective L` on `Set.univ`. -/
theorem convexOn_unregLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) :
    ConvexOn ℝ Set.univ (unregLionsObjective L) := by
  have heq : unregLionsObjective L = L.tikhonovFunctional 0 0 0 := by
    ext φ; simp [tikhonovFunctional_def]
  exact heq ▸ convexOn_tikhonovFunctional L 0 0 le_rfl

/-- The zero vector `0 : H` is always a global minimizer of `unregLionsObjective L`. -/
theorem isMinOn_unregLionsObjective_zero (L : H →L[ℝ] Lp ℝ 2 μ) :
    IsMinOn (unregLionsObjective L) Set.univ 0 := by rw [isMinOn_univ_iff]; intro φ; simp

/-- Global minimizer existence for `unregLionsObjective L`. -/
theorem exists_isMinOn_unregLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) :
    ∃ φStar : H, IsMinOn (unregLionsObjective L) Set.univ φStar :=
  ⟨0, isMinOn_unregLionsObjective_zero L⟩

/-- Exact characterization of global minimizers of `unregLionsObjective L`: `φ` minimizes
`‖L ·‖ ^ 2` on `H` if and only if `φ ∈ LinearMap.ker (L : H →ₗ[ℝ] Lp ℝ 2 μ)`. -/
theorem isMinOn_unregLionsObjective_iff_mem_ker (L : H →L[ℝ] Lp ℝ 2 μ) (φ : H) :
    IsMinOn (unregLionsObjective L) Set.univ φ ↔ φ ∈ LinearMap.ker (L : H →ₗ[ℝ] Lp ℝ 2 μ) := by
  rw [isMinOn_univ_iff]
  change (∀ ψ : H, unregLionsObjective L φ ≤ unregLionsObjective L ψ) ↔ L φ = 0
  refine ⟨fun hmin ↦ ?_, fun hL ψ ↦ ?_⟩
  · have h0 : ‖L φ‖ ^ 2 ≤ 0 := by simpa [unregLionsObjective_def] using hmin 0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  · simp only [unregLionsObjective_def, hL, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg _

/-- Exact non-uniqueness equivalence for the unregularized Lions problem: `ker L ≠ ⊥` if and only
if the global minimizer of `unregLionsObjective L` is not unique. -/
theorem ker_ne_bot_iff_not_existsUnique_isMinOn_unregLionsObjective (L : H →L[ℝ] Lp ℝ 2 μ) :
    LinearMap.ker (L : H →ₗ[ℝ] Lp ℝ 2 μ) ≠ ⊥ ↔
      ¬ ∃! φ : H, IsMinOn (unregLionsObjective L) Set.univ φ := by
  refine ⟨fun hne ⟨φStar, _, huniq⟩ ↦ ?_, fun hnot hbot ↦ ?_⟩
  · obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h0_eq : (0 : H) = φStar := huniq 0 (isMinOn_unregLionsObjective_zero L)
    have hφ_eq : φ = φStar := huniq φ ((isMinOn_unregLionsObjective_iff_mem_ker L φ).mpr hφ_ker)
    exact hφ_ne (hφ_eq.trans h0_eq.symm)
  · refine hnot ⟨0, isMinOn_unregLionsObjective_zero L, fun φ hφ ↦ ?_⟩
    have hmem := (isMinOn_unregLionsObjective_iff_mem_ker L φ).mp hφ
    rwa [hbot, Submodule.mem_bot] at hmem
end UnregularizedLions

/-! ### 4. Reproducing-Derivative Linearity for Finite Kernel-Section Expansions -/

section KernelSectionLinearity

/-- Finite linear combination `∑ j : ι, α j * K x (pts j)` of kernel sections centered at training
points `pts : ι → X` with weights `α : ι → ℝ`. -/
def kernelSectionSum {ι X : Type*} [Fintype ι] (K : X → X → ℝ) (pts : ι → X) (α : ι → ℝ)
    (x : X) : ℝ :=
  ∑ j : ι, α j * K x (pts j)

/-- Definitional formula for `kernelSectionSum`. -/
theorem kernelSectionSum_def {ι X : Type*} [Fintype ι] (K : X → X → ℝ) (pts : ι → X)
    (α : ι → ℝ) (x : X) : kernelSectionSum K pts α x = ∑ j : ι, α j * K x (pts j) := by
  rfl

@[simp, grind =] theorem kernelSectionSum_apply {ι X : Type*} [Fintype ι] (K : X → X → ℝ)
    (pts : ι → X) (α : ι → ℝ) (x : X) :
    kernelSectionSum K pts α x = ∑ j : ι, α j * K x (pts j) := by
  rfl

/-- Analytical Fréchet derivative of a finite kernel-section expansion `kernelSectionSum K pts α`
at `x` when every section `y ↦ K y (pts j)` is differentiable at `x`. -/
theorem fderiv_kernelSectionSum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : E → E → ℝ) (pts : ι → E) (α : ι → ℝ) {x : E}
    (hK : ∀ j : ι, DifferentiableAt ℝ (fun y ↦ K y (pts j)) x) :
    DifferentiableAt ℝ (kernelSectionSum K pts α) x ∧
      fderiv ℝ (kernelSectionSum K pts α) x =
        ∑ j : ι, α j • fderiv ℝ (fun y ↦ K y (pts j)) x := by
  have heq : kernelSectionSum K pts α = ∑ j : ι, fun y : E ↦ α j * K y (pts j) := by
    ext y; simp
  have hfd : HasFDerivAt (kernelSectionSum K pts α)
      (∑ j : ι, α j • fderiv ℝ (fun y ↦ K y (pts j)) x) x := by
    rw [heq]; exact HasFDerivAt.sum fun j _ ↦ (hK j).hasFDerivAt.const_mul (α j)
  exact ⟨hfd.differentiableAt, hfd.fderiv⟩

/-- Analytical Koopman `transportOp` residual linearity for `kernelSectionSum K pts α` at `x`:
`transportOp f lam (kernelSectionSum K pts α) x = ∑ j, α j * transportOp f lam (K · (pts j)) x`. -/
theorem transportOp_kernelSectionSum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (lam : ℝ) (K : E → E → ℝ) (pts : ι → E) (α : ι → ℝ) {x : E}
    (hK : ∀ j : ι, DifferentiableAt ℝ (fun y ↦ K y (pts j)) x) :
    transportOp f lam (kernelSectionSum K pts α) x =
      ∑ j : ι, α j * transportOp f lam (fun y ↦ K y (pts j)) x := by
  rw [transportOp_apply, (fderiv_kernelSectionSum K pts α hK).2, sum_apply,
    kernelSectionSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, transportOp_apply]; ring

/-- Finite linear combination `∑ j : ι, α j • kerFun H (pts j) 1` of reproducing kernel sections
in a real scalar RKHS `H` on `X`. -/
def rkhsSectionSum {ι X H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : ι → X) (α : ι → ℝ) : H :=
  ∑ j : ι, α j • kerFun H (pts j) 1

/-- Definitional formula for `rkhsSectionSum`. -/
theorem rkhsSectionSum_def {ι X H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : ι → X) (α : ι → ℝ) :
    rkhsSectionSum (H := H) pts α = ∑ j : ι, α j • kerFun H (pts j) 1 := by
  rfl

/-- Pointwise evaluation of `rkhsSectionSum` equals `kernelSectionSum` of `kernel H · · 1`. -/
@[simp, grind =] theorem rkhsSectionSum_apply {ι X H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : ι → X) (α : ι → ℝ) (x : X) :
    rkhsSectionSum (H := H) pts α x = kernelSectionSum (fun y z ↦ kernel H y z 1) pts α x := by
  have hcoe : ⇑(rkhsSectionSum (H := H) pts α) =
      ∑ j : ι, α j • ⇑(kerFun H (pts j) 1) := by
    simpa only [rkhsSectionSum_def, RKHS.coeCLM_apply, map_smul] using
      map_sum (RKHS.coeCLM ℝ) (fun j : ι ↦ α j • kerFun H (pts j) 1) Finset.univ
  have hx := congrFun hcoe x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RKHS.kerFun_apply,
    kernelSectionSum_def] using hx

/-- Reproducing-derivative Fréchet gradient formula for `rkhsSectionSum` in a real scalar RKHS `H`
on a normed space `E`. -/
theorem fderiv_rkhsSectionSum {ι E H : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H E ℝ] (pts : ι → E) (α : ι → ℝ) {x : E}
    (hK : ∀ j : ι, DifferentiableAt ℝ (fun y ↦ kernel H y (pts j) 1) x) :
    DifferentiableAt ℝ (⇑(rkhsSectionSum (H := H) pts α)) x ∧
      fderiv ℝ (⇑(rkhsSectionSum (H := H) pts α)) x =
        ∑ j : ι, α j • fderiv ℝ (fun y ↦ kernel H y (pts j) 1) x := by
  have heq : ⇑(rkhsSectionSum (H := H) pts α) =
      kernelSectionSum (fun y z ↦ kernel H y z 1) pts α := funext (rkhsSectionSum_apply pts α)
  rw [heq]
  exact fderiv_kernelSectionSum (fun y z ↦ kernel H y z 1) pts α hK

/-- Reproducing-derivative Koopman `transportOp` linearity for `rkhsSectionSum` in a real scalar
RKHS `H` on a normed space `E`. -/
theorem transportOp_rkhsSectionSum {ι E H : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H E ℝ] (f : E → E) (lam : ℝ) (pts : ι → E) (α : ι → ℝ) {x : E}
    (hK : ∀ j : ι, DifferentiableAt ℝ (fun y ↦ kernel H y (pts j) 1) x) :
    transportOp f lam (⇑(rkhsSectionSum (H := H) pts α)) x =
      ∑ j : ι, α j * transportOp f lam (fun y ↦ kernel H y (pts j) 1) x := by
  have heq : ⇑(rkhsSectionSum (H := H) pts α) =
      kernelSectionSum (fun y z ↦ kernel H y z 1) pts α := funext (rkhsSectionSum_apply pts α)
  rw [heq]
  exact transportOp_kernelSectionSum f lam (fun y z ↦ kernel H y z 1) pts α hK

end KernelSectionLinearity

end Papers.arxiv_2603_06872
