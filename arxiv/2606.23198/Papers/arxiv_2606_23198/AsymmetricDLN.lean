module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.LimitingMirrorFlow
public import Papers.arxiv_2606_23198.MirrorFlow
public import Papers.arxiv_2606_23198.OrthantEntropy

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymmetric Diagonal Linear Networks and Lifted Orthant Mirror Flows

This module formalizes under standard Lean axioms asymmetric two-layer diagonal linear network
(DLN) gradient flows `u' = -v ∘ ∇ℓ(v ∘ u)`, `v' = -u ∘ ∇ℓ(v ∘ u)`: the lifted orthant mirror-flow
reduction `x⁺ = ((u + v) / 2)²`, `x⁻ = ((u - v) / 2)²`, global existence and uniqueness on `[0, ∞)`,
singular-initialization convergence to weighted `ℓ₁` mirror flows, and the inverse scale space
specialization.

## Main declarations

* `dlnPair`, `dlnLeft`, `dlnRight`, `liftedDLNMatrix`, `dlnAsymLiftedPotential`: `2d` block
  packing, lifted PSD matrix `[[M, -M], [-M, M]]`, and lifted entropic mirror potential.
* `IsAsymmetricDLNFlow`, `dlnAsymPos`, `dlnAsymNeg`, `dlnAsymDualPos`, `dlnAsymDualNeg`,
  `hadamardProd_dlnAsymPos_dlnAsymNeg_eq_init`, `lifted_mirrorFlow_of_isAsymmetricDLNFlow`:
  asymmetric DLN ODE, conservation law, strict positivity, and lifted mirror-flow reduction.
* `asymmetricDLN_unique`, `asymmetricDLN_existsUnique`, `asymmetricDLN_limiting_mirrorFlow`,
  `asymmetricDLN_inverseScaleSpace_example`: global well-posedness, limiting weighted `ℓ₁` mirror
  flow, and inverse scale space specialization.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):
`\label{subsec:diagonal_nn}`, `\label{eq:iss}`
(Section 4.1.2, lines 366–479), and `\label{sec:proof-dln-asym}` (Appendix B, lines 1045–1226).

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise
namespace Papers.arxiv_2606_23198

section HelpersAndPairs

private lemma euclidean_inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
private lemma norm_coord_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt
    (show (x i) ^ 2 ≤ ‖x‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
private lemma hasDerivWithinAt_euclidean_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔
      ∀ i : Fin d, HasDerivWithinAt (fun r ↦ (f r i : ℝ)) (f' i : ℝ) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_piLp]
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt]; exact forall_congr' fun i ↦ by
    rw [show (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
      (ContinuousLinearMap.toSpanSingleton ℝ f') =
      ContinuousLinearMap.toSpanSingleton ℝ (f' i) by ext; simp]
private lemma hasDerivWithinAt_hadamardProd {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' g' : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r ↦ hadamardProd (f r) (g r))
      (hadamardProd f' (g t) + hadamardProd (f t) g') s t := by
  rw [hasDerivWithinAt_euclidean_iff] at hf hg ⊢; intro i
  exact (((hf i).mul (hg i)).congr (fun r _ ↦ hadamardProd_apply (f r) (g r) i)
    (hadamardProd_apply (f t) (g t) i)).congr_deriv (by simp [hadamardProd_apply])
private lemma norm_hadamardProd_sub_le {d : ℕ} (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardProd a₁ b₁ - hadamardProd a₂ b₂‖ ≤ ‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ := by
  rw [show hadamardProd a₁ b₁ - hadamardProd a₂ b₂ =
    hadamardProd (a₁ - a₂) b₁ + hadamardProd a₂ (b₁ - b₂) by
    rw [hadamardProd_sub_left, hadamardProd_sub_right]; abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_hadamardProd_le _ _) (norm_hadamardProd_le _ _))

/-- Pack two `d`-dimensional vectors into `EuclideanSpace ℝ (Fin (d + d))` via `Fin.addCases`. -/
def dlnPair {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + d)) :=
  WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp)
/-- First `d` coordinates of a packed `2d`-dimensional vector. -/
def dlnLeft {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ z (Fin.castAdd d i))
/-- Last `d` coordinates of a packed `2d`-dimensional vector. -/
def dlnRight {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ z (i.addNat d))

@[simp] theorem dlnPair_castAdd {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dlnPair x y (Fin.castAdd d i) = x i := by dsimp [dlnPair]; exact Fin.addCases_left i
@[simp] theorem dlnPair_addNat {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dlnPair x y (i.addNat d) = y i := by
  dsimp [dlnPair]; rw [← Fin.natAdd_eq_addNat]; exact Fin.addCases_right i
private lemma dlnPair_natAdd {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dlnPair x y (Fin.natAdd d i) = y i := by dsimp [dlnPair]; exact Fin.addCases_right i
@[simp] theorem dlnLeft_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    dlnLeft z i = z (Fin.castAdd d i) := (rfl)
@[simp] theorem dlnRight_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    dlnRight z i = z (i.addNat d) := (rfl)
@[simp] theorem dlnLeft_dlnPair {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dlnLeft (dlnPair x y) = x := by ext i; simp
@[simp] theorem dlnRight_dlnPair {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dlnRight (dlnPair x y) = y := by ext i; simp
@[simp] theorem dlnPair_dlnLeft_dlnRight {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    dlnPair (dlnLeft z) (dlnRight z) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp
private lemma dlnPair_sub {d : ℕ} (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    dlnPair (x₁ - x₂) (y₁ - y₂) = dlnPair x₁ y₁ - dlnPair x₂ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp
private lemma dlnPair_smul {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    dlnPair (c • x) (c • y) = c • dlnPair x y := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp
private lemma inner_dlnPair {d : ℕ} (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪dlnPair x₁ y₁, dlnPair x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [euclidean_inner_eq_sum, Fin.sum_univ_add, dlnPair_castAdd, dlnPair_natAdd]
private lemma norm_sq_dlnPair {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖dlnPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_dlnPair]
private lemma norm_dlnLeft_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) : ‖dlnLeft z‖ ≤ ‖z‖ := by
  have hz := norm_sq_dlnPair (dlnLeft z) (dlnRight z); rw [dlnPair_dlnLeft_dlnRight] at hz
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖dlnRight z‖]
    : ‖dlnLeft z‖ ^ 2 ≤ ‖z‖ ^ 2)
private lemma norm_dlnRight_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖dlnRight z‖ ≤ ‖z‖ := by
  have hz := norm_sq_dlnPair (dlnLeft z) (dlnRight z); rw [dlnPair_dlnLeft_dlnRight] at hz
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖dlnLeft z‖]
    : ‖dlnRight z‖ ^ 2 ≤ ‖z‖ ^ 2)
private lemma norm_dlnPair_le_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖dlnPair x y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    using Real.sqrt_le_sqrt (by rw [norm_sq_dlnPair]; nlinarith [norm_nonneg x, norm_nonneg y]
      : ‖dlnPair x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2)
private lemma hasDerivWithinAt_dlnPair_iff {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' g' : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ dlnPair (f r) (g r)) (dlnPair f' g') s t ↔
      HasDerivWithinAt f f' s t ∧ HasDerivWithinAt g g' s t := by
  simp only [hasDerivWithinAt_euclidean_iff, Fin.forall_fin_add, dlnPair_castAdd, dlnPair_natAdd]

end HelpersAndPairs

section LiftedObjects

/-- Lifted `2d × 2d` block matrix `[[M, -M], [-M, M]]` associated with `M`. -/
def liftedDLNMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.of fun i j ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ M i₁ j₁) (fun j₂ ↦ -M i₁ j₂) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ -M i₂ j₁) (fun j₂ ↦ M i₂ j₂) j) i

/-- Action of `(liftedDLNMatrix M).toEuclideanLin` on `dlnPair x y`. -/
@[simp] theorem liftedDLNMatrix_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (liftedDLNMatrix M).toEuclideanLin (dlnPair x y) =
      dlnPair (M.toEuclideanLin (x - y)) (-M.toEuclideanLin (x - y)) := by
  ext k
  have hmul : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
      (i : Fin n), A.toEuclideanLin v i = ∑ j : Fin n, A i j * v j := fun _ _ _ ↦ by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;>
    simp only [dlnPair_castAdd, dlnPair_natAdd, PiLp.neg_apply, hmul, Fin.sum_univ_add,
      liftedDLNMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, PiLp.sub_apply,
      mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib] <;> ring

/-- If `M` is positive semidefinite, then `liftedDLNMatrix M` is positive semidefinite. -/
theorem liftedDLNMatrix_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (liftedDLNMatrix M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun z ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp only [liftedDLNMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    exacts [hM.isHermitian.apply i₁ j₁, congrArg Neg.neg (hM.isHermitian.apply i₁ j₂),
      congrArg Neg.neg (hM.isHermitian.apply i₂ j₁), hM.isHermitian.apply i₂ j₂]
  · let z' : EuclideanSpace ℝ (Fin (d + d)) := WithLp.toLp 2 z
    have hdot : z ⬝ᵥ (liftedDLNMatrix M).mulVec z =
        ⟪z', (liftedDLNMatrix M).toEuclideanLin z'⟫_ℝ := by
      simp [euclidean_inner_eq_sum, dotProduct, Matrix.mulVec, Matrix.toEuclideanLin, z']
    simp only [star_trivial]; rw [hdot, ← dlnPair_dlnLeft_dlnRight z',
      liftedDLNMatrix_toEuclideanLin, inner_dlnPair, inner_neg_right, ← sub_eq_add_neg,
      ← inner_sub_left]; exact (isSymmPSD_toEuclideanLin hM).inner_nonneg _

/-- Lifted quadratic loss `quadLoss` reduces to `quadLoss M.toEuclideanLin q c (x - y)`. -/
theorem quadLoss_liftedDLNMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q x y : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    quadLoss (liftedDLNMatrix M).toEuclideanLin (dlnPair q (-q)) c (dlnPair x y) =
      quadLoss M.toEuclideanLin q c (x - y) := by
  simp only [quadLoss_apply, liftedDLNMatrix_toEuclideanLin, inner_dlnPair, inner_neg_right,
    inner_neg_left, ← sub_eq_add_neg, ← inner_sub_left, ← inner_sub_right]

/-- Gradient of lifted quadratic loss reduces to
`dlnPair (gradQuadLoss ...) (-gradQuadLoss ...)`. -/
theorem gradQuadLoss_liftedDLNMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q x y : EuclideanSpace ℝ (Fin d)) :
    gradQuadLoss (liftedDLNMatrix M).toEuclideanLin (dlnPair q (-q)) (dlnPair x y) =
      dlnPair (gradQuadLoss M.toEuclideanLin q (x - y))
        (-gradQuadLoss M.toEuclideanLin q (x - y)) := by
  simp only [gradQuadLoss_apply, liftedDLNMatrix_toEuclideanLin, ← dlnPair_sub, sub_neg_eq_add]
  congr 1; abel

/-- Lifted entropic mirror potential `h̃(x⁺, x⁻) = (1 / 2) * orthantEntropicPotential (d + d)`. -/
noncomputable def dlnAsymLiftedPotential (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + d))) : EReal :=
  ((1 / 2 : ℝ) : EReal) * orthantEntropicPotential (d + d) z
/-- Effective domain of `dlnAsymLiftedPotential d` is `nonnegOrthant (d + d)`. -/
@[simp] theorem effDom_dlnAsymLiftedPotential (d : ℕ) :
    effDom (dlnAsymLiftedPotential d) = nonnegOrthant (d + d) := by
  change effDom (fun z ↦ ((1 / 2 : ℝ) : EReal) * orthantEntropicPotential (d + d) z) = _
  rw [effDom_coe_mul (by norm_num), effDom_orthantEntropicPotential]
private lemma isGammaZero_dlnAsymLiftedPotential (d : ℕ) : IsGammaZero (dlnAsymLiftedPotential d) :=
  isGammaZero_coe_mul (by norm_num) (isGammaZero_orthantEntropicPotential (d + d))
/-- Fenchel conjugate of `dlnAsymLiftedPotential d`. -/
@[simp] theorem fenchelConj_dlnAsymLiftedPotential (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + d))) :
    fenchelConj (dlnAsymLiftedPotential d) w =
      (((1 / 2 : ℝ) * ∑ k : Fin (d + d), Real.exp (2 * w k) : ℝ) : EReal) := by
  change fenchelConj (fun z ↦ ((1 / 2 : ℝ) : EReal) * orthantEntropicPotential (d + d) z) w = _
  rw [fenchelConj_coe_mul (by norm_num), fenchelConj_orthantEntropicPotential, ← EReal.coe_mul]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by norm_num [PiLp.smul_apply, smul_eq_mul]
/-- Effective domain of `fenchelConj (dlnAsymLiftedPotential d)` is `Set.univ`. -/
@[simp] theorem effDom_fenchelConj_dlnAsymLiftedPotential (d : ℕ) :
    effDom (fenchelConj (dlnAsymLiftedPotential d)) = Set.univ := by
  ext w; rw [mem_effDom_iff, fenchelConj_dlnAsymLiftedPotential]
  exact ⟨fun _ ↦ trivial, fun _ ↦ EReal.coe_ne_top _⟩
end LiftedObjects

section AsymmetricDLNFlow

/-- Asymmetric two-layer diagonal linear network gradient flow on `[0, ∞)`:
`u'(t) = -v(t) ∘ ∇ℓ(v(t) ∘ u(t))`, `v'(t) = -u(t) ∘ ∇ℓ(v(t) ∘ u(t))`. -/
def IsAsymmetricDLNFlow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (u v : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ≥ (0 : ℝ),
    HasDerivWithinAt u
      (-hadamardProd (v t) (gradQuadLoss M.toEuclideanLin q (hadamardProd (v t) (u t))))
      (Ici 0) t ∧
    HasDerivWithinAt v
      (-hadamardProd (u t) (gradQuadLoss M.toEuclideanLin q (hadamardProd (v t) (u t))))
      (Ici 0) t

/-- Positive lifted primal variable `x⁺ = ((u + v) / 2)²`. -/
def dlnAsymPos {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ((u i + v i) / 2) ^ 2)
/-- Negative lifted primal variable `x⁻ = ((u - v) / 2)²`. -/
def dlnAsymNeg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ((u i - v i) / 2) ^ 2)
@[simp, grind =] theorem dlnAsymPos_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dlnAsymPos u v i = ((u i + v i) / 2) ^ 2 := (rfl)
@[simp, grind =] theorem dlnAsymNeg_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dlnAsymNeg u v i = ((u i - v i) / 2) ^ 2 := (rfl)
/-- Positive lifted dual variable `w⁺ = log |((u + v) / 2)|`. -/
noncomputable def dlnAsymDualPos {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ Real.log |(u i + v i) / 2|)
/-- Negative lifted dual variable `w⁻ = log |((u - v) / 2)|`. -/
noncomputable def dlnAsymDualNeg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ Real.log |(u i - v i) / 2|)
@[simp, grind =] theorem dlnAsymDualPos_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : dlnAsymDualPos u v i = Real.log |(u i + v i) / 2| := (rfl)
@[simp, grind =] theorem dlnAsymDualNeg_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : dlnAsymDualNeg u v i = Real.log |(u i - v i) / 2| := (rfl)

/-- Exact identity `x⁺ - x⁻ = v ∘ u`. -/
@[simp] theorem dlnAsymPos_sub_dlnAsymNeg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dlnAsymPos u v - dlnAsymNeg u v = hadamardProd v u := by
  ext i; simp only [PiLp.sub_apply, dlnAsymPos_apply, dlnAsymNeg_apply, hadamardProd_apply]; ring

private lemma exp_two_mul_log_abs {x : ℝ} (hx : x ≠ 0) : Real.exp (2 * Real.log |x|) = x ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log (abs_pos.2 hx), ← sq, sq_abs]

private lemma hasDerivWithinAt_halfLinSq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) (s_sign : ℝ) (hsign : s_sign = 1 ∨ s_sign = -1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ WithLp.toLp 2 (fun i ↦ ((u r i + s_sign * v r i) / 2) ^ 2))
      ((-2 * s_sign) • hadamardProd
        (WithLp.toLp 2 (fun i ↦ ((u t i + s_sign * v t i) / 2) ^ 2))
        (gradQuadLoss M.toEuclideanLin q (dlnAsymPos (u t) (v t) - dlnAsymNeg (u t) (v t))))
      (Ici 0) t := by
  rw [hasDerivWithinAt_euclidean_iff]; intro i
  obtain ⟨hu, hv⟩ := hflow t ht; rw [hasDerivWithinAt_euclidean_iff] at hu hv
  refine ((((hu i).add ((hv i).const_mul s_sign)).div_const 2).pow 2).congr_deriv ?_
  rcases hsign with rfl | rfl <;>
    simp only [Pi.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hadamardProd_apply,
      dlnAsymPos_sub_dlnAsymNeg] <;> ring

/-- Lifted positive primal dynamics: `(x⁺)' = -2 • (x⁺ ∘ ∇ℓ(x⁺ - x⁻))`. -/
theorem hasDerivWithinAt_dlnAsymPos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ dlnAsymPos (u r) (v r))
      ((-2 : ℝ) • hadamardProd (dlnAsymPos (u t) (v t))
        (gradQuadLoss M.toEuclideanLin q (dlnAsymPos (u t) (v t) - dlnAsymNeg (u t) (v t))))
      (Ici 0) t := by
  simpa [dlnAsymPos] using hasDerivWithinAt_halfLinSq hflow 1 (Or.inl rfl) ht

/-- Lifted negative primal dynamics: `(x⁻)' = 2 • (x⁻ ∘ ∇ℓ(x⁺ - x⁻))`. -/
theorem hasDerivWithinAt_dlnAsymNeg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ dlnAsymNeg (u r) (v r))
      ((2 : ℝ) • hadamardProd (dlnAsymNeg (u t) (v t))
        (gradQuadLoss M.toEuclideanLin q (dlnAsymPos (u t) (v t) - dlnAsymNeg (u t) (v t))))
      (Ici 0) t := by
  simpa [dlnAsymNeg, sub_eq_add_neg] using hasDerivWithinAt_halfLinSq hflow (-1) (Or.inr rfl) ht

/-- Conservation of the Hadamard product `x⁺(t) ∘ x⁻(t) = x⁺(0) ∘ x⁻(0)` for all `t ≥ 0`. -/
theorem hadamardProd_dlnAsymPos_dlnAsymNeg_eq_init {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) {t : ℝ} (ht : 0 ≤ t) :
    hadamardProd (dlnAsymPos (u t) (v t)) (dlnAsymNeg (u t) (v t)) =
      hadamardProd (dlnAsymPos (u 0) (v 0)) (dlnAsymNeg (u 0) (v 0)) := by
  have hd : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ hadamardProd (dlnAsymPos (u s) (v s)) (dlnAsymNeg (u s) (v s)))
        0 (Ici 0) r := fun r hr ↦
    (hasDerivWithinAt_hadamardProd (hasDerivWithinAt_dlnAsymPos hflow hr)
      (hasDerivWithinAt_dlnAsymNeg hflow hr)).congr_deriv (by
      ext i; simp only [PiLp.zero_apply, PiLp.add_apply, hadamardProd_apply, PiLp.smul_apply,
        smul_eq_mul]; ring)
  have h0 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    hd (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0

private lemma asym_halfSum_ne_zero_of_flow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) (i : Fin d) (s_sign : ℝ)
    (hsign : s_sign = 1 ∨ s_sign = -1) (h0 : u 0 i + s_sign * v 0 i ≠ 0) :
    ∀ t ≥ (0 : ℝ), u t i + s_sign * v t i ≠ 0 := by
  have hc : ∀ f : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn f (Ici 0) →
      Continuous fun r ↦ f (max r 0) := fun f hf ↦
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hcu := hc u fun r hr ↦ (hflow r hr).1.continuousWithinAt
  have hcv := hc v fun r hr ↦ (hflow r hr).2.continuousWithinAt
  let g_ext := fun r ↦
    s_sign * gradQuadLoss M.toEuclideanLin q (hadamardProd (v (max r 0)) (u (max r 0))) i
  have hg_cont : Continuous g_ext := by
    have hhad : Continuous fun r ↦ hadamardProd (v (max r 0)) (u (max r 0)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        simpa only [hadamardProd_apply, Pi.mul_def, Function.comp_def] using
          ((PiLp.continuous_apply 2 _ j).comp hcv).mul ((PiLp.continuous_apply 2 _ j).comp hcu))
    simpa only [g_ext, gradQuadLoss_apply, Pi.mul_def, Pi.sub_def, Function.comp_def,
      LinearMap.coe_toContinuousLinearMap'] using continuous_const.mul
        ((PiLp.continuous_apply 2 _ i).comp
          ((M.toEuclideanLin.toContinuousLinearMap.continuous.comp hhad).sub continuous_const))
  let φ := fun r ↦ (u r i + s_sign * v r i) * Real.exp (∫ τ in (0 : ℝ)..r, g_ext τ)
  have hφ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt φ 0 (Ici 0) r := fun r hr ↦ by
    obtain ⟨hu, hv⟩ := hflow r hr; rw [hasDerivWithinAt_euclidean_iff] at hu hv
    have hd_uv : HasDerivWithinAt (fun τ ↦ u τ i + s_sign * v τ i)
        (-(u r i + s_sign * v r i) * g_ext r) (Ici 0) r := by
      refine ((hu i).add ((hv i).const_mul s_sign)).congr_deriv ?_
      dsimp only [g_ext]; rw [max_eq_left (mem_Ici.1 hr)]
      rcases hsign with rfl | rfl <;> simp [hadamardProd_apply] <;> ring
    exact (hd_uv.mul (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r))
      hg_cont.continuousAt).exp.hasDerivWithinAt).congr_deriv (by ring)
  intro t ht hzero
  have hconst := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    hφ (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  exact h0 (by simpa [φ, hzero] using hconst.symm)

/-- Strict positivity of `x⁺` along `IsAsymmetricDLNFlow` when `u₀ i ≠ -v₀ i`. -/
theorem dlnAsymPos_pos_of_flow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) {i : Fin d} (h0 : u 0 i ≠ -v 0 i) {t : ℝ}
    (ht : 0 ≤ t) : 0 < dlnAsymPos (u t) (v t) i :=
  sq_pos_of_ne_zero (div_ne_zero (by
    simpa using asym_halfSum_ne_zero_of_flow hflow i 1 (Or.inl rfl)
      (by simpa [one_mul, add_eq_zero_iff_eq_neg] using h0) t ht) two_ne_zero)

/-- Strict positivity of `x⁻` along `IsAsymmetricDLNFlow` when `u₀ i ≠ v₀ i`. -/
theorem dlnAsymNeg_pos_of_flow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) {i : Fin d} (h0 : u 0 i ≠ v 0 i) {t : ℝ}
    (ht : 0 ≤ t) : 0 < dlnAsymNeg (u t) (v t) i :=
  sq_pos_of_ne_zero (div_ne_zero (by
    simpa [sub_eq_add_neg] using asym_halfSum_ne_zero_of_flow hflow i (-1) (Or.inr rfl)
      (by simpa [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] using h0) t ht) two_ne_zero)

/-- Along `IsAsymmetricDLNFlow` with PSD `M`, `t ↦ ℓ(v(t) ∘ u(t))` is non-increasing. -/
theorem dlnAsym_quadLoss_antitone {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (q : EuclideanSpace ℝ (Fin d)) (c : ℝ) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hflow : IsAsymmetricDLNFlow M q u v) :
    AntitoneOn (fun t ↦ quadLoss M.toEuclideanLin q c (hadamardProd (v t) (u t))) (Ici 0) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ quadLoss M.toEuclideanLin q c (hadamardProd (v r) (u r)))
        (-∑ i : Fin d, (u t i ^ 2 + v t i ^ 2) *
          gradQuadLoss M.toEuclideanLin q (hadamardProd (v t) (u t)) i ^ 2) (Ici 0) t :=
            fun t ht ↦ by
    obtain ⟨hu, hv⟩ := hflow t ht
    refine ((hasGradientAt_quadLoss (isSymmPSD_toEuclideanLin hM) q c
      (hadamardProd (v t) (u t))).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_hadamardProd hv hu)).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.add_apply, hadamardProd_apply, PiLp.neg_apply]; ring
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t _ ↦
    neg_nonpos.2 (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- Lifted mirror-flow reduction: when `∀ i, u 0 i ≠ ± v 0 i`, `(w⁺, w⁻)` and `(x⁺, x⁻)` form a
Lipschitz `IsMirrorFlowWithPrimal` solution for `dlnAsymLiftedPotential d`, `liftedDLNMatrix M`,
and `dlnPair q (-q)`. -/
theorem lifted_mirrorFlow_of_isAsymmetricDLNFlow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hflow : IsAsymmetricDLNFlow M q u v)
    (h0 : ∀ i : Fin d, u 0 i ≠ v 0 i ∧ u 0 i ≠ -v 0 i) :
    let w := fun t ↦ dlnPair (dlnAsymDualPos (u t) (v t)) (dlnAsymDualNeg (u t) (v t))
    let x := fun t ↦ dlnPair (dlnAsymPos (u t) (v t)) (dlnAsymNeg (u t) (v t))
    (∃ K : ℝ≥0, LipschitzOnWith K w (Ici 0)) ∧
      IsMirrorFlowWithPrimal (dlnAsymLiftedPotential d) (liftedDLNMatrix M).toEuclideanLin
        (dlnPair q (-q)) w x := by
  intro w x; let gL := gradQuadLoss (liftedDLNMatrix M).toEuclideanLin (dlnPair q (-q))
  have hlog_d : ∀ {f : ℝ → EuclideanSpace ℝ (Fin d)} {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ},
      (∀ i, 0 < f t i) → HasDerivWithinAt f f' (Ici 0) t →
      HasDerivWithinAt (fun r ↦ WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * Real.log (f r i)))
        (WithLp.toLp 2 (fun i ↦ f' i / (2 * f t i))) (Ici 0) t := fun {f f' t} hpos hf ↦ by
    rw [hasDerivWithinAt_euclidean_iff] at hf ⊢; intro i
    refine (((Real.hasDerivAt_log (hpos i).ne').comp_hasDerivWithinAt t (hf i)).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only; have := (hpos i).ne'; field_simp
  have hsq : ∀ y : ℝ, Real.log |y| = (1 / 2 : ℝ) * Real.log (y ^ 2) := fun y ↦ by
    simp only [Real.log_pow, Nat.cast_ofNat, Real.log_abs]; ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (-gL (x t)) (Ici 0) t := fun t ht ↦ by
    have hd_pos : HasDerivWithinAt (fun r ↦ dlnAsymDualPos (u r) (v r))
        (-gradQuadLoss M.toEuclideanLin q (dlnAsymPos (u t) (v t) - dlnAsymNeg (u t) (v t)))
        (Ici 0) t := by
      rw [show (fun r ↦ dlnAsymDualPos (u r) (v r)) =
        fun r ↦ WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * Real.log (dlnAsymPos (u r) (v r) i)) from
          funext fun _ ↦ by ext i; exact hsq _]
      refine (hlog_d (fun i ↦ dlnAsymPos_pos_of_flow hflow (h0 i).2 ht)
        (hasDerivWithinAt_dlnAsymPos hflow ht)).congr_deriv ?_
      ext i; have hp := (dlnAsymPos_pos_of_flow hflow (h0 i).2 ht).ne'
      simp only [PiLp.smul_apply, smul_eq_mul, hadamardProd_apply, PiLp.neg_apply]; field_simp
    have hd_neg : HasDerivWithinAt (fun r ↦ dlnAsymDualNeg (u r) (v r))
        (gradQuadLoss M.toEuclideanLin q (dlnAsymPos (u t) (v t) - dlnAsymNeg (u t) (v t)))
        (Ici 0) t := by
      rw [show (fun r ↦ dlnAsymDualNeg (u r) (v r)) =
        fun r ↦ WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * Real.log (dlnAsymNeg (u r) (v r) i)) from
          funext fun _ ↦ by ext i; exact hsq _]
      refine (hlog_d (fun i ↦ dlnAsymNeg_pos_of_flow hflow (h0 i).1 ht)
        (hasDerivWithinAt_dlnAsymNeg hflow ht)).congr_deriv ?_
      ext i; have hn := (dlnAsymNeg_pos_of_flow hflow (h0 i).1 ht).ne'
      simp only [PiLp.smul_apply, smul_eq_mul, hadamardProd_apply]; field_simp
    refine (hasDerivWithinAt_dlnPair_iff.2 ⟨hd_pos, hd_neg⟩).congr_deriv ?_
    ext k; refine Fin.addCases (fun i ↦ by simp [gL, x]) (fun i ↦ by simp [gL, x]; ring) k
  have hL := isSymmPSD_toEuclideanLin hM; let Ls := (psdSqrt M.toEuclideanLin).toContinuousLinearMap
  let pinv := psdPinverseSqrt M.toEuclideanLin; let g := gradQuadLoss M.toEuclideanLin q
  let K_nn : ℝ≥0 := ⟨Real.sqrt 2 * (‖Ls‖ * ‖pinv (g (hadamardProd (v 0) (u 0)))‖), by positivity⟩
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖-gL (x t)‖₊ ≤ K_nn := fun t ht ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg]
    have hloss := dlnAsym_quadLoss_antitone hM q 0 hflow (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    dsimp only at hloss
    rw [quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hL hq 0,
      quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hL hq 0] at hloss
    have hgt : ‖g (hadamardProd (v t) (u t))‖ ≤ ‖Ls‖ * ‖pinv (g (hadamardProd (v 0) (u 0)))‖ :=
      calc ‖g (hadamardProd (v t) (u t))‖
          = ‖Ls (pinv (g (hadamardProd (v t) (u t))))‖ := by
            rw [show Ls (pinv _) = _ from psdSqrt_psdPinverseSqrt_gradQuadLoss hL hq _]
        _ ≤ ‖Ls‖ * ‖pinv (g (hadamardProd (v t) (u t)))‖ := Ls.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
            simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
              (show ‖pinv (g (hadamardProd (v t) (u t)))‖ ^ 2 ≤
                ‖pinv (g (hadamardProd (v 0) (u 0)))‖ ^ 2 by dsimp only [pinv, g]; linarith))
            (norm_nonneg Ls)
    rw [show ‖gL (x t)‖ = Real.sqrt 2 * ‖g (hadamardProd (v t) (u t))‖ from by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      simp only [gL, x, gradQuadLoss_liftedDLNMatrix, dlnAsymPos_sub_dlnAsymNeg, norm_sq_dlnPair,
        norm_neg, ← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]; rfl]
    exact mul_le_mul_of_nonneg_left hgt (Real.sqrt_nonneg 2)
  refine ⟨⟨K_nn, (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv hbound⟩, ?_⟩
  rw [isMirrorFlowWithPrimal_iff_ae_Ioi, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t (ht : 0 < t) ↦ ?_
  have hd_t := (hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hx_pos : ∀ k : Fin (d + d), 0 < x t k := Fin.addCases
    (fun i ↦ by simpa [x] using dlnAsymPos_pos_of_flow hflow (h0 i).2 ht.le)
    (fun i ↦ by simpa [x] using dlnAsymNeg_pos_of_flow hflow (h0 i).1 ht.le)
  have hlog_eq : WithLp.toLp 2 (fun k ↦ (1 / 2 : ℝ) * Real.log (x t k)) = w t := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp [x, w, dlnPair_natAdd]
  have hdom : ∀ᶠ y in 𝓝 (x t), dlnAsymLiftedPotential d y ≠ ⊤ := by
    filter_upwards [Filter.eventually_all.2 fun k ↦
      (PiLp.continuous_apply 2 _ k).continuousAt.eventually (Ioi_mem_nhds (hx_pos k))] with y hy
    rw [← mem_effDom_iff, effDom_dlnAsymLiftedPotential, mem_nonnegOrthant_iff]
    exact fun k ↦ (hy k).le
  have hgrad : HasGradientAt (fun y ↦ (dlnAsymLiftedPotential d y).toReal) (w t) (x t) := by
    rw [← hlog_eq, show (fun y ↦ (dlnAsymLiftedPotential d y).toReal) =
        fun y ↦ (1 / 2 : ℝ) * (orthantEntropicPotential (d + d) y).toReal from
      funext fun y ↦ by simp [dlnAsymLiftedPotential, EReal.toReal_mul],
      hasGradientAt_iff_hasFDerivAt]
    refine (((hasDerivAt_id _).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt (x t)
      (hasGradientAt_orthantEntropicPotential hx_pos).hasFDerivAt).congr_fderiv ?_
    ext y; simp [smul_eq_mul, euclidean_inner_eq_sum, Finset.mul_sum, mul_assoc]
  have hh := isGammaZero_dlnAsymLiftedPotential d
  exact ⟨hd_t.differentiableAt, hd_t.deriv,
    by rw [subdiff_eq_singleton_of_hasGradientAt hh.convex_epigraph hh.ne_bot hdom hgrad]; rfl⟩

end AsymmetricDLNFlow

section ODEExistenceUniqueness

private noncomputable def dlnRHS {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (d + d))) :
    EuclideanSpace ℝ (Fin (d + d)) :=
  let g := gradQuadLoss M.toEuclideanLin q (hadamardProd (dlnRight z) (dlnLeft z))
  dlnPair (-hadamardProd (dlnRight z) g) (-hadamardProd (dlnLeft z) g)

private lemma hasDerivWithinAt_dlnPair_iff_ode {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun r ↦ dlnPair (u r) (v r)) (dlnRHS M q (dlnPair (u t) (v t))) s t ↔
      HasDerivWithinAt u
        (-hadamardProd (v t) (gradQuadLoss M.toEuclideanLin q (hadamardProd (v t) (u t)))) s t ∧
      HasDerivWithinAt v
        (-hadamardProd (u t) (gradQuadLoss M.toEuclideanLin q (hadamardProd (v t) (u t)))) s t := by
  simpa only [dlnRHS, dlnLeft_dlnPair, dlnRight_dlnPair] using
    (hasDerivWithinAt_dlnPair_iff (f := u) (g := v) (s := s) (t := t))

private lemma dlnRHS_norm_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R)
    {z : EuclideanSpace ℝ (Fin (d + d))} (hz : ‖z‖ ≤ R) :
    ‖dlnRHS M q z‖ ≤ 2 * R * (‖M.toEuclideanLin.toContinuousLinearMap‖ * R ^ 2 + ‖q‖) := by
  let LM := M.toEuclideanLin.toContinuousLinearMap
  have hu := (norm_dlnLeft_le z).trans hz; have hv := (norm_dlnRight_le z).trans hz
  have hx : ‖hadamardProd (dlnRight z) (dlnLeft z)‖ ≤ R ^ 2 :=
    (norm_hadamardProd_le _ _).trans (by rw [sq]; exact mul_le_mul hv hu (norm_nonneg _) hR)
  have hg : ‖gradQuadLoss M.toEuclideanLin q (hadamardProd (dlnRight z) (dlnLeft z))‖ ≤
      ‖LM‖ * R ^ 2 + ‖q‖ := by
    rw [gradQuadLoss_apply]; exact (norm_sub_le _ _).trans
      (add_le_add ((LM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) le_rfl)
  have h1 := (norm_hadamardProd_le _ _).trans (mul_le_mul hv hg (norm_nonneg _) hR)
  have h2 := (norm_hadamardProd_le _ _).trans (mul_le_mul hu hg (norm_nonneg _) hR)
  rw [← norm_neg (hadamardProd (dlnRight z) _)] at h1
  rw [← norm_neg (hadamardProd (dlnLeft z) _)] at h2
  exact (norm_dlnPair_le_add _ _).trans (by linarith)

private lemma dlnRHS_lipschitzOnWith {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (2 * (3 * ‖M.toEuclideanLin.toContinuousLinearMap‖ * R ^ 2 + ‖q‖)).toNNReal
      (dlnRHS M q) (closedBall 0 R) := by
  let LM := M.toEuclideanLin.toContinuousLinearMap
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, mem_closedBall_zero_iff] at *
  let u₁ := dlnLeft z₁; let v₁ := dlnRight z₁; let u₂ := dlnLeft z₂; let v₂ := dlnRight z₂
  let g₁ := gradQuadLoss M.toEuclideanLin q (hadamardProd v₁ u₁)
  let g₂ := gradQuadLoss M.toEuclideanLin q (hadamardProd v₂ u₂)
  have hu₁ : ‖u₁‖ ≤ R := (norm_dlnLeft_le z₁).trans hz₁
  have hv₂ : ‖v₂‖ ≤ R := (norm_dlnRight_le z₂).trans hz₂
  have hu₂ : ‖u₂‖ ≤ R := (norm_dlnLeft_le z₂).trans hz₂
  have hdu : ‖u₁ - u₂‖ ≤ ‖z₁ - z₂‖ := by
    simpa [show dlnLeft (z₁ - z₂) = u₁ - u₂ by ext i; simp [u₁, u₂]] using norm_dlnLeft_le (z₁ - z₂)
  have hdv : ‖v₁ - v₂‖ ≤ ‖z₁ - z₂‖ := by
    simpa [show dlnRight (z₁ - z₂) = v₁ - v₂ by ext i; simp [v₁, v₂]] using
      norm_dlnRight_le (z₁ - z₂)
  have hdx : ‖hadamardProd v₁ u₁ - hadamardProd v₂ u₂‖ ≤ 2 * R * ‖z₁ - z₂‖ := by
    have := norm_hadamardProd_sub_le v₁ u₁ v₂ u₂
    have h1 := (mul_le_mul hdv hu₁ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    linarith [mul_le_mul hv₂ hdu (norm_nonneg _) hR]
  have hdg : ‖g₁ - g₂‖ ≤ 2 * ‖LM‖ * R * ‖z₁ - z₂‖ := by
    rw [show g₁ - g₂ = LM (hadamardProd v₁ u₁ - hadamardProd v₂ u₂) by
      simp [g₁, g₂, gradQuadLoss_apply, LM]]
    exact (LM.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hdx (norm_nonneg _)).trans_eq (by ring))
  have hg₁ : ‖g₁‖ ≤ ‖LM‖ * R ^ 2 + ‖q‖ := by
    have hx₁ : ‖hadamardProd v₁ u₁‖ ≤ R ^ 2 := (norm_hadamardProd_le _ _).trans
      (by rw [sq]; exact mul_le_mul ((norm_dlnRight_le z₁).trans hz₁) hu₁ (norm_nonneg _) hR)
    rw [show g₁ = LM (hadamardProd v₁ u₁) - q from gradQuadLoss_apply _ _ _]
    exact (norm_sub_le _ _).trans
      (add_le_add ((LM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx₁ (norm_nonneg _))) le_rfl)
  have hcomp : ∀ a₁ a₂ : EuclideanSpace ℝ (Fin d), ‖a₂‖ ≤ R → ‖a₁ - a₂‖ ≤ ‖z₁ - z₂‖ →
      ‖-hadamardProd a₁ g₁ - -hadamardProd a₂ g₂‖ ≤ (3 * ‖LM‖ * R ^ 2 + ‖q‖) * ‖z₁ - z₂‖ :=
    fun a₁ a₂ ha₂ hda ↦ by
      rw [show -hadamardProd a₁ g₁ - -hadamardProd a₂ g₂ =
        -(hadamardProd a₁ g₁ - hadamardProd a₂ g₂) by abel, norm_neg]
      have := norm_hadamardProd_sub_le a₁ g₁ a₂ g₂
      have h1 := (mul_le_mul hda hg₁ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      linarith [mul_le_mul ha₂ hdg (norm_nonneg _) hR]
  change ‖dlnPair (-hadamardProd v₁ g₁) (-hadamardProd u₁ g₁) -
    dlnPair (-hadamardProd v₂ g₂) (-hadamardProd u₂ g₂)‖ ≤ 2 * (3 * ‖LM‖ * R ^ 2 + ‖q‖) * ‖z₁ - z₂‖
  rw [← dlnPair_sub]
  exact (norm_dlnPair_le_add _ _).trans (by linarith [hcomp v₁ v₂ hv₂ hdv, hcomp u₁ u₂ hu₂ hdu])

private lemma dln_ode_unique_Icc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) {T : ℝ} {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin (d + d))}
    (hc1 : ContinuousOn z₁ (Icc 0 T)) (hc2 : ContinuousOn z₂ (Icc 0 T))
    (hd1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt z₁ (dlnRHS M q (z₁ t)) (Ici t) t)
    (hd2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt z₂ (dlnRHS M q (z₂ t)) (Ici t) t)
    (h0 : z₁ 0 = z₂ 0) : EqOn z₁ z₂ (Icc 0 T) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image hc1.norm
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image hc2.norm
  exact ODE_solution_unique_of_mem_Icc_right
    (fun _ _ ↦ dlnRHS_lipschitzOnWith M q (le_max_left 0 (max R₁ R₂)))
    hc1 hd1 (fun t ht ↦ mem_closedBall_zero_iff.2 ((hR₁ ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))))
    hc2 hd2 (fun t ht ↦ mem_closedBall_zero_iff.2 ((hR₂ ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) h0

/-- Uniqueness of solutions to `IsAsymmetricDLNFlow` on `[0, ∞)` with given initial values. -/
theorem asymmetricDLN_unique {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u₁ v₁ u₂ v₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h1 : IsAsymmetricDLNFlow M q u₁ v₁) (h2 : IsAsymmetricDLNFlow M q u₂ v₂)
    (hu0 : u₁ 0 = u₂ 0) (hv0 : v₁ 0 = v₂ 0) :
    EqOn u₁ u₂ (Ici 0) ∧ EqOn v₁ v₂ (Ici 0) := by
  let z₁ := fun t ↦ dlnPair (u₁ t) (v₁ t); let z₂ := fun t ↦ dlnPair (u₂ t) (v₂ t)
  have hz1 := fun t ht ↦ (hasDerivWithinAt_dlnPair_iff_ode M q u₁ v₁ (Ici 0) t).2 (h1 t ht)
  have hz2 := fun t ht ↦ (hasDerivWithinAt_dlnPair_iff_ode M q u₂ v₂ (Ici 0) t).2 (h2 t ht)
  have huniq : ∀ t ≥ (0 : ℝ), z₁ t = z₂ t := fun t ht ↦ dln_ode_unique_Icc M q
    (fun s hs ↦ (hz1 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hz2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hz1 s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs ↦ (hz2 s hs.1).mono (Ici_subset_Ici.2 hs.1)) (by simp only [hu0, hv0]) ⟨ht, le_rfl⟩
  exact ⟨fun t ht ↦ by simpa [z₁, z₂] using congrArg dlnLeft (huniq t ht),
    fun t ht ↦ by simpa [z₁, z₂] using congrArg dlnRight (huniq t ht)⟩

private noncomputable def dlnClamp {d : ℕ} (R : ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) :
    EuclideanSpace ℝ (Fin (d + d)) := WithLp.toLp 2 (fun k ↦ max (-R) (min R (z k)))
private lemma dlnClamp_eq_self {d : ℕ} {R : ℝ} {z : EuclideanSpace ℝ (Fin (d + d))}
    (hz : ‖z‖ ≤ R) : dlnClamp R z = z := by
  ext k; obtain ⟨hk1, hk2⟩ := abs_le.1 ((norm_coord_le z k).trans hz)
  simp [dlnClamp, min_eq_right hk2, max_eq_right hk1]
private lemma dlnClamp_norm_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖dlnClamp R z‖ ≤ Real.sqrt (d + d) * R := by
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hR)]
    using Real.sqrt_le_sqrt (show ‖dlnClamp R z‖ ^ 2 ≤ (Real.sqrt (d + d) * R) ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
      calc ∑ k : Fin (d + d), (dlnClamp R z k) ^ 2
          ≤ ∑ _ : Fin (d + d), R ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩ :
                |dlnClamp R z k| ≤ R) 2
        _ = (d + d : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add])
private lemma dlnClamp_lipschitz {d : ℕ} (R : ℝ) : LipschitzWith 1 (dlnClamp (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
    (show ‖dlnClamp R z₁ - dlnClamp R z₂‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmin : |min R (z₁ k) - min R (z₂ k)| ≤ |z₁ k - z₂ k| := by
        rcases le_total (z₁ k) R with h1 | h1 <;> rcases le_total (z₂ k) R with h2 | h2
        · simp [h1, h2]
        · simp only [min_eq_right h1, min_eq_left h2]
          rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]; linarith
        · simp only [min_eq_left h1, min_eq_right h2]
          rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 (h2.trans h1))]; linarith
        · simp [h1, h2]
      have h1 := (abs_max_sub_max_le_abs (min R (z₁ k)) (min R (z₂ k)) (-R)).trans hmin
      rw [max_comm (min R (z₁ k)), max_comm (min R (z₂ k))] at h1
      simpa only [PiLp.sub_apply, dlnClamp, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
private lemma dlnRHS_energy_bound {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q b : EuclideanSpace ℝ (Fin d)} (hb : M.toEuclideanLin b = q)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    2 * ⟪z, dlnRHS M q z⟫_ℝ ≤ ⟪b, M.toEuclideanLin b⟫_ℝ := by
  let u := dlnLeft z; let v := dlnRight z; let x := hadamardProd v u
  have hinner : ⟪z, dlnRHS M q z⟫_ℝ = -2 * ⟪x, M.toEuclideanLin x - q⟫_ℝ := by
    nth_rw 1 [← dlnPair_dlnLeft_dlnRight z]; simp only [dlnRHS, inner_dlnPair, inner_neg_right]
    rw [gradQuadLoss_apply, ← inner_hadamardProd_left u v, ← inner_hadamardProd_left v u,
      hadamardProd_comm u v]; ring
  have hL := isSymmPSD_toEuclideanLin hM
  have hid : -4 * ⟪x, M.toEuclideanLin x - q⟫_ℝ =
      -4 * ⟪x - (1 / 2 : ℝ) • b, M.toEuclideanLin (x - (1 / 2 : ℝ) • b)⟫_ℝ +
        ⟪b, M.toEuclideanLin b⟫_ℝ := by
    rw [← hb]; simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (M.toEuclideanLin x) b, hL.isSymmetric x b]; ring
  linarith [hL.inner_nonneg (x - (1 / 2 : ℝ) • b)]

private lemma asymDLN_local_Icc_exists {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (z₀ : EuclideanSpace ℝ (Fin (d + d))) (N : ℕ) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin (d + d)), z 0 = z₀ ∧
      ∀ t ∈ Icc (0 : ℝ) (N + 1 : ℝ),
        HasDerivWithinAt z (dlnRHS M q (z t)) (Icc (0 : ℝ) (N + 1 : ℝ)) t := by
  obtain ⟨b, hb⟩ := hq; let T_nn : ℝ≥0 := (N : ℝ≥0) + 1; let T : ℝ := (N : ℝ) + 1
  have hT_eq : (T_nn : ℝ) = T := by simp [T_nn, T]
  let C := ⟪b, M.toEuclideanLin b⟫_ℝ
  have hC : 0 ≤ C := (isSymmPSD_toEuclideanLin hM).inner_nonneg b
  let R := Real.sqrt (‖z₀‖ ^ 2 + C * T + 1); have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  let R' := Real.sqrt (d + d) * R; have hR'_nn : 0 ≤ R' := by positivity
  let f := fun (_ : ℝ) z ↦ dlnRHS M q (dlnClamp R z)
  let L_nn : ℝ≥0 :=
    ⟨2 * R' * (‖M.toEuclideanLin.toContinuousLinearMap‖ * R' ^ 2 + ‖q‖), by positivity⟩
  let K_nn : ℝ≥0 := (2 * (3 * ‖M.toEuclideanLin.toContinuousLinearMap‖ * R' ^ 2 + ‖q‖)).toNNReal
  have hpl : IsPicardLindelof f ⟨0, left_mem_Icc.2 T_nn.2⟩ z₀ (L_nn * T_nn) 0 L_nn K_nn :=
    { lipschitzOnWith := fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ by
        have h1 := (dlnRHS_lipschitzOnWith M q hR'_nn).dist_le_mul (dlnClamp R z₁)
          (mem_closedBall_zero_iff.2 (dlnClamp_norm_le hR_pos.le z₁)) (dlnClamp R z₂)
          (mem_closedBall_zero_iff.2 (dlnClamp_norm_le hR_pos.le z₂))
        have h2 := (dlnClamp_lipschitz (d := d) R).dist_le_mul z₁ z₂
        simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1 h2 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K_nn.2)
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ z _ ↦ dlnRHS_norm_le M q hR'_nn (dlnClamp_norm_le hR_pos.le z)
      mul_max_le := by simp }
  obtain ⟨z, hz0, hzd_raw⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀; change z 0 = z₀ at hz0
  have hzd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (f t (z t)) (Icc 0 T) t := hT_eq ▸ hzd_raw
  have hcont_z : ContinuousOn z (Icc 0 T) := fun t ht ↦ (hzd t ht).continuousWithinAt
  have hstay : ∀ t ∈ Icc 0 T, ‖z t‖ < R := by
    by_contra hnot; push Not at hnot
    obtain ⟨t_star, ht_mem, ht_least⟩ := (isCompact_Icc.of_isClosed_subset
      (hcont_z.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      fun _ ht ↦ ht.1).exists_isLeast hnot
    have h0_lt : ‖z 0‖ < R := by
      rw [hz0, ← Real.sqrt_sq (norm_nonneg z₀)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by linarith [mul_nonneg hC (by positivity : (0 : ℝ) ≤ T)])
    have ht_pos : 0 < t_star := ht_mem.1.1.lt_of_ne' fun h0 ↦ by
      rw [h0] at ht_mem; linarith [show R ≤ ‖z 0‖ from ht_mem.2, h0_lt]
    have hlt_left : ∀ s ∈ Ico 0 t_star, ‖z s‖ < R := fun s hs ↦ by
      by_contra hsR
      exact absurd (ht_least ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, not_lt.1 hsR⟩) (not_le.2 hs.2)
    have hle_R : ∀ t ∈ Icc 0 t_star, ‖z t‖ ≤ R := fun t ht ↦ ((
      (hcont_z.mono (Icc_subset_Icc_right ht_mem.1.2)).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic).closure_subset_iff.2
      (fun s hs ↦ ⟨Ico_subset_Icc_self hs, (hlt_left s hs).le⟩) (closure_Ico ht_pos.ne ▸ ht)).2
    let ψ := fun t ↦ ‖z t‖ ^ 2 - C * t
    have hψ_d : ∀ t ∈ Icc 0 t_star,
        HasDerivWithinAt ψ (2 * ⟪z t, dlnRHS M q (z t)⟫_ℝ - C) (Icc 0 t_star) t := fun t ht ↦ by
      have hzt := (hzd t ⟨ht.1, ht.2.trans ht_mem.1.2⟩).mono (Icc_subset_Icc_right ht_mem.1.2)
      simp only [f, dlnClamp_eq_self (hle_R t ht)] at hzt
      have hsq : HasDerivWithinAt (fun r ↦ ‖z r‖ ^ 2) (2 * ⟪z t, dlnRHS M q (z t)⟫_ℝ)
          (Icc 0 t_star) t := by
        rw [show (fun r ↦ ‖z r‖ ^ 2) = fun r ↦ ⟪z r, z r⟫_ℝ from
          funext fun r ↦ (real_inner_self_eq_norm_sq _).symm]
        exact (hzt.inner ℝ hzt).congr_deriv (by rw [real_inner_comm, two_mul])
      exact hsq.sub (by simpa using (hasDerivWithinAt_id t (Icc 0 t_star)).const_mul C)
    have hle_0 := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t_star)
      (fun t ht ↦ (hψ_d t ht).continuousWithinAt)
      (fun t ht ↦ (hψ_d t (interior_subset ht)).mono interior_subset)
      fun t _ ↦ sub_nonpos.2 (dlnRHS_energy_bound hM hb (z t)))
      (left_mem_Icc.2 ht_pos.le) (right_mem_Icc.2 ht_pos.le) ht_pos.le
    have hRsq : R ^ 2 = ‖z₀‖ ^ 2 + C * T + 1 := Real.sq_sqrt (by positivity)
    have hstar_sq : R ^ 2 ≤ ‖z t_star‖ ^ 2 := pow_le_pow_left₀ hR_pos.le ht_mem.2 2
    have hCT : C * t_star ≤ C * T := mul_le_mul_of_nonneg_left ht_mem.1.2 hC
    simp only [ψ, hz0, mul_zero, sub_zero] at hle_0; linarith
  exact ⟨z, hz0, fun t ht ↦ by simpa only [f, dlnClamp_eq_self (hstay t ht).le] using hzd t ht⟩

/-- **Global existence and uniqueness of asymmetric DLN trajectories on `[0, ∞)`.** -/
theorem asymmetricDLN_existsUnique {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ u v : ℝ → EuclideanSpace ℝ (Fin d),
      u 0 = u₀ ∧ v 0 = v₀ ∧ IsAsymmetricDLNFlow M q u v ∧
      ∀ u' v' : ℝ → EuclideanSpace ℝ (Fin d),
        u' 0 = u₀ → v' 0 = v₀ → IsAsymmetricDLNFlow M q u' v' →
          EqOn u' u (Ici 0) ∧ EqOn v' v (Ici 0) := by
  classical
  let z₀ := dlnPair u₀ v₀
  choose zN hzN0 hzNd using fun N : ℕ ↦ asymDLN_local_Icc_exists hM hq z₀ N
  have hagree : ∀ (N₁ N₂ : ℕ) {t : ℝ}, 0 ≤ t → t ≤ N₁ + 1 → t ≤ N₂ + 1 →
      zN N₁ t = zN N₂ t := fun N₁ N₂ t ht ht1 ht2 ↦ by
    let T := min (N₁ + 1 : ℝ) (N₂ + 1 : ℝ)
    have hd_ici : ∀ (N : ℕ), T ≤ (N + 1 : ℝ) → ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (zN N) (dlnRHS M q (zN N s)) (Ici s) s := fun N hTN s hs ↦ by
      have hds := hzNd N s ⟨hs.1, hs.2.le.trans hTN⟩
      have hlt : s < (N + 1 : ℝ) := hs.2.trans_le hTN
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · exact hds.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE hlt)
        Ico_subset_Icc_self)
      · exact (hds.hasDerivAt (Icc_mem_nhds hs_pos hlt)).hasDerivWithinAt
    exact dln_ode_unique_Icc M q
      (fun s hs ↦ (hzNd N₁ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right (min_le_left _ _)))
      (fun s hs ↦ (hzNd N₂ s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right (min_le_right _ _)))
      (hd_ici N₁ (min_le_left _ _)) (hd_ici N₂ (min_le_right _ _))
      (by rw [hzN0 N₁, hzN0 N₂]) ⟨ht, le_min ht1 ht2⟩
  let z_glob := fun t ↦ if 0 ≤ t then zN (Nat.ceil t) t else z₀
  let u := fun t ↦ dlnLeft (z_glob t); let v := fun t ↦ dlnRight (z_glob t)
  have hz0 : z_glob 0 = z₀ := by simp [z_glob, hzN0]
  have hflow_z : ∀ t ≥ (0 : ℝ), HasDerivWithinAt z_glob (dlnRHS M q (z_glob t)) (Ici 0) t := by
    intro t ht; let N : ℕ := Nat.ceil t + 1
    have ht_lt : t < (N : ℝ) + 1 := by
      have := Nat.le_ceil t; simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    have hcongr : Set.EqOn z_glob (zN N) (Icc (0 : ℝ) (N + 1 : ℝ)) := fun s hs ↦ by
      simp only [z_glob, hs.1, ↓reduceIte]
      exact hagree (Nat.ceil s) N hs.1 (by linarith [Nat.le_ceil s]) hs.2
    have hds := hzNd N t ⟨ht, ht_lt.le⟩; rw [hcongr ⟨ht, ht_lt.le⟩]
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact (hds.congr_of_eventuallyEq_of_mem (eventually_of_mem self_mem_nhdsWithin fun s hs ↦
        hcongr hs) (left_mem_Icc.2 (by positivity))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE ht_lt) Ico_subset_Icc_self)
    · have hnhd : Icc (0 : ℝ) (N + 1 : ℝ) ∈ 𝓝 t := Icc_mem_nhds ht_pos ht_lt
      exact ((hds.hasDerivAt hnhd).congr_of_eventuallyEq
        (eventually_of_mem hnhd fun s hs ↦ hcongr hs)).hasDerivWithinAt
  have hflow_uv : IsAsymmetricDLNFlow M q u v := fun t ht ↦ by
    rw [← hasDerivWithinAt_dlnPair_iff_ode,
      show (fun r ↦ dlnPair (u r) (v r)) = z_glob from funext fun _ ↦ dlnPair_dlnLeft_dlnRight _,
      dlnPair_dlnLeft_dlnRight]; exact hflow_z t ht
  refine ⟨u, v, by simp [u, hz0, z₀], by simp [v, hz0, z₀], hflow_uv,
    fun u' v' hu' hv' hflow' ↦ asymmetricDLN_unique hflow' hflow_uv
      (by simp [hu', u, hz0, z₀]) (by simp [hv', v, hz0, z₀])⟩

end ODEExistenceUniqueness

section LimitingTheoremAndISS

private noncomputable def posPartVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ max (y i) 0)
private noncomputable def negPartVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ max (-y i) 0)
private lemma posPartVec_sub_negPartVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    posPartVec y - negPartVec y = y := by ext i; simp [posPartVec, negPartVec]

private lemma tendsto_posPart_negPart_of_sub_of_mul_zero {a b : ℕ → ℝ} {L : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hsub : Tendsto (fun k ↦ a k - b k) atTop (𝓝 L))
    (hmul : Tendsto (fun k ↦ a k * b k) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 (max L 0)) ∧ Tendsto b atTop (𝓝 (max (-L) 0)) := by
  have hsum : ∀ k, a k + b k = Real.sqrt ((a k - b k) ^ 2 + 4 * (a k * b k)) := fun k ↦ by
    rw [show (a k - b k) ^ 2 + 4 * (a k * b k) = (a k + b k) ^ 2 by ring,
      Real.sqrt_sq (add_nonneg (ha k) (hb k))]
  have hsqrt := by
    simpa [mul_zero, add_zero, Real.sqrt_sq_eq_abs] using ((hsub.pow 2).add (hmul.const_mul 4)).sqrt
  have hp : (L + |L|) / 2 = max L 0 := by
    rcases le_total L 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
  have hn : (-L + |L|) / 2 = max (-L) 0 := by
    rcases le_total L 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
  exact ⟨by rw [show a = fun k ↦ ((a k - b k) + Real.sqrt ((a k - b k) ^ 2 + 4 * (a k * b k))) / 2
            from funext fun k ↦ by rw [← hsum k]; ring, ← hp]; exact (hsub.add hsqrt).div_const 2,
         by rw [show b = fun k ↦ (-(a k - b k) + Real.sqrt ((a k - b k) ^ 2 + 4 * (a k * b k))) / 2
            from funext fun k ↦ by rw [← hsum k]; ring, ← hn];
              exact (hsub.neg.add hsqrt).div_const 2⟩

private lemma dln_w_coord_bounds {d : ℕ} {lam w : EuclideanSpace ℝ (Fin d)}
    {wL : EuclideanSpace ℝ (Fin (d + d))} (hnp : wL ∈ nonposOrthant (d + d))
    (hl : -(1 / 2 : ℝ) • (dlnLeft wL + dlnRight wL) = lam)
    (hw : (1 / 2 : ℝ) • (dlnLeft wL - dlnRight wL) = w) :
    (∀ i, dlnLeft wL i ≤ 0 ∧ dlnRight wL i ≤ 0 ∧
      -(1 / 2 : ℝ) * (dlnLeft wL i + dlnRight wL i) = lam i ∧
      (1 / 2 : ℝ) * (dlnLeft wL i - dlnRight wL i) = w i) ∧ (∀ i, |w i| ≤ lam i) := by
  have h1 : ∀ i, dlnLeft wL i ≤ 0 ∧ dlnRight wL i ≤ 0 ∧
      -(1 / 2 : ℝ) * (dlnLeft wL i + dlnRight wL i) = lam i ∧
      (1 / 2 : ℝ) * (dlnLeft wL i - dlnRight wL i) = w i := fun i ↦ by
    have hli := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hl
    have hwi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hw
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hli hwi
    exact ⟨mem_nonposOrthant_iff.1 hnp (Fin.castAdd d i),
      mem_nonposOrthant_iff.1 hnp (i.addNat d), by linarith, by linarith⟩
  exact ⟨h1, fun i ↦ by obtain ⟨_, _, hli, hwi⟩ := h1 i; rw [abs_le]; constructor <;> linarith⟩

private lemma dln_subdiff_lifted_to_weightedL1 {d : ℕ} {lam w : EuclideanSpace ℝ (Fin d)}
    {wL z : EuclideanSpace ℝ (Fin (d + d))}
    (hlam : ∀ i, 0 < lam i) (hnp : wL ∈ nonposOrthant (d + d))
    (hl : -(1 / 2 : ℝ) • (dlnLeft wL + dlnRight wL) = lam)
    (hw : (1 / 2 : ℝ) • (dlnLeft wL - dlnRight wL) = w)
    (hz : z ∈ subdiff (indicatorFun (nonposOrthant (d + d))) wL) :
    dlnLeft z - dlnRight z ∈ subdiff (fenchelConj (weightedL1Potential lam)) w := by
  obtain ⟨hc, hw_abs⟩ := dln_w_coord_bounds hnp hl hw
  rw [subdiff_indicatorFun_nonposOrthant_of_mem hnp] at hz; obtain ⟨hx_nn, hinner0⟩ := hz
  have hzp : ∀ i, 0 ≤ dlnLeft z i := fun i ↦ mem_nonnegOrthant_iff.1 hx_nn (Fin.castAdd d i)
  have hzn : ∀ i, 0 ≤ dlnRight z i := fun i ↦ mem_nonnegOrthant_iff.1 hx_nn (i.addNat d)
  have hsum0 : ∑ i : Fin d, (-(dlnLeft z i * dlnLeft wL i) +
    -(dlnRight z i * dlnRight wL i)) = 0 := by
    rw [← dlnPair_dlnLeft_dlnRight z, ← dlnPair_dlnLeft_dlnRight wL, inner_dlnPair,
      euclidean_inner_eq_sum, euclidean_inner_eq_sum] at hinner0
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]; linarith
  rw [subdiff_fenchelConj_weightedL1Potential hlam hw_abs]; intro i
  obtain ⟨hwp_le, hwn_le, hli, hwi⟩ := hc i
  have hti := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ add_nonneg
    (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hzp j) (hc j).1))
    (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hzn j) (hc j).2.1)))).1 hsum0 i
      (Finset.mem_univ i)
  have h1 := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hzp i) hwp_le)
  have h2 := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hzn i) hwn_le)
  have hp0 : dlnLeft z i * dlnLeft wL i = 0 := by linarith
  have hn0 : dlnRight z i * dlnRight wL i = 0 := by linarith
  refine ⟨fun hweq ↦ ?_, fun hwoo ↦ ?_, fun hweq ↦ ?_⟩
  · have hzn0 := (mul_eq_zero.1 hn0).resolve_right (by linarith [hlam i])
    simp only [PiLp.sub_apply, hzn0, sub_zero]; exact hzp i
  · have hzp0 := (mul_eq_zero.1 hp0).resolve_right (by linarith [hwoo.2])
    have hzn0 := (mul_eq_zero.1 hn0).resolve_right (by linarith [hwoo.1])
    simp only [PiLp.sub_apply, hzp0, hzn0, sub_self]
  · have hzp0 := (mul_eq_zero.1 hp0).resolve_right (by linarith [hlam i])
    simp only [PiLp.sub_apply, hzp0, zero_sub, neg_nonpos]; exact hzn i

private lemma dln_weightedL1_to_subdiff_lifted {d : ℕ} {lam w y : EuclideanSpace ℝ (Fin d)}
    {wL : EuclideanSpace ℝ (Fin (d + d))}
    (hlam : ∀ i, 0 < lam i) (hnp : wL ∈ nonposOrthant (d + d))
    (hl : -(1 / 2 : ℝ) • (dlnLeft wL + dlnRight wL) = lam)
    (hw : (1 / 2 : ℝ) • (dlnLeft wL - dlnRight wL) = w)
    (hy : y ∈ subdiff (fenchelConj (weightedL1Potential lam)) w) :
    dlnPair (posPartVec y) (negPartVec y) ∈
      subdiff (indicatorFun (nonposOrthant (d + d))) wL := by
  obtain ⟨hc, hw_abs⟩ := dln_w_coord_bounds hnp hl hw
  rw [subdiff_fenchelConj_weightedL1Potential hlam hw_abs] at hy
  rw [subdiff_indicatorFun_nonposOrthant_of_mem hnp]
  refine ⟨by simp only [mem_nonnegOrthant_iff, Fin.forall_fin_add, dlnPair_castAdd, dlnPair_natAdd,
      posPartVec, negPartVec]; exact ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩, ?_⟩
  rw [← dlnPair_dlnLeft_dlnRight wL, inner_dlnPair, euclidean_inner_eq_sum,
    euclidean_inner_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨_, _, hli, hwi⟩ := hc i; have habs := abs_le.1 (hw_abs i)
  simp only [dlnLeft_apply, dlnRight_apply, posPartVec, negPartVec]
  rcases lt_trichotomy (y i) 0 with hy_neg | hy0 | hy_pos
  · have hweq : w i = -lam i := by
      by_contra hne; exact absurd ((hy i).2.1 ⟨lt_of_le_of_ne habs.1 (Ne.symm hne),
        lt_of_le_of_ne habs.2 (fun heq ↦ absurd ((hy i).1 heq) hy_neg.not_ge)⟩) hy_neg.ne
    have hwn0 : wL (i.addNat d) = 0 := by rw [← dlnRight_apply]; linarith
    rw [max_eq_right hy_neg.le, hwn0]; ring
  · simp [hy0]
  · have hweq : w i = lam i := by
      by_contra hne; exact absurd ((hy i).2.1 ⟨lt_of_le_of_ne habs.1 (Ne.symm (fun heq ↦
        absurd ((hy i).2.2 heq) (not_le_of_gt hy_pos))), lt_of_le_of_ne habs.2 hne⟩) hy_pos.ne'
    have hwp0 : wL (Fin.castAdd d i) = 0 := by rw [← dlnLeft_apply]; linarith
    rw [max_eq_right (neg_nonpos.2 hy_pos.le), hwp0]; ring

private noncomputable def dlnCombineCLM {d : ℕ} (a b : ℝ) :
    EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ a • dlnLeft z + b • dlnRight z
      map_add' := fun _ _ ↦ by ext i; simp; ring
      map_smul' := fun _ _ ↦ by ext i; simp; ring }

private lemma lifted_limit_projects_to_weightedL1 {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {wBar₀Pos wBar₀Neg : EuclideanSpace ℝ (Fin d)}
    (ha : ∃ a ∈ LinearMap.range M.toEuclideanLin,
      (∀ i, wBar₀Pos i + a i < 0) ∧ (∀ i, wBar₀Neg i - a i < 0))
    {wbL xbL : ℝ → EuclideanSpace ℝ (Fin (d + d))} {KL : ℝ≥0}
    (hLipL : LipschitzOnWith KL wbL (Ici 0)) (hw0L : wbL 0 = dlnPair wBar₀Pos wBar₀Neg)
    (hxL : IsMirrorFlowWithPrimal (indicatorFun (nonnegOrthant (d + d)))
      (liftedDLNMatrix M).toEuclideanLin (dlnPair q (-q)) wbL xbL) :
    let wb0 := (1 / 2 : ℝ) • (wBar₀Pos - wBar₀Neg)
    let lam := -(1 / 2 : ℝ) • (wBar₀Pos + wBar₀Neg)
    let wT : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ (1 / 2 : ℝ) • (dlnLeft (wbL s) - dlnRight (wbL s))
    let xT : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ dlnLeft (xbL s) - dlnRight (xbL s)
    (∀ i, 0 < lam i) ∧ (∃ KT : ℝ≥0, LipschitzOnWith KT wT (Ici 0)) ∧ wT 0 = wb0 ∧
    (∀ s ≥ (0 : ℝ), -(1 / 2 : ℝ) • (dlnLeft (wbL s) + dlnRight (wbL s)) = lam) ∧
    IsMirrorFlowWithPrimal (weightedL1Potential lam) M.toEuclideanLin q wT xT := by
  intro wb0 lam wT xT; obtain ⟨a, _, haPos, haNeg⟩ := ha
  have hlam : ∀ i, 0 < lam i := fun i ↦ by
    simp only [lam, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith [haPos i, haNeg i]
  let Lh := dlnCombineCLM (d := d) (1 / 2) (-1 / 2)
  let Ls := dlnCombineCLM (d := d) (-1 / 2) (-1 / 2)
  have hLh : ∀ z, Lh z = (1 / 2 : ℝ) • (dlnLeft z - dlnRight z) := fun z ↦ by
    ext i; simp [Lh, dlnCombineCLM]; ring
  have hLs : ∀ z, Ls z = -(1 / 2 : ℝ) • (dlnLeft z + dlnRight z) := fun z ↦ by
    ext i; simp [Ls, dlnCombineCLM]; ring
  let lt := ⇑Ls ∘ wbL; have hlt_lip := Ls.lipschitzWith.comp_lipschitzOnWith hLipL
  rw [isMirrorFlowWithPrimal_iff_ae_Ioi] at hxL
  have hlt_ae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      DifferentiableAt ℝ lt s ∧ deriv lt s = 0 := by
    filter_upwards [hxL] with s ⟨hdw, hderiv, _⟩
    have hdl := Ls.hasFDerivAt.comp_hasDerivAt s hdw.hasDerivAt; refine ⟨hdl.differentiableAt, ?_⟩
    rw [hdl.deriv, hderiv, ← dlnPair_dlnLeft_dlnRight (xbL s), gradQuadLoss_liftedDLNMatrix]
    ext i; simp [hLs]; ring
  have hlt_const : ∀ s ≥ (0 : ℝ), lt s = lam := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp [lt, hLs, hw0L, lam]
    ext i
    have hgi : LipschitzOnWith (‖Ls‖₊ * KL) (fun r : ℝ ↦ (lt r i : ℝ)) (uIcc 0 s) := by
      rw [uIcc_of_le hs_pos.le]; refine LipschitzOnWith.of_dist_le_mul fun r hr τ hτ ↦ ?_
      have hd := hlt_lip.dist_le_mul r (Icc_subset_Ici_self hr) τ (Icc_subset_Ici_self hτ)
      rw [dist_eq_norm, dist_eq_norm] at hd; exact (norm_coord_le (lt r - lt τ) i).trans hd
    have hae : ∀ᵐ r ∂volume, r ∈ uIoc 0 s → deriv (fun τ : ℝ ↦ (lt τ i : ℝ)) r = 0 := by
      rw [uIoc_of_le hs_pos.le, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hlt_ae] with r h
      simpa [Function.comp_def, h.2] using
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt r
          h.1.hasDerivAt).deriv
    have hint := hgi.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero] at hint
    have h0i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (show lt 0 = lam by simp [lt, hLs, hw0L, lam])
    change 0 = lt s i - lt 0 i at hint; linarith
  have hind := isGammaZero_indicatorFun (nonnegOrthant_nonempty (d + d))
    (convex_nonnegOrthant (d + d)) (isClosed_nonnegOrthant (d + d))
  have hfT : IsMirrorFlowWithPrimal (weightedL1Potential lam) M.toEuclideanLin q wT xT := by
    rw [isMirrorFlowWithPrimal_iff_ae_Ioi, ae_restrict_iff' measurableSet_Ioi]
    rw [ae_restrict_iff' measurableSet_Ioi] at hxL
    filter_upwards [hxL] with s hs hs_pos
    obtain ⟨hdw, hderiv, hsub⟩ := hs hs_pos
    have hdt := Lh.hasFDerivAt.comp_hasDerivAt s hdw.hasDerivAt
    have hd_t : deriv wT s = -gradQuadLoss M.toEuclideanLin q (xT s) := by
      rw [show wT = Lh ∘ wbL from funext fun _ ↦ (hLh _).symm, hdt.deriv, hderiv,
        ← dlnPair_dlnLeft_dlnRight (xbL s), gradQuadLoss_liftedDLNMatrix]
      ext i; simp [hLh, xT]; ring
    have hx_c : xbL s ∈ subdiff (indicatorFun (nonposOrthant (d + d))) (wbL s) := by
      rw [← supportFun_nonnegOrthant, ← fenchelConj_indicatorFun]
      exact hind.mem_subdiff_iff_mem_subdiff_fenchelConj.1 hsub
    have hw_np : wbL s ∈ nonposOrthant (d + d) := by
      by_contra hnot; rw [subdiff_indicatorFun_nonposOrthant_of_notMem hnot] at hx_c; exact hx_c
    exact ⟨(show DifferentiableAt ℝ (Lh ∘ wbL) s from hdt.differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (hLh _).symm), hd_t,
      (isGammaZero_weightedL1Potential hlam).mem_subdiff_iff_mem_subdiff_fenchelConj.2
        (dln_subdiff_lifted_to_weightedL1 hlam hw_np
          (by simpa [lt, hLs] using hlt_const s hs_pos.le) rfl hx_c)⟩
  refine ⟨hlam, ⟨‖Lh‖₊ * KL, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      dsimp only [wT]; rw [← hLh (wbL s), ← hLh (wbL t)]
      exact (Lh.lipschitzWith.comp_lipschitzOnWith hLipL).dist_le_mul s hs t ht⟩,
    by simp [wT, wb0, hw0L], fun s hs ↦ by simpa [lt, hLs] using hlt_const s hs, hfT⟩

private lemma tendsto_dlnAsym_prod_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {u₀_fam v₀_fam : ℝ → EuclideanSpace ℝ (Fin d)}
    {u_fam v_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {wBar₀Pos wBar₀Neg : EuclideanSpace ℝ (Fin d)}
    (hinit_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i : Fin d, u₀_fam ε i ≠ v₀_fam ε i ∧ u₀_fam ε i ≠ -v₀_fam ε i)
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      u_fam ε 0 = u₀_fam ε ∧ v_fam ε 0 = v₀_fam ε ∧ IsAsymmetricDLNFlow M q (u_fam ε) (v_fam ε))
    {μ : ℝ → ℝ} (hμ : Tendsto μ (𝓝[>] (0 : ℝ)) atTop)
    (hw₀Pos_lim : Tendsto (fun ε ↦ (μ ε)⁻¹ • dlnAsymDualPos (u₀_fam ε) (v₀_fam ε))
      (𝓝[>] (0 : ℝ)) (𝓝 wBar₀Pos))
    (hw₀Neg_lim : Tendsto (fun ε ↦ (μ ε)⁻¹ • dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε))
      (𝓝[>] (0 : ℝ)) (𝓝 wBar₀Neg))
    (hlam : ∀ i, 0 < (-(1 / 2 : ℝ) • (wBar₀Pos + wBar₀Neg)) i) (i : Fin d) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun ε ↦ dlnAsymPos (u_fam ε (μ ε * s)) (v_fam ε (μ ε * s)) i *
      dlnAsymNeg (u_fam ε (μ ε * s)) (v_fam ε (μ ε * s)) i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hev : (fun ε ↦ dlnAsymPos (u_fam ε (μ ε * s)) (v_fam ε (μ ε * s)) i *
      dlnAsymNeg (u_fam ε (μ ε * s)) (v_fam ε (μ ε * s)) i) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ Real.exp (2 * μ ε * (((μ ε)⁻¹ • dlnAsymDualPos (u₀_fam ε) (v₀_fam ε)) i +
          ((μ ε)⁻¹ • dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε)) i)) := by
    filter_upwards [hinit_ne, hflow_fam, hμ.eventually_gt_atTop 0] with ε hne ⟨hu0, hv0, hfl⟩ hμε
    have hcons := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (hadamardProd_dlnAsymPos_dlnAsymNeg_eq_init hfl (mul_nonneg hμε.le hs))
    simp only [hadamardProd_apply, hu0, hv0, dlnAsymPos_apply, dlnAsymNeg_apply] at hcons ⊢
    rw [hcons, ← exp_two_mul_log_abs (div_ne_zero (fun h0 ↦ (hne i).2
      (eq_neg_of_add_eq_zero_left h0)) two_ne_zero), ← exp_two_mul_log_abs
      (div_ne_zero (sub_ne_zero.2 (hne i).1) two_ne_zero), ← Real.exp_add]
    congr 1; simp only [PiLp.smul_apply, smul_eq_mul, dlnAsymDualPos_apply, dlnAsymDualNeg_apply]
    field_simp [hμε.ne']
  have hsum : Tendsto (fun ε ↦ ((μ ε)⁻¹ • dlnAsymDualPos (u₀_fam ε) (v₀_fam ε)) i +
        ((μ ε)⁻¹ • dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε)) i)
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * (-(1 / 2 : ℝ) • (wBar₀Pos + wBar₀Neg)) i)) := by
    simpa only [Function.comp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      show -2 * (-(1 / 2 : ℝ) * (wBar₀Pos i + wBar₀Neg i)) = wBar₀Pos i + wBar₀Neg i by ring]
      using (((PiLp.continuous_apply 2 _ i).continuousAt.tendsto).comp hw₀Pos_lim).add
        (((PiLp.continuous_apply 2 _ i).continuousAt.tendsto).comp hw₀Neg_lim)
  exact (Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_neg
    (by linarith [hlam i] : -2 * (-(1 / 2 : ℝ) • (wBar₀Pos + wBar₀Neg)) i < 0)
    (hμ.const_mul_atTop two_pos) hsum)).congr' hev.symm

/-- **Main limiting theorem for asymmetric diagonal linear networks:**
Under `u₀^ε_i ≠ ± v₀^ε_i`, diverging logarithmic scale `μ^ε → +∞`, and limits
`(μ^ε)⁻¹ • log |(u₀^ε ± v₀^ε)/2| → w̄₀^{±} ∈ ℝ_{≤ 0}^d` satisfying `w̄₀^+ + a < 0` and
`w̄₀^- - a < 0` for some `a ∈ range M`, the rescaled trajectories converge to the unique Lipschitz
mirror flow `w̄` of `weightedL1Potential λ` (`λ = -(w̄₀^+ + w̄₀^-)/2`, `w̄₀ = (w̄₀^+ - w̄₀^-)/2`),
with weighted `L²`/`L¹` gradient and loss convergence and active-set optimality of accumulation
points. -/
theorem asymmetricDLN_limiting_mirrorFlow {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (c : ℝ) {u₀_fam v₀_fam : ℝ → EuclideanSpace ℝ (Fin d)}
    {u_fam v_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hinit_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i : Fin d, u₀_fam ε i ≠ v₀_fam ε i ∧ u₀_fam ε i ≠ -v₀_fam ε i)
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      u_fam ε 0 = u₀_fam ε ∧ v_fam ε 0 = v₀_fam ε ∧
        IsAsymmetricDLNFlow M q (u_fam ε) (v_fam ε))
    (hμ : Tendsto (fun ε ↦ Real.sqrt (∑ i : Fin d,
        (Real.log |(u₀_fam ε i + v₀_fam ε i) / 2| ^ 2 +
          Real.log |(u₀_fam ε i - v₀_fam ε i) / 2| ^ 2)))
      (𝓝[>] (0 : ℝ)) atTop)
    {wBar₀Pos wBar₀Neg : EuclideanSpace ℝ (Fin d)}
    (hw₀Pos_lim : Tendsto (fun ε ↦ (Real.sqrt (∑ i : Fin d,
        (Real.log |(u₀_fam ε i + v₀_fam ε i) / 2| ^ 2 +
          Real.log |(u₀_fam ε i - v₀_fam ε i) / 2| ^ 2)))⁻¹ •
        dlnAsymDualPos (u₀_fam ε) (v₀_fam ε))
      (𝓝[>] (0 : ℝ)) (𝓝 wBar₀Pos))
    (hw₀Neg_lim : Tendsto (fun ε ↦ (Real.sqrt (∑ i : Fin d,
        (Real.log |(u₀_fam ε i + v₀_fam ε i) / 2| ^ 2 +
          Real.log |(u₀_fam ε i - v₀_fam ε i) / 2| ^ 2)))⁻¹ •
        dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε))
      (𝓝[>] (0 : ℝ)) (𝓝 wBar₀Neg))
    (hwBar₀Pos_nonpos : wBar₀Pos ∈ nonposOrthant d)
    (hwBar₀Neg_nonpos : wBar₀Neg ∈ nonposOrthant d)
    (ha : ∃ a ∈ LinearMap.range M.toEuclideanLin,
      (∀ i, wBar₀Pos i + a i < 0) ∧ (∀ i, wBar₀Neg i - a i < 0)) :
    let μ : ℝ → ℝ := fun ε ↦ Real.sqrt (∑ i : Fin d,
      (Real.log |(u₀_fam ε i + v₀_fam ε i) / 2| ^ 2 +
        Real.log |(u₀_fam ε i - v₀_fam ε i) / 2| ^ 2))
    let x_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun ε t ↦ hadamardProd (v_fam ε t) (u_fam ε t)
    let wBar₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (wBar₀Pos - wBar₀Neg)
    let lam : EuclideanSpace ℝ (Fin d) := -(1 / 2 : ℝ) • (wBar₀Pos + wBar₀Neg)
    let activeSet : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) := fun w ↦
      {y : EuclideanSpace ℝ (Fin d) | ∀ i,
        (w i = lam i → 0 ≤ y i) ∧ (w i ∈ Set.Ioo (-lam i) (lam i) → y i = 0) ∧
          (w i = -lam i → y i ≤ 0)}
    (∀ i, 0 < lam i) ∧
    (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlow (weightedL1Potential lam) M.toEuclideanLin q wBar ∧
        ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0),
          LipschitzOnWith K' wBar' (Ici 0) →
          IsMirrorFlow (weightedL1Potential lam) M.toEuclideanLin q wBar' →
          wBar' 0 = wBar₀ → EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (weightedL1Potential lam) M.toEuclideanLin q wBar xBar →
      ∀ {S : ℝ}, 0 < S →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s)) 2
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * ‖gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s) -
              gradQuadLoss M.toEuclideanLin q (xBar s)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          MemLp (fun s ↦ quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s)) 1
            (weightedTimeMeasure S)) ∧
        MemLp (fun s ↦ quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S) ∧
        Tendsto (fun ε ↦ eLpNorm
            (fun s ↦ quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)) 1 (weightedTimeMeasure S))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..S,
            s * |quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s) -
              quadLoss M.toEuclideanLin q c (xBar s)|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
          xBar s ∈ argminSet (activeSet (wBar s)) (quadLoss M.toEuclideanLin q c) ∧
          (activeSet (wBar s)).Nonempty ∧
          BddBelow (quadLoss M.toEuclideanLin q c '' activeSet (wBar s)) ∧
          quadLoss M.toEuclideanLin q c (xBar s) =
            sInf (quadLoss M.toEuclideanLin q c '' activeSet (wBar s))) ∧
        (∀ {yBar : ℝ → EuclideanSpace ℝ (Fin d)} {ε_seq : ℕ → ℝ},
          Tendsto ε_seq atTop (𝓝[>] (0 : ℝ)) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            Tendsto (fun k ↦ rescaledPrimal μ x_fam (ε_seq k) s) atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            yBar s ∈ argminSet (activeSet (wBar s)) (quadLoss M.toEuclideanLin q c)) := by
  intro μ x_fam wBar₀ lam activeSet; let ML := liftedDLNMatrix M; let qL := dlnPair q (-q)
  let w0L := fun ε ↦
    dlnPair (dlnAsymDualPos (u₀_fam ε) (v₀_fam ε)) (dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε))
  let wL := fun ε t ↦
    dlnPair (dlnAsymDualPos (u_fam ε t) (v_fam ε t)) (dlnAsymDualNeg (u_fam ε t) (v_fam ε t))
  let xL := fun ε t ↦
    dlnPair (dlnAsymPos (u_fam ε t) (v_fam ε t)) (dlnAsymNeg (u_fam ε t) (v_fam ε t))
  let wb0L := dlnPair wBar₀Pos wBar₀Neg
  have hμ_val : ∀ ε, ‖w0L ε‖ = μ ε := fun ε ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_dlnPair, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]; rfl
  have hμ_eq : (fun ε ↦ ‖w0L ε‖) = μ := funext hμ_val
  have hflow_L : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (wL ε) (Ici 0)) ∧ wL ε 0 = w0L ε ∧
        IsMirrorFlowWithPrimal (dlnAsymLiftedPotential d) ML.toEuclideanLin qL (wL ε) (xL ε) := by
    filter_upwards [hinit_ne, hflow_fam] with ε hne ⟨hu0, hv0, hfl⟩
    obtain ⟨hLip, hmir⟩ :=
      lifted_mirrorFlow_of_isAsymmetricDLNFlow hM hq hfl (by rw [hu0, hv0]; exact hne)
    exact ⟨hLip, by simp [wL, w0L, hu0, hv0], hmir⟩
  have hwL_lim : Tendsto (fun ε ↦ ‖w0L ε‖⁻¹ • w0L ε) (𝓝[>] (0 : ℝ)) (𝓝 wb0L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun ε ↦ ‖‖w0L ε‖⁻¹ • w0L ε - wb0L‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have heq : (fun ε ↦ ‖‖w0L ε‖⁻¹ • w0L ε - wb0L‖ ^ 2) = fun ε ↦
          ‖(μ ε)⁻¹ • dlnAsymDualPos (u₀_fam ε) (v₀_fam ε) - wBar₀Pos‖ ^ 2 +
            ‖(μ ε)⁻¹ • dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε) - wBar₀Neg‖ ^ 2 := by
        ext ε; simp_rw [hμ_val]
        rw [show (μ ε)⁻¹ • w0L ε - wb0L =
          dlnPair ((μ ε)⁻¹ • dlnAsymDualPos (u₀_fam ε) (v₀_fam ε) - wBar₀Pos)
            ((μ ε)⁻¹ • dlnAsymDualNeg (u₀_fam ε) (v₀_fam ε) - wBar₀Neg) from by
          rw [← dlnPair_smul, ← dlnPair_sub], norm_sq_dlnPair]
      rw [heq]; simpa [μ] using ((tendsto_iff_norm_sub_tendsto_zero.1 hw₀Pos_lim).pow 2).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 hw₀Neg_lim).pow 2)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  obtain ⟨a, ha_range, haPos, haNeg⟩ := ha
  have hwb0L_mem : wb0L ∈ subdiffDom (supportFun (effDom (dlnAsymLiftedPotential d))) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom (dlnAsymLiftedPotential d)))) +
        ↑(Matrix.toEuclideanLin (liftedDLNMatrix M)).range) := by
    rw [effDom_dlnAsymLiftedPotential, subdiffDom_supportFun_nonnegOrthant,
      effDom_supportFun_nonnegOrthant, intrinsicInterior_nonposOrthant]
    refine ⟨by simp only [wb0L, mem_nonposOrthant_iff, Fin.forall_fin_add, dlnPair_castAdd,
        dlnPair_natAdd]; exact ⟨mem_nonposOrthant_iff.1 hwBar₀Pos_nonpos,
        mem_nonposOrthant_iff.1 hwBar₀Neg_nonpos⟩, ?_⟩
    obtain ⟨b, hb⟩ := ha_range
    refine ⟨dlnPair (wBar₀Pos + a) (wBar₀Neg - a), by
      simp only [mem_negOrthant_iff, Fin.forall_fin_add, dlnPair_castAdd, dlnPair_natAdd]
      exact ⟨haPos, haNeg⟩, ML.toEuclideanLin (dlnPair (-b) 0), LinearMap.mem_range_self _ _, ?_⟩
    dsimp only; rw [liftedDLNMatrix_toEuclideanLin, sub_zero, map_neg, hb, neg_neg]
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp [wb0L]
  have hmain := limiting_mirrorFlow_euclidean (isGammaZero_dlnAsymLiftedPotential d)
    (by rw [effDom_dlnAsymLiftedPotential]; exact isClosed_nonnegOrthant (d + d))
    (effDom_fenchelConj_dlnAsymLiftedPotential d) (liftedDLNMatrix_posSemidef hM)
    (by obtain ⟨b, hb⟩ := hq
        exact ⟨dlnPair 0 (-b), by rw [liftedDLNMatrix_toEuclideanLin, zero_sub, neg_neg, hb]⟩)
    c (hμ_eq.symm ▸ hμ) hflow_L hwL_lim hwb0L_mem
    (by rw [effDom_dlnAsymLiftedPotential]
        exact eventually_sub_mem_affineSpan_of_eq_top
          (by rw [effDom_supportFun_nonnegOrthant, affineSpan_nonposOrthant]) _ _ _)
  rw [effDom_dlnAsymLiftedPotential] at hmain
  obtain ⟨⟨wbL, KL, hLipL, hw0L, hfbarL, _⟩, hconvL⟩ := hmain
  rw [isMirrorFlow_def] at hfbarL; obtain ⟨xbL, hxbL⟩ := hfbarL
  obtain ⟨hlam, ⟨KT, hLipT⟩, hw0T, hlam_c, hfT⟩ :=
    lifted_limit_projects_to_weightedL1 ⟨a, ha_range, haPos, haNeg⟩ hLipL hw0L hxbL
  let wT := fun s ↦ (1 / 2 : ℝ) • (dlnLeft (wbL s) - dlnRight (wbL s))
  let xT := fun s ↦ dlnLeft (xbL s) - dlnRight (xbL s)
  have hgl1 := isGammaZero_weightedL1Potential hlam
  have hwb0_ri : wBar₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj (weightedL1Potential lam))) +
      ↑(Matrix.toEuclideanLin M).range := by
    rw [intrinsicInterior_effDom_fenchelConj_weightedL1Potential hlam]
    refine ⟨wBar₀ + a, fun i ↦ ?_, -a, (LinearMap.range M.toEuclideanLin).neg_mem ha_range,
      add_neg_cancel_right wBar₀ a⟩
    rw [abs_lt]; dsimp only [wBar₀, lam]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> linarith [haPos i, haNeg i]
  have hwb0_sd : wBar₀ ∈ subdiffDom (fenchelConj (weightedL1Potential lam)) := by
    rw [subdiffDom_fenchelConj_weightedL1Potential hlam]; intro i
    have hp := mem_nonposOrthant_iff.1 hwBar₀Pos_nonpos i; have hn :=
      mem_nonposOrthant_iff.1 hwBar₀Neg_nonpos i
    dsimp only [wBar₀, lam]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    rw [abs_le]; constructor <;> linarith
  refine ⟨hlam, ⟨wT, KT, hLipT, hw0T, (isMirrorFlow_def _ _ _ _).2 ⟨xT, hfT⟩,
    fun wBar' K' hLip' hflow' hw'0 ↦
      eqOn_of_lipschitz_isMirrorFlow hgl1 (isSymmPSD_toEuclideanLin hM)
      hq hwb0_ri hLip' hLipT hflow' ((isMirrorFlow_def _ _ _ _).2 ⟨xT, hfT⟩) hw'0 hw0T⟩, ?_⟩
  intro wBar xBar K_bar hLip_bar hwBar0 hxBar S hS
  let gR := fun ε s ↦ gradQuadLoss M.toEuclideanLin q (rescaledPrimal μ x_fam ε s)
  let gT := fun s ↦ gradQuadLoss M.toEuclideanLin q (xT s)
  let lR := fun ε s ↦ quadLoss M.toEuclideanLin q c (rescaledPrimal μ x_fam ε s)
  let lT := fun s ↦ quadLoss M.toEuclideanLin q c (xT s)
  let gLR := fun ε s ↦ gradQuadLoss ML.toEuclideanLin qL (rescaledPrimal μ xL ε s)
  let gLT := fun s ↦ gradQuadLoss ML.toEuclideanLin qL (xbL s)
  have hae_Icc := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc (0 : ℝ) S ⊆ Ici 0)
    (ae_eq_gradQuadLoss_and_quadLoss_of_primal_euclidean hgl1 hM hq c hwb0_ri hLip_bar hLipT
      hwBar0 hw0T hxBar hfT)
  have hw_ac : weightedTimeMeasure S ≪ volume.restrict (Icc 0 S) :=
    weightedTimeMeasure_def S ▸ withDensity_absolutelyContinuous (volume.restrict (Icc 0 S)) _
  have hae_g := hw_ac.ae_eq (hae_Icc.mono fun _ h ↦ h.1)
  have hae_l := hw_ac.ae_eq (hae_Icc.mono fun _ h ↦ h.2)
  obtain ⟨_, hg_fL, hg_bL, hg_dL, hg_iL, hl_fL, hl_bL, hl_dL, hl_iL, _, haccL⟩ :=
    hconvL hLipL hw0L hxbL hS
  let pL := dlnCombineCLM (d := d) 1 0
  have hpL (z) : pL z = dlnLeft z := by ext i; simp [pL, dlnCombineCLM]
  have hgx (ε s) : gR ε s = dlnLeft (gLR ε s) := by
    simp only [gR, gLR, rescaledPrimal_apply, xL, x_fam, qL, ML, gradQuadLoss_liftedDLNMatrix,
      dlnAsymPos_sub_dlnAsymNeg, dlnLeft_dlnPair]
  have hgt (s) : gT s = dlnLeft (gLT s) := by
    dsimp only [gT, gLT, xT, qL, ML]; conv_rhs =>
      rw [← dlnPair_dlnLeft_dlnRight (xbL s), gradQuadLoss_liftedDLNMatrix, dlnLeft_dlnPair]
  have hlx (ε s) : lR ε s = quadLoss ML.toEuclideanLin qL c (rescaledPrimal μ xL ε s) := by
    simp only [lR, rescaledPrimal_apply, xL, x_fam, qL, ML, quadLoss_liftedDLNMatrix,
      dlnAsymPos_sub_dlnAsymNeg]
  have hlt (s) : lT s = quadLoss ML.toEuclideanLin qL c (xbL s) := by
    dsimp only [lT, xT, qL, ML]
    conv_rhs => rw [← dlnPair_dlnLeft_dlnRight (xbL s), quadLoss_liftedDLNMatrix]
  have hdg (ε s) : gLR ε s - gLT s = dlnPair (gR ε s - gT s) (-(gR ε s - gT s)) := by
    have h1 : gLR ε s = dlnPair (gR ε s) (-gR ε s) := by
      simp only [gLR, gR, rescaledPrimal_apply, xL, x_fam, qL, ML, gradQuadLoss_liftedDLNMatrix,
        dlnAsymPos_sub_dlnAsymNeg]
    have h2 : gLT s = dlnPair (gT s) (-gT s) := by
      dsimp only [gLT, gT, xT, qL, ML]
      conv_lhs => rw [← dlnPair_dlnLeft_dlnRight (xbL s), gradQuadLoss_liftedDLNMatrix]
    rw [h1, h2, ← dlnPair_sub]; congr 1; ext i; simp; ring
  have hgf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (gR ε) 2 (weightedTimeMeasure S) :=
    (hμ_eq ▸ hg_fL).mono fun ε hmem ↦
      (show gR ε = ⇑pL ∘ gLR ε from funext fun s ↦ by rw [Function.comp_apply, hpL, hgx]) ▸
        pL.comp_memLp' hmem
  have hgb : MemLp (fun s ↦ gradQuadLoss M.toEuclideanLin q (xBar s)) 2 (weightedTimeMeasure S) :=
    ((show gT = ⇑pL ∘ gLT from funext fun s ↦ by rw [Function.comp_apply, hpL, hgt]) ▸
      pL.comp_memLp' hg_bL).ae_eq hae_g.symm
  refine ⟨hgf, hgb, ?_, ?_,
    (hμ_eq ▸ hl_fL).mono fun ε hmem ↦ hmem.ae_eq (Eventually.of_forall fun s ↦ (hlx ε s).symm),
    (hl_bL.ae_eq (Eventually.of_forall fun s ↦ (hlt s).symm)).ae_eq hae_l.symm, ?_, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hμ_eq ▸ hg_dL) (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hgf] with ε hε_mem
    rw [eLpNorm_congr_ae (hae_g.mono fun s hs ↦ by dsimp only at hs; rw [hs])]
    refine eLpNorm_mono ((hε_mem.sub (hgb.ae_eq hae_g)).aestronglyMeasurable) fun s ↦ ?_
    change ‖gR ε s - gT s‖ ≤ ‖gLR ε s - gLT s‖
    rw [← Real.sqrt_sq (norm_nonneg (gR ε s - gT s)),
      ← Real.sqrt_sq (norm_nonneg (gLR ε s - gLT s))]
    exact Real.sqrt_le_sqrt (by rw [hdg, norm_sq_dlnPair]; linarith [sq_nonneg ‖-(gR ε s - gT s)‖])
  · have hg_half := (hμ_eq ▸ hg_iL).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hg_half
    refine hg_half.congr fun ε ↦ ?_
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hS.le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_Icc] with s hs
    change (1 / 2 : ℝ) * (s * ‖gLR ε s - gLT s‖ ^ 2) = s * ‖gradQuadLoss M.toEuclideanLin q
      (rescaledPrimal μ x_fam ε s) - gradQuadLoss M.toEuclideanLin q (xBar s)‖ ^ 2
    rw [hs.1, hdg, norm_sq_dlnPair, norm_neg]; dsimp only [gR, gT, xT]; ring
  · refine (hμ_eq ▸ hl_dL).congr fun ε ↦ eLpNorm_congr_ae (hae_l.mono fun s hs ↦ ?_)
    dsimp only at hs ⊢; rw [← hlx, ← hlt]; dsimp only [lR, lT, xT]; rw [hs]
  · refine (hμ_eq ▸ hl_iL).congr fun ε ↦ intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hS.le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae_Icc] with s hs
    rw [← hlx, ← hlt]; dsimp only [lR, lT, xT]; rw [hs.2]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc (0 : ℝ) S ⊆
      Ici 0) (primal_argmin_of_mirrorFlow_euclidean hgl1 hM hq c ⟨hwb0_sd, hwb0_ri⟩
        hLip_bar hwBar0 hxBar)] with s ⟨hmin, ⟨hne, hbdd, hsinf⟩, _⟩
    have hw_abs : ∀ i, |wBar s i| ≤ lam i := by
      simpa only [subdiffDom_fenchelConj_weightedL1Potential hlam, Set.mem_ofPred_eq] using
        mem_subdiffDom_iff.2 hne
    rw [subdiff_fenchelConj_weightedL1Potential hlam hw_abs] at hmin hne hbdd hsinf
    exact ⟨hmin, hne, hbdd, hsinf⟩
  · intro yBar ε_seq hε_seq hpt_y
    let yL : ℝ → EuclideanSpace ℝ (Fin (d + d)) :=
      fun s ↦ dlnPair (posPartVec (yBar s)) (negPartVec (yBar s))
    have hpt_L : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
        Tendsto (fun k ↦ rescaledPrimal μ xL (ε_seq k) s) atTop (𝓝 (yL s)) := by
      filter_upwards [hpt_y, ae_restrict_mem measurableSet_Icc] with s hs_y hs_mem
      have hcl := fun i : Fin d ↦ tendsto_posPart_negPart_of_sub_of_mul_zero
        (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
        (by simpa only [Function.comp_def, rescaledPrimal_apply, x_fam,
          ← dlnAsymPos_sub_dlnAsymNeg, PiLp.sub_apply, dlnAsymPos_apply, dlnAsymNeg_apply]
          using ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto).comp hs_y)
        ((tendsto_dlnAsym_prod_zero hinit_ne hflow_fam hμ hw₀Pos_lim hw₀Neg_lim hlam i
          hs_mem.1).comp hε_seq)
      exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
        (tendsto_pi_nhds.2 (Fin.addCases
          (fun i ↦ by simpa only [rescaledPrimal_apply, xL, yL, dlnPair, Fin.addCases_left,
            posPartVec, dlnAsymPos_apply, μ, WithLp.ofLp_toLp] using (hcl i).1)
          (fun i ↦ by simpa only [rescaledPrimal_apply, xL, yL, dlnPair, Fin.addCases_right,
            negPartVec, dlnAsymNeg_apply, μ, WithLp.ofLp_toLp] using (hcl i).2)))
    filter_upwards [haccL hε_seq (hμ_eq.symm ▸ hpt_L), ae_restrict_mem measurableSet_Icc]
      with s hyL hs_mem
    rw [mem_argminSet_iff, supportFun_nonnegOrthant] at hyL; obtain ⟨hy_sub, hy_min⟩ := hyL
    have hwL_np : wbL s ∈ nonposOrthant (d + d) := by
      rw [← subdiffDom_indicatorFun_nonposOrthant, mem_subdiffDom_iff]; exact ⟨yL s, hy_sub⟩
    have hw_s := (eqOn_of_lipschitz_isMirrorFlow hgl1 (isSymmPSD_toEuclideanLin hM) hq hwb0_ri
      hLip_bar hLipT ((isMirrorFlow_def _ _ _ _).2 ⟨xBar, hxBar⟩)
      ((isMirrorFlow_def _ _ _ _).2 ⟨xT, hfT⟩) hwBar0 hw0T) hs_mem.1
    have hls := hlam_c s hs_mem.1
    have hw_abs := (dln_w_coord_bounds hwL_np hls hw_s.symm).2
    have hy_l1 := dln_subdiff_lifted_to_weightedL1 hlam hwL_np hls hw_s.symm hy_sub
    have hyBar_sub : dlnLeft (yL s) - dlnRight (yL s) = yBar s := by
      ext i; simp [yL, posPartVec, negPartVec]
    rw [subdiff_fenchelConj_weightedL1Potential hlam hw_abs, hyBar_sub] at hy_l1
    refine mem_argminSet_iff.2 ⟨hy_l1, fun y hy_act ↦ ?_⟩
    have hmin := hy_min (dlnPair (posPartVec y) (negPartVec y))
      (dln_weightedL1_to_subdiff_lifted hlam hwL_np hls hw_s.symm
        (by rwa [subdiff_fenchelConj_weightedL1Potential hlam hw_abs]))
    have hyBar_sub' : posPartVec (yBar s) - negPartVec (yBar s) = yBar s :=
      posPartVec_sub_negPartVec _
    simpa only [yL, qL, quadLoss_liftedDLNMatrix, hyBar_sub', posPartVec_sub_negPartVec] using hmin

/-- **Inverse scale space specialization for asymmetric diagonal linear networks:**
For `d > 0`, PSD `M`, `q ∈ range M`, `u₀^ε = (2ε) • 1`, `v₀^ε = 0`, `μ^ε = √(2d) log(1/ε)`,
`w̄₀ = 0`, `λ = (1 / √(2d)) • 1`, the global DLN trajectories converge to the inverse scale space
flow `w̄'(s) = -∇ℓ(x̄(s))`, `w̄(s) ∈ (1 / √(2d)) ∂‖·‖₁(x̄(s))`. -/
theorem asymmetricDLN_inverseScaleSpace_example {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ) :
    let u₀_fam : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ (2 * ε) • onesVec d
    let v₀_fam : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    let μ : ℝ → ℝ := fun ε ↦ Real.sqrt (2 * d) * Real.log (1 / ε)
    let lam : EuclideanSpace ℝ (Fin d) := (1 / Real.sqrt (2 * d)) • onesVec d
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      Real.sqrt (∑ i : Fin d,
        (Real.log |(u₀_fam ε i + v₀_fam ε i) / 2| ^ 2 +
          Real.log |(u₀_fam ε i - v₀_fam ε i) / 2| ^ 2)) = μ ε) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      weightedL1Potential lam x =
        (((1 / Real.sqrt (2 * d) : ℝ) : EReal) * weightedL1Potential (onesVec d) x) ∧
      subdiff (weightedL1Potential lam) x =
        (1 / Real.sqrt (2 * d)) • subdiff (weightedL1Potential (onesVec d)) x) ∧
    (∃ (u_fam v_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ ε : ℝ, u_fam ε 0 = u₀_fam ε ∧ v_fam ε 0 = v₀_fam ε ∧
        IsAsymmetricDLNFlow M q (u_fam ε) (v_fam ε)) ∧
      (∃ (wBar : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
        LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = 0 ∧
          IsMirrorFlow (weightedL1Potential lam) M.toEuclideanLin q wBar ∧
          ∀ (wBar' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0),
            LipschitzOnWith K' wBar' (Ici 0) →
            IsMirrorFlow (weightedL1Potential lam) M.toEuclideanLin q wBar' →
            wBar' 0 = 0 → EqOn wBar' wBar (Ici 0)) ∧
      ∀ {wBar xBar : ℝ → EuclideanSpace ℝ (Fin d)} {K_bar : ℝ≥0},
        LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = 0 →
        IsMirrorFlowWithPrimal (weightedL1Potential lam) M.toEuclideanLin q wBar xBar →
        ∀ {S : ℝ}, 0 < S →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
            DifferentiableAt ℝ wBar s ∧
            deriv wBar s = -gradQuadLoss M.toEuclideanLin q (xBar s) ∧
            wBar s ∈ (1 / Real.sqrt (2 * d)) • subdiff (weightedL1Potential (onesVec d)) (xBar s)) ∧
          Tendsto (fun ε ↦ eLpNorm
              (fun s ↦ gradQuadLoss M.toEuclideanLin q
                  (rescaledPrimal μ (fun ε t ↦ hadamardProd (v_fam ε t) (u_fam ε t)) ε s) -
                gradQuadLoss M.toEuclideanLin q (xBar s))
              2 (weightedTimeMeasure S))
            (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          Tendsto (fun ε ↦ eLpNorm
              (fun s ↦ quadLoss M.toEuclideanLin q c
                  (rescaledPrimal μ (fun ε t ↦ hadamardProd (v_fam ε t) (u_fam ε t)) ε s) -
                quadLoss M.toEuclideanLin q c (xBar s))
              1 (weightedTimeMeasure S))
            (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  intro u0 v0 μ lam
  let μ0 : ℝ → ℝ := fun ε ↦ Real.sqrt (∑ i : Fin d,
    (Real.log |(u0 ε i + v0 ε i) / 2| ^ 2 + Real.log |(u0 ε i - v0 ε i) / 2| ^ 2))
  have hsp : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  have hμ0 : ∀ {ε : ℝ}, 0 < ε → μ0 ε = Real.sqrt (2 * d) * |Real.log ε| := fun {ε} hε ↦ by
    have hc (i : Fin d) : Real.log |(u0 ε i + v0 ε i) / 2| ^ 2 +
        Real.log |(u0 ε i - v0 ε i) / 2| ^ 2 = 2 * Real.log ε ^ 2 := by
      simp only [u0, v0, PiLp.smul_apply, onesVec_apply, PiLp.zero_apply, smul_eq_mul,
        mul_one, add_zero, sub_zero, show (2 * ε) / 2 = ε by ring, abs_of_pos hε]; ring
    simp only [μ0, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * (2 * Real.log ε ^ 2) = (2 * d) * Real.log ε ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  have hμ_eq : ∀ {ε : ℝ}, 0 < ε → ε < 1 → μ0 ε = μ ε := fun {ε} hε0 hε1 ↦ by
    rw [hμ0 hε0, abs_of_neg (Real.log_neg hε0 hε1)]; simp [μ, one_div, Real.log_inv]
  have hpot : ∀ x : EuclideanSpace ℝ (Fin d),
      weightedL1Potential lam x =
        (((1 / Real.sqrt (2 * d) : ℝ) : EReal) * weightedL1Potential (onesVec d) x) ∧
      subdiff (weightedL1Potential lam) x =
        (1 / Real.sqrt (2 * d)) • subdiff (weightedL1Potential (onesVec d)) x := by
    have hf : weightedL1Potential lam =
        fun y ↦ (((1 / Real.sqrt (2 * d) : ℝ) : EReal) * weightedL1Potential (onesVec d) y) := by
      ext y; simp only [weightedL1Potential_apply, lam, PiLp.smul_apply, onesVec_apply,
        smul_eq_mul, mul_one, one_mul, ← EReal.coe_mul, Finset.mul_sum]
    exact fun x ↦ ⟨congrFun hf x, by rw [hf, subdiff_coe_mul (one_div_pos.2 hsp)]⟩
  choose u_fam v_fam hu0 hv0 hfl _ using fun ε : ℝ ↦ asymmetricDLN_existsUnique hM hq (u0 ε) (v0 ε)
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin d, u0 ε i ≠ v0 ε i ∧ u0 ε i ≠ -v0 ε i := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) i
    simp only [u0, v0, PiLp.smul_apply, onesVec_apply, PiLp.zero_apply, smul_eq_mul, mul_one,
      neg_zero]; exact ⟨by linarith, by linarith⟩
  have hμ_lim := ((tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
    hsp).congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hμ0 hε).symm)
  let wb0 : EuclideanSpace ℝ (Fin d) := -(1 / Real.sqrt (2 * d)) • onesVec d
  have hlim_sgn : ∀ {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}, (∀ ε, 0 < ε → ε < 1 → ∀ i, f (u0 ε) (v0 ε) i = Real.log ε) →
      Tendsto (fun ε ↦ (μ0 ε)⁻¹ • f (u0 ε) (v0 ε)) (𝓝[>] (0 : ℝ)) (𝓝 wb0) := by
    intro f hf; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    ext i; rw [hμ_eq hε.1 hε.2]; simp only [PiLp.smul_apply, smul_eq_mul]; rw [hf ε hε.1 hε.2 i]
    have hlp : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).2 hε.2)
    dsimp only [μ, wb0]; simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      show Real.log ε = -Real.log (1 / ε) by rw [one_div, Real.log_inv, neg_neg]]
    field_simp [hlp.ne', hsp.ne']
  have hlp := hlim_sgn (f := dlnAsymDualPos) fun ε hε0 _ i ↦ by
    simp [u0, v0, show (2 * ε) / 2 = ε by ring, abs_of_pos hε0]
  have hln := hlim_sgn (f := dlnAsymDualNeg) fun ε hε0 _ i ↦ by
    simp [u0, v0, show (2 * ε) / 2 = ε by ring, abs_of_pos hε0]
  have hwb0_np : wb0 ∈ nonposOrthant d := mem_nonposOrthant_iff.2 fun i ↦ by
    simp only [wb0, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    linarith [one_div_pos.2 hsp]
  have ha : ∃ a ∈ LinearMap.range M.toEuclideanLin,
      (∀ i, wb0 i + a i < 0) ∧ (∀ i, wb0 i - a i < 0) :=
    ⟨0, (LinearMap.range M.toEuclideanLin).zero_mem,
      fun _ ↦ by simpa [wb0] using one_div_pos.2 hsp,
      fun _ ↦ by simpa [wb0] using one_div_pos.2 hsp⟩
  have hthm := asymmetricDLN_limiting_mirrorFlow hM hq c hne
    (Eventually.of_forall fun ε ↦ ⟨hu0 ε, hv0 ε, hfl ε⟩) hμ_lim hlp hln hwb0_np hwb0_np ha
  have hw0_eq : (1 / 2 : ℝ) • (wb0 - wb0) = 0 := by simp
  have hlam_eq : -(1 / 2 : ℝ) • (wb0 + wb0) = lam := by ext i; simp [wb0, lam]; ring
  rw [hw0_eq, hlam_eq] at hthm
  refine ⟨fun {ε} h0 h1 ↦ hμ_eq h0 h1, hpot, u_fam, v_fam,
    fun ε ↦ ⟨hu0 ε, hv0 ε, hfl ε⟩, hthm.2.1, ?_⟩
  intro wBar xBar K_bar hLip hw0 hxBar S hS
  obtain ⟨_, _, hg_lim, _, _, _, hl_lim, _, _, _⟩ := hthm.2.2 hLip hw0 hxBar hS
  have heq_x : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rescaledPrimal μ0 (fun ε t ↦ hadamardProd (v_fam ε t) (u_fam ε t)) ε =
        rescaledPrimal μ (fun ε t ↦ hadamardProd (v_fam ε t) (u_fam ε t)) ε := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    ext s i; simp [rescaledPrimal_apply, hμ_eq hε.1 hε.2]
  have hae_iss : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)),
      DifferentiableAt ℝ wBar s ∧
      deriv wBar s = -gradQuadLoss M.toEuclideanLin q (xBar s) ∧
      wBar s ∈ (1 / Real.sqrt (2 * d)) • subdiff (weightedL1Potential (onesVec d)) (xBar s) := by
    rw [isMirrorFlowWithPrimal_def] at hxBar
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hxBar] with s hs
    exact ⟨hs.1, hs.2.1, (hpot (xBar s)).2 ▸ hs.2.2⟩
  refine ⟨hae_iss,
    hg_lim.congr' (heq_x.mono fun ε h ↦ congrArg (fun f ↦ eLpNorm (fun s ↦
      gradQuadLoss M.toEuclideanLin q (f s) - gradQuadLoss M.toEuclideanLin q (xBar s)) 2
        (weightedTimeMeasure S)) h),
    hl_lim.congr' (heq_x.mono fun ε h ↦ congrArg (fun f ↦ eLpNorm (fun s ↦
      quadLoss M.toEuclideanLin q c (f s) - quadLoss M.toEuclideanLin q c (xBar s)) 1
        (weightedTimeMeasure S)) h)⟩

end LimitingTheoremAndISS

end Papers.arxiv_2606_23198
end
end
