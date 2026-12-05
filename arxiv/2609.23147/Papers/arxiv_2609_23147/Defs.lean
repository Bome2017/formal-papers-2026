module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import PaperLib.Probability.GenericChaining.GaussianChaos

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Matrix-Family and Euclidean Gaussian Width Parameters

Formalizes the foundational Euclidean set-geometry quantities and matrix-family Gaussian supremum
functionals under standard Lean axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`).

## Main declarations

- **Euclidean set geometry**:
  - `Papers.arxiv_2609_23147.setGaussianWidth`: Gaussian width
    `w(T) = 𝔼_h[sup_{x ∈ T} ⟪h, x⟫]` on subsets `T ⊆ ℝ^d`, agreeing on finite sets with
    `ProbabilityTheory.gaussianWidthFinset` (`setGaussianWidth_coe_finset`).
  - `Papers.arxiv_2609_23147.euclideanRadius`: Euclidean radius `rad(T) = sup_{x ∈ T} ‖x‖₂`,
    with `diam_le_two_mul_euclideanRadius`, `diam_le_sqrt_two_pi_mul_setGaussianWidth`,
    `setGaussianWidth_eq_abs_of_symm`, and
    `sqrt_two_div_pi_mul_euclideanRadius_le_setGaussianWidth`.
- **Matrix-family Gaussian functionals** (reusing `ProbabilityTheory.matrixFrobRadius` for `H` and
  `ProbabilityTheory.matrixOpRadius` for `D`):
  - `Papers.arxiv_2609_23147.matrixGaussianWidth`: `W = 𝔼_g[sup_{A ∈ 𝒜} ‖Aᵀ g‖₂]`, together
    with the ellipsoid-union Gaussian width identity
    `matrixGaussianWidth_eq_setGaussianWidth_iUnion_ellipsoid`.
  - `Papers.arxiv_2609_23147.decoupledChaosSup`: `S = 𝔼_{g, h}[sup_{A ∈ 𝒜} |⟪g, A h⟫|]`.
  - `Papers.arxiv_2609_23147.fixedInputWidth`:
    `B = sup_{‖x‖₂ ≤ 1} 𝔼_g[sup_{A ∈ 𝒜} |⟪g, A x⟫|]`, together with scaling
    `integral_sSup_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm` and the operator-radius
    lower bound `sqrt_two_div_pi_mul_matrixOpRadius_le_fixedInputWidth`.
  - `Papers.arxiv_2609_23147.correlatedQuadSup`: `Q = 𝔼_{g, z}[sup_{A ∈ 𝒜} |⟪z, A Aᵀ g⟫|]`.

## Source correspondence

- `arXiv:2609.23147`, Section 1 (`\label{eq:WS}`, `\label{eq:BHD}` and ellipsoid-union width
  identification): `matrixGaussianWidth`, `decoupledChaosSup`, `fixedInputWidth`,
  `matrixGaussianWidth_eq_setGaussianWidth_iUnion_ellipsoid`.
- `arXiv:2609.23147`, Section 2 (`\label{lem:chain}` setup): `setGaussianWidth`,
  `euclideanRadius`, `setGaussianWidth_eq_abs_of_symm`, `diam_le_two_mul_euclideanRadius`.
- `arXiv:2609.23147`, Section 3: `correlatedQuadSup`.
- `arXiv:2609.23147`, Appendix A:
  `sqrt_two_div_pi_mul_euclideanRadius_le_setGaussianWidth`,
  `sqrt_two_div_pi_mul_matrixOpRadius_le_fixedInputWidth`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_23147

/-! ### Private Gaussian, Supremum, and Matrix Operator-Norm Helpers -/

private lemma integrable_inner_stdGaussian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun g ↦ ⟪g, x⟫) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ((TauCeti.Probability.memLp_inner_stdGaussian x 1 (by simp)).integrable le_rfl).congr
    (ae_of_all _ fun g ↦ by dsimp only; exact real_inner_comm g x)

private lemma integral_inner_stdGaussian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∫ g, ⟪g, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
  have h0 : ∫ g, ⟪x, g⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
    simpa [innerSL_apply_apply] using integral_strongDual_stdGaussian (innerSL ℝ x)
  exact (integral_congr_ae (ae_of_all _ fun g ↦ real_inner_comm x g)).trans h0

private lemma integral_abs_inner_stdGaussian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∫ g, |⟪g, x⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = Real.sqrt (2 / Real.pi) * ‖x‖ := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ x
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map L = gaussianReal 0 (‖x‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
    congr 1; ext; simp [NNReal.coe_pow]
  have h1 := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    L.continuous.measurable.aemeasurable (f := fun r : ℝ ↦ |r|) continuous_abs.aestronglyMeasurable
  rw [hmap, TauCeti.Probability.integral_abs_gaussianReal] at h1
  have hcongr : (∫ g, |⟪g, x⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ g, |L g| ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; simp [L, real_inner_comm x g])
  rw [hcongr, ← h1]
  simp only [NNReal.coe_pow, coe_nnNorm, mul_div_assoc, Real.sqrt_mul zero_le_two,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div zero_le_two]
  ring

private lemma integrable_norm_stdGaussian (n : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin n))) 1 (by simp)).integrable
    le_rfl).norm

private lemma gaussianWidthFinset_pair {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWidthFinset ({x, y} : Finset (EuclideanSpace ℝ (Fin d))) =
      dist x y / Real.sqrt (2 * Real.pi) := by
  classical
  have hne : ({x, y} : Finset (EuclideanSpace ℝ (Fin d))).Nonempty := ⟨x, by simp⟩
  rw [gaussianWidthFinset_of_nonempty hne]
  have hfun : (fun g : EuclideanSpace ℝ (Fin d) ↦ ({x, y} : Finset _).sup' hne (fun t ↦ ⟪t, g⟫)) =
      fun g ↦ (⟪g, x⟫ + ⟪g, y⟫ + |⟪g, x - y⟫|) / 2 := funext fun g ↦ by
    rw [show ({x, y} : Finset (EuclideanSpace ℝ (Fin d))).sup' hne (fun t ↦ ⟪t, g⟫) =
        max ⟪g, x⟫ ⟪g, y⟫ by simp [Finset.sup'_insert, real_inner_comm], inner_sub_right]
    rcases le_total ⟪g, x⟫ ⟪g, y⟫ with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum : Integrable (fun g ↦ ⟪g, x⟫ + ⟪g, y⟫) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_inner_stdGaussian x).add (integrable_inner_stdGaussian y)
  rw [hfun, integral_div, integral_add hsum (integrable_inner_stdGaussian (x - y)).abs,
    integral_add (integrable_inner_stdGaussian x) (integrable_inner_stdGaussian y),
    integral_inner_stdGaussian, integral_inner_stdGaussian, zero_add, zero_add,
    integral_abs_inner_stdGaussian, dist_eq_norm, Real.sqrt_div zero_le_two,
    Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt zero_le_two]
  ring

private lemma csSup_image_le_of_forall {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} {b : ℝ} (hf : ∀ a ∈ S, f a ≤ b) : sSup (f '' S) ≤ b :=
  csSup_le (hS.image f) fun _ hy ↦ by obtain ⟨a, ha, rfl⟩ := hy; exact hf a ha

private lemma sSup_image_nonneg {α : Type*} (S : Set α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ sSup (f '' S) :=
  Real.sSup_nonneg fun _ hy ↦ by obtain ⟨a, _, rfl⟩ := hy; exact hf a

private lemma sSup_image_le_of_nonneg {α : Type*} {S : Set α} {f : α → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ a ∈ S, f a ≤ b) : sSup (f '' S) ≤ b := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hb
  · exact csSup_image_le_of_forall hS hf

private lemma sSup_image_mono_of_nonneg {α : Type*} {S₁ S₂ : Set α} {f : α → ℝ}
    (hnn : ∀ a, 0 ≤ f a) (hsub : S₁ ⊆ S₂) (hbdd : BddAbove (f '' S₂)) :
    sSup (f '' S₁) ≤ sSup (f '' S₂) :=
  sSup_image_le_of_nonneg (sSup_image_nonneg S₂ hnn)
    fun a ha ↦ le_csSup hbdd ⟨a, hsub ha, rfl⟩

private lemma mul_sSup_image_of_nonneg {α : Type*} {S : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hbdd : BddAbove (f '' S)) :
    c * sSup (f '' S) = sSup ((fun a ↦ c * f a) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    exact (csSup_singleton (0 : ℝ)).symm.trans (congrArg sSup (Set.Nonempty.image_const hS 0).symm)
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_c : BddAbove ((fun a ↦ c * f a) '' S) := ⟨c * B, by
    rintro _ ⟨a, ha, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ⟨a, ha, rfl⟩) hc⟩
  refine le_antisymm ?_ ?_
  · rw [← le_div_iff₀' hc_pos]
    refine csSup_image_le_of_forall hS fun a ha ↦ (le_div_iff₀' hc_pos).mpr ?_
    exact le_csSup hbdd_c ⟨a, ha, rfl⟩
  · exact csSup_image_le_of_forall hS fun a ha ↦
      mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨a, ha, rfl⟩) hc

private lemma continuous_sSup_of_le {α X : Type*} [TopologicalSpace X] (S : Set α)
    (f : α → X → ℝ) (M : X → X → ℝ)
    (hbdd : ∀ x, BddAbove ((fun a ↦ f a x) '' S))
    (hM0 : ∀ x, M x x = 0) (hMc : ∀ x, Continuous (M x))
    (hle : ∀ a ∈ S, ∀ x y, |f a x - f a y| ≤ M x y) :
    Continuous (fun x ↦ sSup ((fun a ↦ f a x) '' S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using continuous_const
  have hdiff : ∀ x y, |sSup ((fun a ↦ f a y) '' S) - sSup ((fun a ↦ f a x) '' S)| ≤ M x y :=
    fun x y ↦ abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr <| csSup_image_le_of_forall hS fun a ha ↦ by
        linarith [(abs_sub_comm (f a x) (f a y) ▸ le_abs_self (f a y - f a x)).trans
          (hle a ha x y), le_csSup (hbdd x) ⟨a, ha, rfl⟩],
       sub_le_iff_le_add'.mpr <| csSup_image_le_of_forall hS fun a ha ↦ by
        linarith [(le_abs_self (f a x - f a y)).trans (hle a ha x y),
          le_csSup (hbdd y) ⟨a, ha, rfl⟩]⟩
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (M x) (𝓝 x) (𝓝 0) := hM0 x ▸ (hMc x).continuousAt
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun y ↦ (Real.norm_eq_abs _).trans_le (hdiff x y)) hlim

private lemma norm_toEuclideanLin_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin d)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x
  rwa [← Matrix.l2_opNorm_def] at h

private lemma l2_opNorm_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

private lemma norm_transpose_toEuclideanLin_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) : ‖Aᵀ.toEuclideanLin g‖ ≤ ‖A‖ * ‖g‖ :=
  (norm_toEuclideanLin_le Aᵀ g).trans_eq (by rw [l2_opNorm_transpose])

private lemma norm_mul_transpose_toEuclideanLin_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) : ‖(A * Aᵀ).toEuclideanLin g‖ ≤ ‖A‖ ^ 2 * ‖g‖ :=
  (norm_toEuclideanLin_le (A * Aᵀ) g).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul A Aᵀ).trans_eq (by rw [l2_opNorm_transpose, sq])) (norm_nonneg g)

private lemma inner_toEuclideanLin_eq_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪g, A.toEuclideanLin x⟫ = ⟪Aᵀ.toEuclideanLin g, x⟫ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### 1. Euclidean Set Geometry -/

/-- Gaussian width `w(T) = 𝔼_h[sup_{x ∈ T} ⟪h, x⟫]` of a subset `T ⊆ ℝ^d`. -/
def setGaussianWidth {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ h, sSup ((fun x ↦ ⟪h, x⟫) '' T) ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem setGaussianWidth_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    setGaussianWidth T =
      ∫ h, sSup ((fun x ↦ ⟪h, x⟫) '' T) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by rfl

/-- Euclidean radius `rad(T) = sup_{x ∈ T} ‖x‖₂` of a subset `T ⊆ ℝ^d`. -/
def euclideanRadius {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun x ↦ ‖x‖) '' T)

theorem euclideanRadius_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanRadius T = sSup ((fun x ↦ ‖x‖) '' T) := by rfl

@[simp] theorem setGaussianWidth_empty {d : ℕ} :
    setGaussianWidth (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [setGaussianWidth_def]

@[simp] theorem euclideanRadius_empty {d : ℕ} :
    euclideanRadius (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [euclideanRadius_def]

@[simp] theorem setGaussianWidth_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    setGaussianWidth ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [setGaussianWidth_def, integral_inner_stdGaussian]

@[simp] theorem euclideanRadius_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanRadius ({x} : Set (EuclideanSpace ℝ (Fin d))) = ‖x‖ := by
  simp [euclideanRadius_def]

/-- Agreement of `setGaussianWidth` on finite subsets of `ℝ^d` with
`ProbabilityTheory.gaussianWidthFinset`. -/
theorem setGaussianWidth_coe_finset {d : ℕ} (T : Finset (EuclideanSpace ℝ (Fin d))) :
    setGaussianWidth (T : Set (EuclideanSpace ℝ (Fin d))) =
      ProbabilityTheory.gaussianWidthFinset T := by
  by_cases hT : T.Nonempty
  · rw [setGaussianWidth_def, ProbabilityTheory.gaussianWidthFinset_of_nonempty hT]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    dsimp only
    rw [← Finset.sup'_eq_csSup_image T hT (fun x ↦ ⟪h, x⟫)]
    exact Finset.sup'_congr hT rfl fun x _ ↦ real_inner_comm x h
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    simp

/-- Evaluation of `euclideanRadius` on a nonempty `Finset` via `Finset.sup'`. -/
theorem euclideanRadius_coe_finset_of_nonempty {d : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) :
    euclideanRadius (T : Set (EuclideanSpace ℝ (Fin d))) = T.sup' hT (fun x ↦ ‖x‖) := by
  rw [euclideanRadius_def, ← Finset.sup'_eq_csSup_image]

/-- Boundedness above of norms on a bounded subset `T ⊆ ℝ^d`. -/
theorem bddAbove_norm_image_of_isBounded {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) : BddAbove ((fun x ↦ ‖x‖) '' T) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using hR hx

/-- Nonnegativity of the Euclidean radius `rad(T)`. -/
theorem euclideanRadius_nonneg {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ euclideanRadius T :=
  sSup_image_nonneg T norm_nonneg

/-- Every point of a bounded set `T ⊆ ℝ^d` has norm at most `euclideanRadius T`. -/
theorem norm_le_euclideanRadius {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T) :
    ‖x‖ ≤ euclideanRadius T :=
  le_csSup (bddAbove_norm_image_of_isBounded hbdd) ⟨x, hx, rfl⟩

/-- Subset monotonicity of `euclideanRadius` for bounded supersets. -/
theorem euclideanRadius_mono {d : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : T₁ ⊆ T₂) (hbdd : Bornology.IsBounded T₂) :
    euclideanRadius T₁ ≤ euclideanRadius T₂ :=
  sSup_image_mono_of_nonneg norm_nonneg hsub (bddAbove_norm_image_of_isBounded hbdd)

/-- Boundedness above of `{⟪h, x⟫ : x ∈ T}` for bounded `T ⊆ ℝ^d`. -/
theorem bddAbove_inner_image_of_isBounded {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) (h : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun x ↦ ⟪h, x⟫) '' T) := by
  refine ⟨euclideanRadius T * ‖h‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (real_inner_le_norm h x).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx) (norm_nonneg h)

/-- Boundedness above of `{|⟪h, x⟫| : x ∈ T}` for bounded `T ⊆ ℝ^d`. -/
theorem bddAbove_abs_inner_image_of_isBounded {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) (h : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun x ↦ |⟪h, x⟫|) '' T) := by
  refine ⟨euclideanRadius T * ‖h‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (abs_real_inner_le_norm h x).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx) (norm_nonneg h)

/-- Gaussian integrability of `h ↦ sup_{x ∈ T} ⟪h, x⟫` for bounded `T ⊆ ℝ^d`. -/
theorem integrable_sSup_inner_stdGaussian {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) :
    Integrable (fun h ↦ sSup ((fun x ↦ ⟪h, x⟫) '' T))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hcont : Continuous (fun h ↦ sSup ((fun x ↦ ⟪h, x⟫) '' T)) :=
    continuous_sSup_of_le T (fun x h ↦ ⟪h, x⟫) (fun h₁ h₂ ↦ euclideanRadius T * ‖h₁ - h₂‖)
      (bddAbove_inner_image_of_isBounded hbdd) (fun _ ↦ by simp)
      (fun _ ↦ continuous_const.mul (continuous_const.sub continuous_id).norm)
      fun x hx h₁ h₂ ↦ by
        rw [← inner_sub_left]
        refine (abs_real_inner_le_norm (h₁ - h₂) x).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx) (norm_nonneg _)
  refine ((integrable_norm_stdGaussian d).const_mul (euclideanRadius T)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, csSup_image_le_of_forall ⟨x₀, hx₀⟩ fun x hx ↦
    (real_inner_le_norm h x).trans <| by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx) (norm_nonneg h)⟩
  have hlo : -(euclideanRadius T * ‖h‖) ≤ ⟪h, x₀⟫ := by
    have habs : |⟪h, x₀⟫| ≤ euclideanRadius T * ‖h‖ := (abs_real_inner_le_norm h x₀).trans <| by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx₀) (norm_nonneg h)
    linarith [neg_abs_le ⟪h, x₀⟫]
  exact hlo.trans (le_csSup (bddAbove_inner_image_of_isBounded hbdd h) ⟨x₀, hx₀, rfl⟩)

/-- Gaussian integrability of `h ↦ sup_{x ∈ T} |⟪h, x⟫|` for bounded `T ⊆ ℝ^d`. -/
theorem integrable_sSup_abs_inner_stdGaussian {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) :
    Integrable (fun h ↦ sSup ((fun x ↦ |⟪h, x⟫|) '' T))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (fun h ↦ sSup ((fun x ↦ |⟪h, x⟫|) '' T)) :=
    continuous_sSup_of_le T (fun x h ↦ |⟪h, x⟫|) (fun h₁ h₂ ↦ euclideanRadius T * ‖h₁ - h₂‖)
      (bddAbove_abs_inner_image_of_isBounded hbdd) (fun _ ↦ by simp)
      (fun _ ↦ continuous_const.mul (continuous_const.sub continuous_id).norm)
      fun x hx h₁ h₂ ↦ ((abs_abs_sub_abs_le _ _).trans_eq (by rw [← inner_sub_left])).trans <|
        (abs_real_inner_le_norm (h₁ - h₂) x).trans <| by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx) (norm_nonneg _)
  refine ((integrable_norm_stdGaussian d).const_mul (euclideanRadius T)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_of_nonneg (sSup_image_nonneg T fun _ ↦ abs_nonneg _)]
  exact sSup_image_le_of_nonneg (mul_nonneg (euclideanRadius_nonneg T) (norm_nonneg h))
    fun x hx ↦ (abs_real_inner_le_norm h x).trans <| by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_euclideanRadius hbdd hx) (norm_nonneg h)

/-- For a nonempty bounded centrally symmetric set `T ⊆ ℝ^d`, the supremum defining
`setGaussianWidth T` can equivalently be taken with an absolute value. -/
theorem setGaussianWidth_eq_abs_of_symm {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) (hbdd : Bornology.IsBounded T) (hsym : ∀ x ∈ T, -x ∈ T) :
    setGaussianWidth T =
      ∫ h, sSup ((fun x ↦ |⟪h, x⟫|) '' T) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [setGaussianWidth_def]
  refine integral_congr_ae (ae_of_all _ fun h ↦ le_antisymm ?_ ?_)
  · exact csSup_image_le_of_forall hT fun x hx ↦ (le_abs_self _).trans
      (le_csSup (bddAbove_abs_inner_image_of_isBounded hbdd h) ⟨x, hx, rfl⟩)
  · refine csSup_image_le_of_forall hT fun x hx ↦ ?_
    rcases le_total 0 ⟪h, x⟫ with h0 | h0
    · rw [abs_of_nonneg h0]
      exact le_csSup (bddAbove_inner_image_of_isBounded hbdd h) ⟨x, hx, rfl⟩
    · rw [abs_of_nonpos h0, ← inner_neg_right]
      exact le_csSup (bddAbove_inner_image_of_isBounded hbdd h) ⟨-x, hsym x hx, rfl⟩

/-- Finite-set specialization of `setGaussianWidth_eq_abs_of_symm` for symmetric `Finset`s. -/
theorem gaussianWidthFinset_eq_abs_of_symm {d : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) (hsym : ∀ x ∈ T, -x ∈ T) :
    ProbabilityTheory.gaussianWidthFinset T =
      ∫ h, T.sup' hT (fun x ↦ |⟪h, x⟫|) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [← setGaussianWidth_coe_finset, setGaussianWidth_eq_abs_of_symm hT T.finite_toSet.isBounded
    (fun x hx ↦ Finset.mem_coe.mpr (hsym x (Finset.mem_coe.mp hx)))]
  exact integral_congr_ae (ae_of_all _ fun h ↦ by
    dsimp only; exact (Finset.sup'_eq_csSup_image T hT (fun x ↦ |⟪h, x⟫|)).symm)

/-- Pointwise nonnegativity of `setGaussianWidth T` whenever `0 ∈ T`. -/
theorem setGaussianWidth_nonneg_of_zero_mem {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T) : 0 ≤ setGaussianWidth T := by
  rw [setGaussianWidth_def]
  refine integral_nonneg fun h ↦ ?_
  change 0 ≤ sSup ((fun x ↦ ⟪h, x⟫) '' T)
  by_cases hbdd : BddAbove ((fun x ↦ ⟪h, x⟫) '' T)
  · simpa using le_csSup hbdd ⟨0, h0, rfl⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity of `setGaussianWidth T` for every bounded set `T ⊆ ℝ^d`. -/
theorem setGaussianWidth_nonneg {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) : 0 ≤ setGaussianWidth T := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rw [setGaussianWidth_def, ← integral_inner_stdGaussian x₀]
  exact integral_mono (integrable_inner_stdGaussian x₀) (integrable_sSup_inner_stdGaussian hbdd)
    fun h ↦ le_csSup (bddAbove_inner_image_of_isBounded hbdd h) ⟨x₀, hx₀, rfl⟩

/-- Subset monotonicity of `setGaussianWidth` for nonempty subsets of a bounded set. -/
theorem setGaussianWidth_mono {d : ℕ} {T₁ T₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hT₁ : T₁.Nonempty) (hsub : T₁ ⊆ T₂) (hbdd : Bornology.IsBounded T₂) :
    setGaussianWidth T₁ ≤ setGaussianWidth T₂ := by
  rw [setGaussianWidth_def, setGaussianWidth_def]
  exact integral_mono (integrable_sSup_inner_stdGaussian (hbdd.subset hsub))
    (integrable_sSup_inner_stdGaussian hbdd) fun h ↦
      csSup_le_csSup (bddAbove_inner_image_of_isBounded hbdd h) (hT₁.image _) (Set.image_mono hsub)

/-- Triangle-inequality bound `diam(T) ≤ 2 rad(T)` for bounded `T ⊆ ℝ^d`. -/
theorem diam_le_two_mul_euclideanRadius {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) :
    Metric.diam T ≤ 2 * euclideanRadius T :=
  Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two (euclideanRadius_nonneg T))
    fun x hx y hy ↦ by
      rw [dist_eq_norm]
      linarith [norm_sub_le x y, norm_le_euclideanRadius hbdd hx, norm_le_euclideanRadius hbdd hy]

/-- Two-point comparison `diam(T) ≤ √(2 π) w(T)` for bounded `T ⊆ ℝ^d`. -/
theorem diam_le_sqrt_two_pi_mul_setGaussianWidth {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded T) :
    Metric.diam T ≤ Real.sqrt (2 * Real.pi) * setGaussianWidth T := by
  classical
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (Real.sqrt_nonneg _) (setGaussianWidth_nonneg hbdd)) fun x hx y hy ↦ ?_
  let P : Finset (EuclideanSpace ℝ (Fin d)) := {x, y}
  have hPsub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
    · exact hx
    · rwa [Finset.mem_singleton.mp hz]
  have hle : dist x y / Real.sqrt (2 * Real.pi) ≤ setGaussianWidth T := by
    rw [← gaussianWidthFinset_pair x y, ← setGaussianWidth_coe_finset]
    exact setGaussianWidth_mono ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x {y})⟩ hPsub hbdd
  exact (div_le_iff₀' (Real.sqrt_pos.mpr (by positivity))).mp hle

/-- Symmetric two-point lower bound `√(2 / π) rad(T) ≤ w(T)` for bounded centrally symmetric
`T ⊆ ℝ^d`. -/
theorem sqrt_two_div_pi_mul_euclideanRadius_le_setGaussianWidth {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded T)
    (hsym : ∀ x ∈ T, -x ∈ T) :
    Real.sqrt (2 / Real.pi) * euclideanRadius T ≤ setGaussianWidth T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hc : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← le_div_iff₀' hc, euclideanRadius_def]
  refine csSup_image_le_of_forall hT fun x hx ↦ (le_div_iff₀' hc).mpr ?_
  have hd : dist x (-x) ≤ Real.sqrt (2 * Real.pi) * setGaussianWidth T :=
    (Metric.dist_le_diam_of_mem hbdd hx (hsym x hx)).trans
      (diam_le_sqrt_two_pi_mul_setGaussianWidth hbdd)
  have hdist : dist x (-x) = 2 * ‖x‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two]
  rw [hdist, Real.sqrt_mul zero_le_two] at hd
  have halg : Real.sqrt (2 / Real.pi) * ‖x‖ =
      (2 * ‖x‖) / (Real.sqrt 2 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div zero_le_two]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [halg]
  exact (div_le_iff₀' (by positivity)).mpr hd

/-! ### 2. Matrix-Family Gaussian Functionals -/

/-- Matrix-family Gaussian width `W(𝒜) = 𝔼_g[sup_{A ∈ 𝒜} ‖Aᵀ g‖₂]` for `𝒜 ⊆ ℝ^{m × d}`. -/
def matrixGaussianWidth {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) : ℝ :=
  ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' 𝒜)
    ∂stdGaussian (EuclideanSpace ℝ (Fin m))

theorem matrixGaussianWidth_def {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    matrixGaussianWidth 𝒜 =
      ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' 𝒜)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by rfl

/-- Decoupled bilinear Gaussian chaos supremum `S(𝒜) = 𝔼_{g, h}[sup_{A ∈ 𝒜} |⟪g, A h⟫|]`. -/
def decoupledChaosSup {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) : ℝ :=
  ∫ gh, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|) '' 𝒜)
    ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))

theorem decoupledChaosSup_def {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    decoupledChaosSup 𝒜 =
      ∫ gh, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|) '' 𝒜)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- Maximal fixed-input Gaussian width `B(𝒜) = sup_{‖x‖₂ ≤ 1} 𝔼_g[sup_{A ∈ 𝒜} |⟪g, A x⟫|]`. -/
def fixedInputWidth {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
    ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) '' 𝒜)
      ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem fixedInputWidth_def {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    fixedInputWidth 𝒜 =
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) '' 𝒜)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by rfl

/-- Correlated quadratic Gaussian supremum `Q(𝒜) = 𝔼_{g, z}[sup_{A ∈ 𝒜} |⟪z, A Aᵀ g⟫|]`. -/
def correlatedQuadSup {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) : ℝ :=
  ∫ gz, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|) '' 𝒜)
    ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))

theorem correlatedQuadSup_def {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    correlatedQuadSup 𝒜 =
      ∫ gz, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
        |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|) '' 𝒜)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by rfl

@[simp] theorem matrixGaussianWidth_empty {m d : ℕ} :
    matrixGaussianWidth (∅ : Set (Matrix (Fin m) (Fin d) ℝ)) = 0 := by
  simp [matrixGaussianWidth_def]

@[simp] theorem decoupledChaosSup_empty {m d : ℕ} :
    decoupledChaosSup (∅ : Set (Matrix (Fin m) (Fin d) ℝ)) = 0 := by
  simp [decoupledChaosSup_def]

@[simp] theorem fixedInputWidth_empty {m d : ℕ} :
    fixedInputWidth (∅ : Set (Matrix (Fin m) (Fin d) ℝ)) = 0 := by
  rw [fixedInputWidth_def]
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  simp [Set.Nonempty.image_const hne]

@[simp] theorem correlatedQuadSup_empty {m d : ℕ} :
    correlatedQuadSup (∅ : Set (Matrix (Fin m) (Fin d) ℝ)) = 0 := by
  simp [correlatedQuadSup_def]

/-- Nonnegativity of `matrixGaussianWidth`. -/
theorem matrixGaussianWidth_nonneg {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    0 ≤ matrixGaussianWidth 𝒜 :=
  integral_nonneg fun _ ↦ sSup_image_nonneg 𝒜 fun _ ↦ norm_nonneg _

/-- Nonnegativity of `decoupledChaosSup`. -/
theorem decoupledChaosSup_nonneg {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    0 ≤ decoupledChaosSup 𝒜 :=
  integral_nonneg fun _ ↦ sSup_image_nonneg 𝒜 fun _ ↦ abs_nonneg _

/-- Nonnegativity of `fixedInputWidth`. -/
theorem fixedInputWidth_nonneg {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    0 ≤ fixedInputWidth 𝒜 :=
  sSup_image_nonneg _ fun _ ↦ integral_nonneg fun _ ↦ sSup_image_nonneg 𝒜 fun _ ↦ abs_nonneg _

/-- Nonnegativity of `correlatedQuadSup`. -/
theorem correlatedQuadSup_nonneg {m d : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)) :
    0 ≤ correlatedQuadSup 𝒜 :=
  integral_nonneg fun _ ↦ sSup_image_nonneg 𝒜 fun _ ↦ abs_nonneg _

/-- Boundedness above of `{‖Aᵀ g‖₂ : A ∈ 𝒜}` for bounded `𝒜`. -/
theorem bddAbove_norm_transpose_image {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (g : EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' 𝒜) := by
  refine ⟨ProbabilityTheory.matrixOpRadius 𝒜 * ‖g‖, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact (norm_transpose_toEuclideanLin_le A g).trans <|
    mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
      (norm_nonneg g)

/-- Boundedness above of `{|⟪g, A h⟫| : A ∈ 𝒜}` for bounded `𝒜`. -/
theorem bddAbove_abs_bilinear_image {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜)
    (gh : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|) '' 𝒜) := by
  refine ⟨ProbabilityTheory.matrixOpRadius 𝒜 * (‖gh.1‖ * ‖gh.2‖), ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  calc |⟪gh.1, A.toEuclideanLin gh.2⟫|
      ≤ ‖gh.1‖ * (‖A‖ * ‖gh.2‖) := (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A gh.2) (norm_nonneg _)
    _ = ‖A‖ * (‖gh.1‖ * ‖gh.2‖) := by ring
    _ ≤ ProbabilityTheory.matrixOpRadius 𝒜 * (‖gh.1‖ * ‖gh.2‖) :=
        mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Boundedness above of `{|⟪g, A x⟫| : A ∈ 𝒜}` for bounded `𝒜`. -/
theorem bddAbove_abs_inner_toEuclideanLin_image {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) (x : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) '' 𝒜) :=
  bddAbove_abs_bilinear_image hbdd (g, x)

/-- Boundedness above of `{|⟪z, A Aᵀ g⟫| : A ∈ 𝒜}` for bounded `𝒜`. -/
theorem bddAbove_abs_quad_image {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜)
    (gz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
      |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|) '' 𝒜) := by
  refine ⟨ProbabilityTheory.matrixOpRadius 𝒜 ^ 2 * (‖gz.1‖ * ‖gz.2‖), ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  calc |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|
      ≤ ‖gz.2‖ * (‖A‖ ^ 2 * ‖gz.1‖) := (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left (norm_mul_transpose_toEuclideanLin_le A gz.1) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * (‖gz.1‖ * ‖gz.2‖) := by ring
    _ ≤ ProbabilityTheory.matrixOpRadius 𝒜 ^ 2 * (‖gz.1‖ * ‖gz.2‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A)
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) 2)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Gaussian integrability of `g ↦ sup_{A ∈ 𝒜} ‖Aᵀ g‖₂` for bounded `𝒜`. -/
theorem integrable_sSup_norm_transpose_stdGaussian {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜) :
    Integrable (fun g ↦ sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' 𝒜))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  set D := ProbabilityTheory.matrixOpRadius 𝒜
  have hcont : Continuous
      (fun g ↦ sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' 𝒜)) :=
    continuous_sSup_of_le 𝒜 (fun A g ↦ ‖Aᵀ.toEuclideanLin g‖) (fun g₁ g₂ ↦ D * ‖g₁ - g₂‖)
      (bddAbove_norm_transpose_image hbdd) (fun _ ↦ by simp)
      (fun _ ↦ continuous_const.mul (continuous_const.sub continuous_id).norm)
      fun A hA g₁ g₂ ↦ by
        refine ((abs_norm_sub_norm_le _ _).trans_eq (by rw [← map_sub])).trans ?_
        exact (norm_transpose_toEuclideanLin_le A (g₁ - g₂)).trans <|
          mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
            (norm_nonneg _)
  refine ((integrable_norm_stdGaussian m).const_mul D).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sSup_image_nonneg 𝒜 fun _ ↦ norm_nonneg _)]
  exact sSup_image_le_of_nonneg
    (mul_nonneg (ProbabilityTheory.matrixOpRadius_nonneg 𝒜) (norm_nonneg g))
    fun A hA ↦ (norm_transpose_toEuclideanLin_le A g).trans <|
      mul_le_mul_of_nonneg_right (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)
        (norm_nonneg g)

/-- Product-Gaussian integrability of `(g, h) ↦ sup_{A ∈ 𝒜} |⟪g, A h⟫|` for bounded `𝒜`. -/
theorem integrable_sSup_abs_bilinear_prod_stdGaussian {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜) :
    Integrable
      (fun gh ↦ sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|) '' 𝒜))
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  set D := ProbabilityTheory.matrixOpRadius 𝒜
  let P := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)
  have hcont : Continuous (fun gh : P ↦
      sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|) '' 𝒜)) :=
    continuous_sSup_of_le (X := P) 𝒜
      (fun (A : Matrix (Fin m) (Fin d) ℝ) (gh : P) ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|)
      (fun (p q : P) ↦ D * (‖p.2‖ * ‖p.1 - q.1‖ + ‖q.1‖ * ‖p.2 - q.2‖))
      (bddAbove_abs_bilinear_image hbdd)
      (fun p ↦ by rw [sub_self, sub_self, norm_zero, norm_zero, mul_zero, mul_zero, add_zero,
        mul_zero])
      (fun p ↦ continuous_const.mul
        ((continuous_const.mul (Continuous.norm (continuous_const.sub continuous_fst))).add
          ((Continuous.norm continuous_fst).mul
            (Continuous.norm (continuous_const.sub continuous_snd)))))
      fun A hA p q ↦ by
        have hsplit : ⟪p.1, A.toEuclideanLin p.2⟫ - ⟪q.1, A.toEuclideanLin q.2⟫ =
            ⟪p.1 - q.1, A.toEuclideanLin p.2⟫ + ⟪q.1, A.toEuclideanLin (p.2 - q.2)⟫ := by
          rw [inner_sub_left, map_sub, inner_sub_right]; ring
        have hAop := ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA
        have h1 : |⟪p.1 - q.1, A.toEuclideanLin p.2⟫| ≤ D * (‖p.2‖ * ‖p.1 - q.1‖) := by
          calc |⟪p.1 - q.1, A.toEuclideanLin p.2⟫|
              ≤ ‖p.1 - q.1‖ * (‖A‖ * ‖p.2‖) := (abs_real_inner_le_norm _ _).trans <|
                mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A p.2) (norm_nonneg _)
            _ = ‖A‖ * (‖p.2‖ * ‖p.1 - q.1‖) := by ring
            _ ≤ D * (‖p.2‖ * ‖p.1 - q.1‖) :=
                mul_le_mul_of_nonneg_right hAop (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have h2 : |⟪q.1, A.toEuclideanLin (p.2 - q.2)⟫| ≤ D * (‖q.1‖ * ‖p.2 - q.2‖) := by
          calc |⟪q.1, A.toEuclideanLin (p.2 - q.2)⟫|
              ≤ ‖q.1‖ * (‖A‖ * ‖p.2 - q.2‖) := (abs_real_inner_le_norm _ _).trans <|
                mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A (p.2 - q.2)) (norm_nonneg _)
            _ = ‖A‖ * (‖q.1‖ * ‖p.2 - q.2‖) := by ring
            _ ≤ D * (‖q.1‖ * ‖p.2 - q.2‖) :=
                mul_le_mul_of_nonneg_right hAop (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact ((abs_abs_sub_abs_le _ _).trans_eq (by rw [hsplit])).trans
          ((abs_add_le _ _).trans (by linarith))
  refine (((integrable_norm_stdGaussian m).mul_prod
    (integrable_norm_stdGaussian d)).const_mul D).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun gh ↦ ?_)
  rw [Real.norm_of_nonneg (sSup_image_nonneg 𝒜 fun _ ↦ abs_nonneg _)]
  refine sSup_image_le_of_nonneg (mul_nonneg (ProbabilityTheory.matrixOpRadius_nonneg 𝒜)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) fun B hB ↦ ?_
  calc |⟪gh.1, B.toEuclideanLin gh.2⟫|
      ≤ ‖gh.1‖ * (‖B‖ * ‖gh.2‖) := (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B gh.2) (norm_nonneg _)
    _ = ‖B‖ * (‖gh.1‖ * ‖gh.2‖) := by ring
    _ ≤ D * (‖gh.1‖ * ‖gh.2‖) := mul_le_mul_of_nonneg_right
        (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hB)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Gaussian integrability of `g ↦ sup_{A ∈ 𝒜} |⟪g, A x⟫|` for bounded `𝒜` and fixed `x ∈ ℝ^d`. -/
theorem integrable_sSup_abs_inner_toEuclideanLin_stdGaussian {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun g ↦ sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) '' 𝒜))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have himg : Bornology.IsBounded ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ A.toEuclideanLin x) '' 𝒜) :=
    (isBounded_iff_subset_closedBall 0).mpr ⟨ProbabilityTheory.matrixOpRadius 𝒜 * ‖x‖, by
      rintro _ ⟨A, hA, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_toEuclideanLin_le A x).trans <| mul_le_mul_of_nonneg_right
        (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) (norm_nonneg x)⟩
  simpa [Set.image_image] using integrable_sSup_abs_inner_stdGaussian himg

/-- Boundedness above on the unit ball of the fixed-input Gaussian width functional. -/
theorem bddAbove_fixedInputWidth_image {m d : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hbdd : Bornology.IsBounded 𝒜) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|) '' 𝒜)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ⟨ProbabilityTheory.matrixOpRadius 𝒜 *
    ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  rw [← integral_const_mul]
  refine integral_mono (integrable_sSup_abs_inner_toEuclideanLin_stdGaussian hbdd x)
    ((integrable_norm_stdGaussian m).const_mul _) fun g ↦
      sSup_image_le_of_nonneg
        (mul_nonneg (ProbabilityTheory.matrixOpRadius_nonneg 𝒜) (norm_nonneg g)) fun A hA ↦ ?_
  calc |⟪g, A.toEuclideanLin x⟫|
      ≤ ‖g‖ * (‖A‖ * ‖x‖) := (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A x) (norm_nonneg g)
    _ ≤ ‖g‖ * ‖A‖ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (norm_nonneg A) hx1) (norm_nonneg g)
    _ = ‖A‖ * ‖g‖ := mul_comm _ _
    _ ≤ ProbabilityTheory.matrixOpRadius 𝒜 * ‖g‖ := mul_le_mul_of_nonneg_right
        (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) (norm_nonneg g)

/-- Product-Gaussian integrability of `(g, z) ↦ sup_{A ∈ 𝒜} |⟪z, A Aᵀ g⟫|` for bounded `𝒜`. -/
theorem integrable_sSup_abs_quad_prod_stdGaussian {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜) :
    Integrable
      (fun gz ↦ sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
        |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|) '' 𝒜))
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  have hℬ : Bornology.IsBounded
      ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ A * Aᵀ) '' 𝒜) :=
    (isBounded_iff_subset_closedBall 0).mpr ⟨ProbabilityTheory.matrixOpRadius 𝒜 ^ 2, by
      rintro _ ⟨A, hA, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((Matrix.l2_opNorm_mul A Aᵀ).trans_eq (by rw [l2_opNorm_transpose, sq])).trans
        (pow_le_pow_left₀ (norm_nonneg A)
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) 2)⟩
  refine (integrable_sSup_abs_bilinear_prod_stdGaussian hℬ).congr (ae_of_all _ fun gz ↦ ?_)
  dsimp only
  rw [Set.image_image]
  congr 1; ext y; constructor <;> rintro ⟨A, hA, rfl⟩ <;> refine ⟨A, hA, ?_⟩ <;> dsimp only
  · rw [inner_toEuclideanLin_eq_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      real_inner_comm]
  · rw [inner_toEuclideanLin_eq_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      real_inner_comm]

/-! ### Finite-Set Specializations and Monotonicity -/

/-- Finite-set evaluation of `matrixGaussianWidth` via `Finset.sup'`. -/
theorem matrixGaussianWidth_coe_finset_of_nonempty {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    matrixGaussianWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) =
      ∫ g, cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  rw [matrixGaussianWidth_def]
  exact integral_congr_ae (ae_of_all _ fun g ↦ by
    dsimp only
    exact (Finset.sup'_eq_csSup_image cA hcA
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖)).symm)

/-- Finite-set evaluation of `decoupledChaosSup` via `Finset.sup'`. -/
theorem decoupledChaosSup_coe_finset_of_nonempty {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    decoupledChaosSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) =
      ∫ gh, cA.sup' hcA (fun A ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  rw [decoupledChaosSup_def]
  exact integral_congr_ae (ae_of_all _ fun gh ↦ by
    dsimp only
    exact (Finset.sup'_eq_csSup_image cA hcA
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gh.1, A.toEuclideanLin gh.2⟫|)).symm)

/-- Finite-set evaluation of `fixedInputWidth` via `Finset.sup'`. -/
theorem fixedInputWidth_coe_finset_of_nonempty {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) =
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ g, cA.sup' hcA (fun A ↦ |⟪g, A.toEuclideanLin x⟫|)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [fixedInputWidth_def]
  congr 1; ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
  · exact integral_congr_ae (ae_of_all _ fun g ↦ by
      dsimp only
      exact Finset.sup'_eq_csSup_image cA hcA
        (fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|))
  · exact integral_congr_ae (ae_of_all _ fun g ↦ by
      dsimp only
      exact (Finset.sup'_eq_csSup_image cA hcA
        (fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin x⟫|)).symm)

/-- Finite-set evaluation of `correlatedQuadSup` via `Finset.sup'`. -/
theorem correlatedQuadSup_coe_finset_of_nonempty {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    correlatedQuadSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) =
      ∫ gz, cA.sup' hcA (fun A ↦ |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  rw [correlatedQuadSup_def]
  exact integral_congr_ae (ae_of_all _ fun gz ↦ by
    dsimp only
    exact (Finset.sup'_eq_csSup_image cA hcA
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|)).symm)

/-- Finite-set evaluation of `ProbabilityTheory.matrixFrobRadius` via `Finset.sup'`. -/
theorem matrixFrobRadius_coe_finset_of_nonempty {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    ProbabilityTheory.matrixFrobRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) =
      cA.sup' hcA Matrix.matrixFrobNorm := by
  rw [ProbabilityTheory.matrixFrobRadius_def, ← Finset.sup'_eq_csSup_image]

/-- Finite-set evaluation of `ProbabilityTheory.matrixOpRadius` via `Finset.sup'`. -/
theorem matrixOpRadius_coe_finset_of_nonempty {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) =
      cA.sup' hcA (fun A ↦ ‖A‖) := by
  rw [ProbabilityTheory.matrixOpRadius_def, ← Finset.sup'_eq_csSup_image]

/-- Subset monotonicity of `matrixGaussianWidth` for bounded matrix supersets. -/
theorem matrixGaussianWidth_mono {m d : ℕ} {𝒜₁ 𝒜₂ : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) (hbdd : Bornology.IsBounded 𝒜₂) :
    matrixGaussianWidth 𝒜₁ ≤ matrixGaussianWidth 𝒜₂ := by
  rw [matrixGaussianWidth_def, matrixGaussianWidth_def]
  exact integral_mono (integrable_sSup_norm_transpose_stdGaussian (hbdd.subset hsub))
    (integrable_sSup_norm_transpose_stdGaussian hbdd) fun g ↦
      sSup_image_mono_of_nonneg (fun _ ↦ norm_nonneg _) hsub (bddAbove_norm_transpose_image hbdd g)

/-- Subset monotonicity of `decoupledChaosSup` for bounded matrix supersets. -/
theorem decoupledChaosSup_mono {m d : ℕ} {𝒜₁ 𝒜₂ : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) (hbdd : Bornology.IsBounded 𝒜₂) :
    decoupledChaosSup 𝒜₁ ≤ decoupledChaosSup 𝒜₂ := by
  rw [decoupledChaosSup_def, decoupledChaosSup_def]
  exact integral_mono (integrable_sSup_abs_bilinear_prod_stdGaussian (hbdd.subset hsub))
    (integrable_sSup_abs_bilinear_prod_stdGaussian hbdd) fun gh ↦
      sSup_image_mono_of_nonneg (fun _ ↦ abs_nonneg _) hsub (bddAbove_abs_bilinear_image hbdd gh)

/-- Subset monotonicity of `fixedInputWidth` for bounded matrix supersets. -/
theorem fixedInputWidth_mono {m d : ℕ} {𝒜₁ 𝒜₂ : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) (hbdd : Bornology.IsBounded 𝒜₂) :
    fixedInputWidth 𝒜₁ ≤ fixedInputWidth 𝒜₂ := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [fixedInputWidth_def, fixedInputWidth_def]
  refine csSup_image_le_of_forall hne fun x hx ↦ (integral_mono
    (integrable_sSup_abs_inner_toEuclideanLin_stdGaussian (hbdd.subset hsub) x)
    (integrable_sSup_abs_inner_toEuclideanLin_stdGaussian hbdd x) fun g ↦
      sSup_image_mono_of_nonneg (fun _ ↦ abs_nonneg _) hsub
        (bddAbove_abs_inner_toEuclideanLin_image hbdd x g)).trans
    (le_csSup (bddAbove_fixedInputWidth_image hbdd) ⟨x, hx, rfl⟩)

/-- Subset monotonicity of `correlatedQuadSup` for bounded matrix supersets. -/
theorem correlatedQuadSup_mono {m d : ℕ} {𝒜₁ 𝒜₂ : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) (hbdd : Bornology.IsBounded 𝒜₂) :
    correlatedQuadSup 𝒜₁ ≤ correlatedQuadSup 𝒜₂ := by
  rw [correlatedQuadSup_def, correlatedQuadSup_def]
  exact integral_mono (integrable_sSup_abs_quad_prod_stdGaussian (hbdd.subset hsub))
    (integrable_sSup_abs_quad_prod_stdGaussian hbdd) fun gz ↦
      sSup_image_mono_of_nonneg (fun _ ↦ abs_nonneg _) hsub (bddAbove_abs_quad_image hbdd gz)

/-- Subset monotonicity of `ProbabilityTheory.matrixFrobRadius` for bounded matrix supersets. -/
theorem matrixFrobRadius_mono {m d : ℕ} {𝒜₁ 𝒜₂ : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) (hbdd : Bornology.IsBounded 𝒜₂) :
    ProbabilityTheory.matrixFrobRadius 𝒜₁ ≤ ProbabilityTheory.matrixFrobRadius 𝒜₂ := by
  rw [ProbabilityTheory.matrixFrobRadius_def, ProbabilityTheory.matrixFrobRadius_def]
  exact sSup_image_mono_of_nonneg Matrix.matrixFrobNorm_nonneg hsub
    (ProbabilityTheory.bddAbove_matrixFrobNorm_image hbdd)

/-- Subset monotonicity of `ProbabilityTheory.matrixOpRadius` for bounded matrix supersets. -/
theorem matrixOpRadius_mono {m d : ℕ} {𝒜₁ 𝒜₂ : Set (Matrix (Fin m) (Fin d) ℝ)}
    (hsub : 𝒜₁ ⊆ 𝒜₂) (hbdd : Bornology.IsBounded 𝒜₂) :
    ProbabilityTheory.matrixOpRadius 𝒜₁ ≤ ProbabilityTheory.matrixOpRadius 𝒜₂ := by
  rw [ProbabilityTheory.matrixOpRadius_def, ProbabilityTheory.matrixOpRadius_def]
  exact sSup_image_mono_of_nonneg norm_nonneg hsub (ProbabilityTheory.bddAbove_l2_opNorm_image hbdd)

/-! ### Ellipsoid-Union Gaussian Width Identity and Operator-Radius Lower Bound -/

/-- Ellipsoid-union Gaussian width identity: for a nonempty bounded matrix family `𝒜`,
`W(𝒜)` equals the Gaussian width of the union of image ellipsoids `⋃_{A ∈ 𝒜} A(B₂^d)`. -/
theorem matrixGaussianWidth_eq_setGaussianWidth_iUnion_ellipsoid {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (h𝒜 : 𝒜.Nonempty) (hbdd : Bornology.IsBounded 𝒜) :
    matrixGaussianWidth 𝒜 =
      setGaussianWidth
        (⋃ A ∈ 𝒜, A.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  set U : Set (EuclideanSpace ℝ (Fin m)) :=
    ⋃ A ∈ 𝒜, A.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hUbdd : Bornology.IsBounded U :=
    (isBounded_iff_subset_closedBall 0).mpr ⟨ProbabilityTheory.matrixOpRadius 𝒜, by
      intro y hy
      obtain ⟨A, hA, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hy
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_toEuclideanLin_le A x).trans <|
        (mul_le_of_le_one_right (norm_nonneg A) hx1).trans
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA)⟩
  obtain ⟨A₀, hA₀⟩ := h𝒜
  have h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U :=
    Set.mem_iUnion₂.mpr ⟨A₀, hA₀, 0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩
  rw [matrixGaussianWidth_def, setGaussianWidth_def]
  refine integral_congr_ae (ae_of_all _ fun g ↦ le_antisymm ?_ ?_)
  · refine csSup_image_le_of_forall ⟨A₀, hA₀⟩ fun A hA ↦ ?_
    set v := Aᵀ.toEuclideanLin g
    by_cases hv : v = 0
    · rw [hv, norm_zero]
      simpa using le_csSup (bddAbove_inner_image_of_isBounded hUbdd g) ⟨0, h0U, rfl⟩
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let x : EuclideanSpace ℝ (Fin d) := (‖v‖)⁻¹ • v
      have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hAx : A.toEuclideanLin x ∈ U := Set.mem_iUnion₂.mpr ⟨A, hA, x, hx_mem, rfl⟩
      have hval : ⟪g, A.toEuclideanLin x⟫ = ‖v‖ := by
        rw [inner_toEuclideanLin_eq_transpose, show Aᵀ.toEuclideanLin g = v from rfl,
          real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_pos.ne', one_mul]
      exact hval ▸ le_csSup (bddAbove_inner_image_of_isBounded hUbdd g)
        ⟨A.toEuclideanLin x, hAx, rfl⟩
  · refine csSup_image_le_of_forall ⟨0, h0U⟩ fun y hy ↦ ?_
    obtain ⟨A, hA, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hy
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    calc ⟪g, A.toEuclideanLin x⟫
        = ⟪Aᵀ.toEuclideanLin g, x⟫ := inner_toEuclideanLin_eq_transpose A g x
      _ ≤ ‖Aᵀ.toEuclideanLin g‖ := (real_inner_le_norm _ _).trans <|
          mul_le_of_le_one_right (norm_nonneg _) hx1
      _ ≤ sSup ((fun B : Matrix (Fin m) (Fin d) ℝ ↦ ‖Bᵀ.toEuclideanLin g‖) '' 𝒜) :=
          le_csSup (bddAbove_norm_transpose_image hbdd g) ⟨A, hA, rfl⟩

/-- Scaling bound `𝔼_g[sup_{A ∈ 𝒜} |⟪g, A v⟫|] ≤ B(𝒜) ‖v‖₂` for bounded `𝒜` and any `v ∈ ℝ^d`. -/
theorem integral_sSup_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin v⟫|) '' 𝒜)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
      fixedInputWidth 𝒜 * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, inner_zero_right, abs_zero, norm_zero, mul_zero]
    exact integral_nonpos fun _ ↦ sSup_image_le_of_nonneg le_rfl fun _ _ ↦ le_rfl
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin d) := (‖v‖)⁻¹ • v
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hAu : ∀ A : Matrix (Fin m) (Fin d) ℝ, A.toEuclideanLin v = ‖v‖ • A.toEuclideanLin u :=
    fun A ↦ by simp [u, smul_smul, hv_pos.ne']
  have hscale : (∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin v⟫|) '' 𝒜)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ‖v‖ * ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin u⟫|) '' 𝒜)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    rw [mul_sSup_image_of_nonneg hv_pos.le (bddAbove_abs_inner_toEuclideanLin_image hbdd u g)]
    congr 1; ext y
    constructor <;> rintro ⟨A, hA, rfl⟩ <;> refine ⟨A, hA, ?_⟩ <;> dsimp only <;>
      rw [hAu A, real_inner_smul_right, abs_mul, abs_of_nonneg hv_pos.le]
  rw [hscale, mul_comm, fixedInputWidth_def]
  exact mul_le_mul_of_nonneg_right
    (le_csSup (bddAbove_fixedInputWidth_image hbdd) ⟨u, hu_mem, rfl⟩) hv_pos.le

/-- Finite-set scaling bound `𝔼_g[sup'_{A ∈ cA} |⟪g, A v⟫|] ≤ B(cA) ‖v‖₂`. -/
theorem integral_sup'_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ g, cA.sup' hcA (fun A ↦ |⟪g, A.toEuclideanLin v⟫|)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
      fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) * ‖v‖ := by
  have heq : (∫ g, cA.sup' hcA (fun A ↦ |⟪g, A.toEuclideanLin v⟫|)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ g, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin v⟫|) '' (cA : Set _))
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    integral_congr_ae (ae_of_all _ fun g ↦ by
      dsimp only; exact Finset.sup'_eq_csSup_image cA hcA
        (fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin v⟫|))
  rw [heq]
  exact integral_sSup_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm
    cA.finite_toSet.isBounded v

/-- Operator-radius lower bound `√(2 / π) D(𝒜) ≤ B(𝒜)` on the maximal fixed-input Gaussian width
for every bounded matrix family `𝒜`. -/
theorem sqrt_two_div_pi_mul_matrixOpRadius_le_fixedInputWidth {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜) :
    Real.sqrt (2 / Real.pi) * ProbabilityTheory.matrixOpRadius 𝒜 ≤ fixedInputWidth 𝒜 := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · simp
  have hc : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← le_div_iff₀' hc, ProbabilityTheory.matrixOpRadius_le_iff h𝒜 hbdd]
  intro A hA; rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (fixedInputWidth_nonneg 𝒜) hc.le)
    fun v ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  calc Real.sqrt (2 / Real.pi) * ‖A.toEuclideanLin v‖
      = ∫ g, |⟪g, A.toEuclideanLin v⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
        (integral_abs_inner_stdGaussian (A.toEuclideanLin v)).symm
    _ ≤ ∫ g, sSup ((fun B : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, B.toEuclideanLin v⟫|) '' 𝒜)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
        integral_mono (integrable_inner_stdGaussian (A.toEuclideanLin v)).abs
          (integrable_sSup_abs_inner_toEuclideanLin_stdGaussian hbdd v) fun g ↦
            le_csSup (bddAbove_abs_inner_toEuclideanLin_image hbdd v g) ⟨A, hA, rfl⟩
    _ ≤ fixedInputWidth 𝒜 * ‖v‖ :=
        integral_sSup_abs_inner_toEuclideanLin_le_fixedInputWidth_mul_norm hbdd v

end Papers.arxiv_2609_23147
