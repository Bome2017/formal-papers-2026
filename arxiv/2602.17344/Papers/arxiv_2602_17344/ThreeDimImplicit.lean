module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2602_17344.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.CrossProduct

/-!
# Three-Dimensional Cross-Product Calculus and Implicit Function Constructions

Three-dimensional cross-product calculus on `Euc 3`, the local implicit function construction for
the three-dimensional Fourier diffraction system, and the first- and second-derivative formulas
for the implicit parameter map in orthogonal coordinates.

## Main declarations

* `cross3`: Euclidean cross product on `Euc 3`, with coordinate, bilinearity, scalar triple
  product, vector triple product, smoothness, and linear-independence API.
* `threeDimNbhdU`, `threeDimNbhdJ`, `threeDimEtaHat`, `threeDimSigmaHat`,
  `exists_smooth_implicitPair`: canonical local neighborhoods and smooth implicit solutions
  `(η̂, σ̂)` of the 3D coupling equations.
* `threeDimSigmaHat_sub_eq`, `threeDimEtaHat_sub_eq`: evaluation of the implicit solution along the
  fiber `(-η + η', 0, 0)`.
* `partialEps`, `partialDelta`, `partialDeltaEps`, `dualVec₁`, `dualVec₂`, `dualVec₃`, `thSigma`:
  first and mixed second partial derivatives of `σ̂` in the dual basis to `(ν, η̂ - σ̂, σ̂)`.
* `coeffMu`, `coeffGamma`, `coeffAlpha`, `coeffBeta`, `partialEps_threeDimSigmaHat_eq`,
  `partialDelta_threeDimSigmaHat_eq`, `piProj_partialDeltaEps_threeDimSigmaHat_eq`: simplified
  derivative formulas at `(-η + η', 0, 0)`.
* `etaCoord₁`, `etaCoord₂`, `etaCoord₃`, `eq_etaCoord_sum`, `coeffMu_eq_etaCoord`,
  `coeffAlpha_eq_etaCoord`, `coeffBeta_eq_etaCoord`, `coeffGamma_eq_etaCoord`,
  `inner_eta_nu_eq_etaCoord`, `cross3_eta_sigma_eq_etaCoord`, `etaCoord_sphere_eq`: orthogonal
  basis coordinates of `η'` and the resulting coefficient expressions.

## Source correspondence

`uniqueness.tex`, `appendix.tex`:
* `\label{lem:pointsonline}`: `exists_smooth_implicitPair`.
* `\label{thConstantSol}`: `threeDimSigmaHat_sub_eq`, `threeDimEtaHat_sub_eq`.
* `\label{thSigma}`: `thSigma`.
* `\label{thSigmaSimple}`, `\label{eqMu}`, `\label{eqAlpha}`, `\label{eqBeta}`, `\label{eqGamma}`:
  `coeffMu`, `coeffAlpha`, `coeffBeta`, `coeffGamma`, `partialEps_threeDimSigmaHat_eq`,
  `partialDelta_threeDimSigmaHat_eq`, `piProj_partialDeltaEps_threeDimSigmaHat_eq`.
* `\label{thCoeff}`: `eq_etaCoord_sum`, `coeffMu_eq_etaCoord`, `coeffAlpha_eq_etaCoord`,
  `coeffBeta_eq_etaCoord`, `coeffGamma_eq_etaCoord`, `inner_eta_nu_eq_etaCoord`,
  `cross3_eta_sigma_eq_etaCoord`, `etaCoord_sphere_eq`.

-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2602_17344

/-! ### Euclidean 3D cross product `cross3` -/

/-- Euclidean cross product on `Euc 3 = ℝ³`. -/
noncomputable def cross3 (a b : Euc 3) : Euc 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

theorem cross3_def (a b : Euc 3) :
    cross3 a b = WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b)) :=
  rfl

@[simp]
theorem cross3_apply_zero (a b : Euc 3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp]
theorem cross3_apply_one (a b : Euc 3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp]
theorem cross3_apply_two (a b : Euc 3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private theorem real_inner_eq_dotProduct_three (a b : Euc 3) :
    ⟪a, b⟫_ℝ = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem cross3_add_left (a b c : Euc 3) : cross3 (a + b) c = cross3 a c + cross3 b c := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_add_right (a b c : Euc 3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_smul_left (r : ℝ) (a b : Euc 3) : cross3 (r • a) b = r • cross3 a b := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_smul_right (r : ℝ) (a b : Euc 3) : cross3 a (r • b) = r • cross3 a b := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_sub_left (a b c : Euc 3) : cross3 (a - b) c = cross3 a c - cross3 b c := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_sub_right (a b c : Euc 3) : cross3 a (b - c) = cross3 a b - cross3 a c := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem cross3_neg_left (a b : Euc 3) : cross3 (-a) b = -cross3 a b := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem cross3_neg_right (a b : Euc 3) : cross3 a (-b) = -cross3 a b := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem cross3_zero_left (b : Euc 3) : cross3 0 b = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem cross3_zero_right (a : Euc 3) : cross3 a 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem cross3_self (a : Euc 3) : cross3 a a = 0 := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_anticomm (a b : Euc 3) : cross3 a b = -cross3 b a := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem inner_cross3_left (a b : Euc 3) : ⟪a, cross3 a b⟫_ℝ = 0 := by
  rw [real_inner_eq_dotProduct_three, cross3_def]
  exact dot_self_cross (WithLp.ofLp a) (WithLp.ofLp b)

@[simp]
theorem inner_cross3_right (a b : Euc 3) : ⟪b, cross3 a b⟫_ℝ = 0 := by
  rw [real_inner_eq_dotProduct_three, cross3_def]
  exact dot_cross_self (WithLp.ofLp a) (WithLp.ofLp b)

@[simp]
theorem inner_cross3_self_left (a b : Euc 3) : ⟪cross3 a b, a⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross3_left]

@[simp]
theorem inner_cross3_self_right (a b : Euc 3) : ⟪cross3 a b, b⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross3_right]

theorem inner_cross3_comm (a b c : Euc 3) :
    ⟪a, cross3 b c⟫_ℝ = ⟪c, cross3 a b⟫_ℝ := by
  rw [real_inner_eq_dotProduct_three, real_inner_eq_dotProduct_three, cross3_def, cross3_def]
  change WithLp.ofLp a ⬝ᵥ crossProduct (WithLp.ofLp b) (WithLp.ofLp c) =
    WithLp.ofLp c ⬝ᵥ crossProduct (WithLp.ofLp a) (WithLp.ofLp b)
  rw [triple_product_permutation, triple_product_permutation]

theorem cross3_cross3_right (a b c : Euc 3) :
    cross3 a (cross3 b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  rw [real_inner_eq_dotProduct_three a c, real_inner_eq_dotProduct_three a b]
  ext i
  simp only [cross3_def, WithLp.ofLp_toLp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (WithLp.ofLp b) (WithLp.ofLp a)]
  rfl

theorem cross3_cross3_left (a b c : Euc 3) :
    cross3 (cross3 a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a := by
  rw [real_inner_eq_dotProduct_three a c, real_inner_eq_dotProduct_three b c]
  ext i
  simp only [cross3_def, WithLp.ofLp_toLp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [cross_cross_eq_smul_sub_smul]
  rfl

theorem inner_cross3_cross3 (a b c d : Euc 3) :
    ⟪cross3 a b, cross3 c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [real_inner_eq_dotProduct_three, cross3_def]
  exact cross_dot_cross (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c) (WithLp.ofLp d)

theorem norm_cross3_sq (a b : Euc 3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

theorem contDiff_cross3 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : Euc 3 × Euc 3 ↦ cross3 p.1 p.2) := by
  rw [contDiff_euclidean]
  have hf (i : Fin 3) : ContDiff ℝ n (fun p : Euc 3 × Euc 3 ↦ p.1 i) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 3))).contDiff
  have hs (i : Fin 3) : ContDiff ℝ n (fun p : Euc 3 × Euc 3 ↦ p.2 i) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 3))).contDiff
  intro i
  fin_cases i
  · exact ((hf 1).mul (hs 2)).sub ((hf 2).mul (hs 1))
  · exact ((hf 2).mul (hs 0)).sub ((hf 0).mul (hs 2))
  · exact ((hf 0).mul (hs 1)).sub ((hf 1).mul (hs 0))

theorem cross3_ne_zero_iff_linearIndependent (a b : Euc 3) :
    cross3 a b ≠ 0 ↔ LinearIndependent ℝ ![a, b] := by
  let e : Euc 3 →ₗ[ℝ] (Fin 3 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hker : LinearMap.ker e = ⊥ := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).ker
  have hne : cross3 a b ≠ 0 ↔ crossProduct (WithLp.ofLp a) (WithLp.ofLp b) ≠ 0 := by
    rw [cross3_def]
    constructor <;> intro h h0
    · apply h; rw [h0]; rfl
    · apply h; exact congrArg WithLp.ofLp h0
  rw [hne, crossProduct_ne_zero_iff_linearIndependent]
  have hmap : e ∘ ![a, b] = ![WithLp.ofLp a, WithLp.ofLp b] := by
    ext i j; fin_cases i <;> rfl
  have hli : LinearIndependent ℝ (e ∘ ![a, b]) ↔ LinearIndependent ℝ ![a, b] :=
    LinearMap.linearIndependent_iff e hker
  rw [← hli, hmap]

theorem triple_product_ne_zero_iff_linearIndependent (a b c : Euc 3) :
    ⟪a, cross3 b c⟫_ℝ ≠ 0 ↔ LinearIndependent ℝ ![a, b, c] := by
  let e : Euc 3 →ₗ[ℝ] (Fin 3 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hker : LinearMap.ker e = ⊥ := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).ker
  have hdet : ⟪a, cross3 b c⟫_ℝ =
      (Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c]).det := by
    rw [real_inner_eq_dotProduct_three, cross3_def]
    exact triple_product_eq_det (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)
  have hmap : (Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c]).row =
      e ∘ ![a, b, c] := by
    ext i j; fin_cases i <;> rfl
  have hli : LinearIndependent ℝ (e ∘ ![a, b, c]) ↔ LinearIndependent ℝ ![a, b, c] :=
    LinearMap.linearIndependent_iff e hker
  rw [hdet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit, hmap, hli]

private theorem triple_product_smul_eq (b₁ b₂ b₃ x : Euc 3) :
    ⟪b₁, cross3 b₂ b₃⟫_ℝ • x =
      ⟪x, b₁⟫_ℝ • cross3 b₂ b₃ + ⟪x, b₂⟫_ℝ • cross3 b₃ b₁ + ⟪x, b₃⟫_ℝ • cross3 b₁ b₂ := by
  ext i
  fin_cases i <;>
    simp [real_inner_eq_dotProduct_three, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### Implicit function construction (`\label{lem:pointsonline}` and `\label{thConstantSol}`) -/

private noncomputable def threeDimPsi (k₀ : ℝ) (ν η σ : Euc 3) :
    (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) → Euc 3 × ℝ × ℝ × ℝ
  | ((w, δ, ε), (η', σ')) =>
    (η' - σ' - (η - σ + w + δ • ν),
     2 * ⟪σ', ν⟫_ℝ - (2 * ⟪σ, ν⟫_ℝ + ε - δ),
     ‖η'‖ ^ 2 - k₀ ^ 2,
     ‖σ'‖ ^ 2 - k₀ ^ 2)

private theorem contDiff_threeDimPsi (k₀ : ℝ) (ν η σ : Euc 3) :
    ContDiff ℝ ⊤ (threeDimPsi k₀ ν η σ) := by
  change ContDiff ℝ ⊤ fun p : (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) ↦
    (p.2.1 - p.2.2 - (η - σ + p.1.1 + p.1.2.1 • ν),
     2 * ⟪p.2.2, ν⟫_ℝ - (2 * ⟪σ, ν⟫_ℝ + p.1.2.2 - p.1.2.1),
     ‖p.2.1‖ ^ 2 - k₀ ^ 2,
     ‖p.2.2‖ ^ 2 - k₀ ^ 2)
  have h1 : ContDiff ℝ ⊤ fun p : (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) ↦
      p.2.1 - p.2.2 - (η - σ + p.1.1 + p.1.2.1 • ν) :=
    (contDiff_snd.fst.sub contDiff_snd.snd).sub
      ((contDiff_const.add contDiff_fst.fst).add (contDiff_fst.snd.fst.smul contDiff_const))
  have h2 : ContDiff ℝ ⊤ fun p : (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) ↦
      2 * ⟪p.2.2, ν⟫_ℝ - (2 * ⟪σ, ν⟫_ℝ + p.1.2.2 - p.1.2.1) :=
    (contDiff_const.mul (contDiff_snd.snd.inner ℝ contDiff_const)).sub
      ((contDiff_const.add contDiff_fst.snd.snd).sub contDiff_fst.snd.fst)
  have h3 : ContDiff ℝ ⊤ fun p : (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) ↦ ‖p.2.1‖ ^ 2 - k₀ ^ 2 :=
    (contDiff_snd.fst.norm_sq ℝ).sub contDiff_const
  have h4 : ContDiff ℝ ⊤ fun p : (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) ↦ ‖p.2.2‖ ^ 2 - k₀ ^ 2 :=
    (contDiff_snd.snd.norm_sq ℝ).sub contDiff_const
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

private theorem isInvertible_fderiv_threeDimPsi_inr (k₀ : ℝ) {ν η σ : Euc 3}
    (hlin : LinearIndependent ℝ ![η, σ, ν]) :
    (fderiv ℝ (threeDimPsi k₀ ν η σ) ((0, 0, 0), (η, σ)) ∘L
      ContinuousLinearMap.inr ℝ (Euc 3 × ℝ × ℝ) (Euc 3 × Euc 3)).IsInvertible := by
  let L₁ : Euc 3 × Euc 3 →L[ℝ] Euc 3 :=
    ContinuousLinearMap.fst ℝ (Euc 3) (Euc 3) - ContinuousLinearMap.snd ℝ (Euc 3) (Euc 3)
  let L₂ : Euc 3 × Euc 3 →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ ν).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 3)))
  let L₃ : Euc 3 × Euc 3 →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ η).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 3)))
  let L₄ : Euc 3 × Euc 3 →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ σ).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 3)))
  let L : Euc 3 × Euc 3 →L[ℝ] Euc 3 × ℝ × ℝ × ℝ := L₁.prod (L₂.prod (L₃.prod L₄))
  have hL : HasFDerivAt (fun q : Euc 3 × Euc 3 ↦ threeDimPsi k₀ ν η σ ((0, 0, 0), q)) L (η, σ) := by
    have hd1 : HasFDerivAt
        (fun q : Euc 3 × Euc 3 ↦ q.1 - q.2 - (η - σ + (0 : Euc 3) + (0 : ℝ) • ν)) L₁ (η, σ) :=
      (hasFDerivAt_fst.sub hasFDerivAt_snd).sub_const _
    have hd2 : HasFDerivAt
        (fun q : Euc 3 × Euc 3 ↦ 2 * ⟪q.2, ν⟫_ℝ - (2 * ⟪σ, ν⟫_ℝ + (0 : ℝ) - 0)) L₂ (η, σ) := by
      have heq : (fun q : Euc 3 × Euc 3 ↦ 2 * ⟪q.2, ν⟫_ℝ - (2 * ⟪σ, ν⟫_ℝ + (0 : ℝ) - 0)) =
          fun q : Euc 3 × Euc 3 ↦ L₂ q - (2 * ⟪σ, ν⟫_ℝ + (0 : ℝ) - 0) := by
        ext q; simp [L₂, real_inner_comm]
      rw [heq]; exact L₂.hasFDerivAt.sub_const _
    have hd3 : HasFDerivAt (fun q : Euc 3 × Euc 3 ↦ ‖q.1‖ ^ 2 - k₀ ^ 2) L₃ (η, σ) := by
      refine (((hasStrictFDerivAt_norm_sq η).hasFDerivAt.comp (η, σ)
        (hasFDerivAt_fst (𝕜 := ℝ))).sub_const _).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun q ↦ by simp [L₃, two_smul]
    have hd4 : HasFDerivAt (fun q : Euc 3 × Euc 3 ↦ ‖q.2‖ ^ 2 - k₀ ^ 2) L₄ (η, σ) := by
      refine (((hasStrictFDerivAt_norm_sq σ).hasFDerivAt.comp (η, σ)
        (hasFDerivAt_snd (𝕜 := ℝ))).sub_const _).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun q ↦ by simp [L₄, two_smul]
    exact hd1.prodMk (hd2.prodMk (hd3.prodMk hd4))
  have hcomp : HasFDerivAt (fun q : Euc 3 × Euc 3 ↦ threeDimPsi k₀ ν η σ ((0, 0, 0), q))
      (fderiv ℝ (threeDimPsi k₀ ν η σ) ((0, 0, 0), (η, σ)) ∘L
        ContinuousLinearMap.inr ℝ (Euc 3 × ℝ × ℝ) (Euc 3 × Euc 3)) (η, σ) :=
    ((contDiff_threeDimPsi k₀ ν η σ).differentiable (by simp) _).hasFDerivAt.comp (η, σ)
      (hasFDerivAt_prodMk_right (0, 0, 0) (η, σ))
  rw [hcomp.unique hL]
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ huv
    have huv' : L (u, v) = 0 := huv
    have h1 : u - v = 0 := congrArg Prod.fst huv'
    have h2 : 2 * ⟪ν, v⟫_ℝ = 0 := congrArg (fun p ↦ p.2.1) huv'
    have h3 : 2 * ⟪η, u⟫_ℝ = 0 := congrArg (fun p ↦ p.2.2.1) huv'
    have h4 : 2 * ⟪σ, v⟫_ℝ = 0 := congrArg (fun p ↦ p.2.2.2) huv'
    have huv_eq : u = v := sub_eq_zero.1 h1
    rw [huv_eq] at h3
    have hv1 : ⟪v, η⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
    have hv2 : ⟪v, σ⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
    have hv3 : ⟪v, ν⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
    have hdet : ⟪η, cross3 σ ν⟫_ℝ ≠ 0 :=
      (triple_product_ne_zero_iff_linearIndependent η σ ν).2 hlin
    have hzero : ⟪η, cross3 σ ν⟫_ℝ • v = 0 := by
      rw [triple_product_smul_eq η σ ν v, hv1, hv2, hv3]; simp
    have hv0 : v = 0 := (smul_eq_zero.1 hzero).resolve_left hdet
    ext <;> simp [huv_eq, hv0]
  have hrank : Module.finrank ℝ (Euc 3 × Euc 3) = Module.finrank ℝ (Euc 3 × ℝ × ℝ × ℝ) := by
    simp [Module.finrank_prod]
  let e : (Euc 3 × Euc 3) ≃L[ℝ] (Euc 3 × ℝ × ℝ × ℝ) :=
    (L.toLinearMap.linearEquivOfInjective hinj hrank).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private def HasThreeDimWitness (k₀ : ℝ) (ω ν η σ : Euc 3)
    (r : ℝ) (ηHat σHat : Euc 3 × ℝ × ℝ → Euc 3) : Prop :=
  0 < r ∧
    (0 < k₀ → ‖ν‖ = 1 → η ∈ hemisphere k₀ (stdLastBasis 3) → σ ∈ sigmaTwo k₀ ω ν →
      LinearIndependent ℝ ![η, σ, ν] →
      ContDiffOn ℝ ⊤ ηHat (Metric.ball 0 r ×ˢ (Metric.ball 0 r ×ˢ Metric.ball 0 r)) ∧
      ContDiffOn ℝ ⊤ σHat (Metric.ball 0 r ×ˢ (Metric.ball 0 r ×ˢ Metric.ball 0 r)) ∧
      ηHat (0, 0, 0) = η ∧
      σHat (0, 0, 0) = σ ∧
      (∀ p ∈ Metric.ball (0 : Euc 3) r ×ˢ (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r),
        ηHat p ∈ hemisphere k₀ (stdLastBasis 3) ∧
        σHat p ∈ sigmaTwo k₀ ω ν ∧
        ηHat p - σHat p = (η - σ) + p.1 + p.2.1 • ν ∧
        ηHat p - householderReflect ν (σHat p) =
          (η - householderReflect ν σ) + p.1 + p.2.2 • ν ∧
        LinearIndependent ℝ ![ηHat p, σHat p, ν]) ∧
      (∀ etaTilde ∈ hemisphere k₀ (stdLastBasis 3),
        -η + etaTilde ∈ Metric.ball (0 : Euc 3) r →
        ηHat (-η + etaTilde, 0, 0) = etaTilde ∧ σHat (-η + etaTilde, 0, 0) = σ))

private theorem exists_threeDimWitness (k₀ : ℝ) (ω ν η σ : Euc 3) :
    ∃ r ηHat σHat, HasThreeDimWitness k₀ ω ν η σ r ηHat σHat := by
  by_cases hcond : 0 < k₀ ∧ ‖ν‖ = 1 ∧ η ∈ hemisphere k₀ (stdLastBasis 3) ∧
      σ ∈ sigmaTwo k₀ ω ν ∧ LinearIndependent ℝ ![η, σ, ν]
  · rcases hcond with ⟨hk₀, hν, hη, hσ, hlin⟩
    let p₀ : Euc 3 × ℝ × ℝ := 0
    let u₀ : (Euc 3 × ℝ × ℝ) × (Euc 3 × Euc 3) := (p₀, (η, σ))
    let Ψ := threeDimPsi k₀ ν η σ
    have hΨ : ContDiff ℝ ⊤ Ψ := contDiff_threeDimPsi k₀ ν η σ
    have hinv : (fderiv ℝ Ψ u₀ ∘L
        ContinuousLinearMap.inr ℝ (Euc 3 × ℝ × ℝ) (Euc 3 × Euc 3)).IsInvertible :=
      isInvertible_fderiv_threeDimPsi_inr k₀ hlin
    obtain ⟨W₀, hW₀, h0W₀, hψW₀⟩ :=
      hΨ.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ u₀)
        (by simp) hinv
    let hΨat : ContDiffAt ℝ ⊤ Ψ u₀ :=
      hΨ.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ u₀))
    let ψ : Euc 3 × ℝ × ℝ → Euc 3 × Euc 3 := hΨat.implicitFunction (by simp) hinv
    have hψ0 : ψ p₀ = (η, σ) := hΨat.implicitFunction_apply_self (by simp) hinv
    have hΨ0 : Ψ u₀ = 0 := by
      have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
      have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
      ext <;> simp [Ψ, threeDimPsi, u₀, p₀, hηn, hσn]
    have hev_eq : ∀ᶠ p in 𝓝 p₀, Ψ (p, ψ p) = 0 := by
      simpa only [Ψ, u₀, hΨ0] using hΨat.eventually_apply_implicitFunction (by simp) hinv
    have hev_uniq : ∀ᶠ q in 𝓝 u₀, Ψ q = 0 ↔ ψ q.1 = q.2 := by
      simpa only [Ψ, u₀, hΨ0] using hΨat.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    obtain ⟨r_uniq, hr_uniq_pos, hr_uniq⟩ := Metric.mem_nhds_iff.1 hev_uniq
    have hψ_cont : ContinuousAt ψ p₀ :=
      hψW₀.continuousOn.continuousAt (hW₀.mem_nhds h0W₀)
    have hev_eta : ∀ᶠ p in 𝓝 p₀, 0 < ⟪(ψ p).1, stdLastBasis 3⟫_ℝ := by
      have hc : ContinuousAt (fun p ↦ ⟪(ψ p).1, stdLastBasis 3⟫_ℝ) p₀ :=
        (continuous_fst.continuousAt.comp hψ_cont).inner continuousAt_const
      refine hc.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds ?_)
      simpa [hψ0] using inner_pos_of_mem_hemisphere hη
    have hev_sigma1 : ∀ᶠ p in 𝓝 p₀, 0 < ⟪(ψ p).2, ω⟫_ℝ := by
      have hc : ContinuousAt (fun p ↦ ⟪(ψ p).2, ω⟫_ℝ) p₀ :=
        (continuous_snd.continuousAt.comp hψ_cont).inner continuousAt_const
      refine hc.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds ?_)
      simpa [hψ0] using inner_pos_of_mem_hemisphere hσ.1
    have hev_sigma2 : ∀ᶠ p in 𝓝 p₀,
        0 < ⟪householderReflect ν (ψ p).2, ω⟫_ℝ := by
      have hc : ContinuousAt (fun p ↦ ⟪householderReflect ν (ψ p).2, ω⟫_ℝ) p₀ :=
        ((continuous_householderReflect ν).continuousAt.comp
          (continuous_snd.continuousAt.comp hψ_cont)).inner continuousAt_const
      refine hc.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds ?_)
      simpa [hψ0] using inner_pos_of_mem_hemisphere hσ.2
    have hev_lin : ∀ᶠ p in 𝓝 p₀, ⟪(ψ p).1, cross3 (ψ p).2 ν⟫_ℝ ≠ 0 := by
      have hc0 : ContinuousAt (fun p ↦ ⟪(ψ p).1, cross3 (ψ p).2 ν⟫_ℝ) p₀ := by
        refine (continuous_fst.continuousAt.comp hψ_cont).inner ?_
        exact ((contDiff_cross3 (n := ⊤)).continuous.continuousAt.comp
          ((continuous_snd.continuousAt.comp hψ_cont).prodMk continuousAt_const))
      refine hc0.eventually (isOpen_ne.mem_nhds ?_)
      simpa [hψ0] using (triple_product_ne_zero_iff_linearIndependent η σ ν).2 hlin
    have hW₀_nhds : ∀ᶠ p in 𝓝 p₀, p ∈ W₀ := hW₀.mem_nhds h0W₀
    have hall : ∀ᶠ p in 𝓝 p₀,
        p ∈ W₀ ∧ Ψ (p, ψ p) = 0 ∧ 0 < ⟪(ψ p).1, stdLastBasis 3⟫_ℝ ∧
          0 < ⟪(ψ p).2, ω⟫_ℝ ∧ 0 < ⟪householderReflect ν (ψ p).2, ω⟫_ℝ ∧
          ⟪(ψ p).1, cross3 (ψ p).2 ν⟫_ℝ ≠ 0 :=
      hW₀_nhds.and (hev_eq.and (hev_eta.and (hev_sigma1.and (hev_sigma2.and hev_lin))))
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.1 hall
    let r : ℝ := min r₀ r_uniq
    have hr_pos : 0 < r := lt_min hr₀_pos hr_uniq_pos
    have hball_eq : Metric.ball (0 : Euc 3) r ×ˢ (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r) =
        Metric.ball p₀ r := by
      ext ⟨w, δ, ε⟩
      simp [p₀, Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    have hball_sub : Metric.ball p₀ r ⊆ W₀ := fun p hp ↦
      (hr₀ (Metric.ball_subset_ball (min_le_left _ _) hp)).1
    refine ⟨r, (fun p ↦ (ψ p).1), (fun p ↦ (ψ p).2), hr_pos, fun _ _ _ _ _ ↦ ?_⟩
    refine ⟨?_, ?_, congrArg Prod.fst hψ0, congrArg Prod.snd hψ0, ?_, ?_⟩
    · rw [hball_eq]; exact (hψW₀.mono hball_sub).fst
    · rw [hball_eq]; exact (hψW₀.mono hball_sub).snd
    · intro p hp
      rw [hball_eq] at hp
      obtain ⟨_, hΨp, hηp, hσp1, hσp2, hlinp⟩ := hr₀ (Metric.ball_subset_ball (min_le_left _ _) hp)
      have h1 : (ψ p).1 - (ψ p).2 - (η - σ + p.1 + p.2.1 • ν) = 0 := congrArg Prod.fst hΨp
      have h2 : 2 * ⟪(ψ p).2, ν⟫_ℝ - (2 * ⟪σ, ν⟫_ℝ + p.2.2 - p.2.1) = 0 :=
        congrArg (fun q ↦ q.2.1) hΨp
      have h3 : ‖(ψ p).1‖ ^ 2 - k₀ ^ 2 = 0 := congrArg (fun q ↦ q.2.2.1) hΨp
      have h4 : ‖(ψ p).2‖ ^ 2 - k₀ ^ 2 = 0 := congrArg (fun q ↦ q.2.2.2) hΨp
      have hη_norm : ‖(ψ p).1‖ = k₀ := by nlinarith [norm_nonneg (ψ p).1, sub_eq_zero.1 h3]
      have hσ_norm : ‖(ψ p).2‖ = k₀ := by nlinarith [norm_nonneg (ψ p).2, sub_eq_zero.1 h4]
      have hsub1 : (ψ p).1 - (ψ p).2 = (η - σ) + p.1 + p.2.1 • ν := sub_eq_zero.1 h1
      have hinner : 2 * ⟪(ψ p).2, ν⟫_ℝ = 2 * ⟪σ, ν⟫_ℝ + p.2.2 - p.2.1 := sub_eq_zero.1 h2
      have hsub2 : (ψ p).1 - householderReflect ν (ψ p).2 =
          (η - householderReflect ν σ) + p.1 + p.2.2 • ν := by
        rw [householderReflect_def, householderReflect_def]
        have hdiff : (ψ p).1 - ((ψ p).2 - (2 * ⟪(ψ p).2, ν⟫_ℝ) • ν) =
            ((ψ p).1 - (ψ p).2) + (2 * ⟪(ψ p).2, ν⟫_ℝ) • ν := by abel
        rw [hdiff, hsub1, hinner]; module
      refine ⟨mem_hemisphere.2 ⟨hη_norm, hηp⟩, ?_, hsub1, hsub2, ?_⟩
      · refine mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hσ_norm, hσp1⟩, ?_⟩
        exact mem_hemisphere.2 ⟨(norm_householderReflect hν _).trans hσ_norm, hσp2⟩
      · exact (triple_product_ne_zero_iff_linearIndependent (ψ p).1 (ψ p).2 ν).1 hlinp
    · intro etaTilde hEtaTilde hw
      have hmem : ((-η + etaTilde, (0 : ℝ), (0 : ℝ)), (etaTilde, σ)) ∈ Metric.ball u₀ r_uniq := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hdist1 : dist (-η + etaTilde, (0 : ℝ), (0 : ℝ)) p₀ < r_uniq := by
          change max (dist (-η + etaTilde) 0) (max (dist (0 : ℝ) 0) (dist (0 : ℝ) 0)) < r_uniq
          simp only [dist_self, max_self, dist_zero_right,
            max_eq_left (norm_nonneg (-η + etaTilde))]
          exact hw.trans_le (min_le_right _ _)
        have hdist2 : dist (etaTilde, σ) (η, σ) < r_uniq := by
          change max (dist etaTilde η) (dist σ σ) < r_uniq
          rw [dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have heq : etaTilde - η = -η + etaTilde := by abel
          rw [heq]
          exact hw.trans_le (min_le_right _ _)
        change max (dist (-η + etaTilde, (0 : ℝ), (0 : ℝ)) p₀)
          (dist (etaTilde, σ) (η, σ)) < r_uniq
        exact max_lt hdist1 hdist2
      have hΨ_sub : Ψ ((-η + etaTilde, 0, 0), (etaTilde, σ)) = 0 := by
        have hEtaTildeNorm : ‖etaTilde‖ = k₀ := norm_eq_of_mem_hemisphere hEtaTilde
        have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
        ext <;> simp [Ψ, threeDimPsi, hEtaTildeNorm, hσn]; abel
      have hpair := (hr_uniq hmem).1 hΨ_sub
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · refine ⟨1, fun _ ↦ η, fun _ ↦ σ, one_pos, fun hk₀ hν hη hσ hlin ↦ ?_⟩
    exact False.elim (hcond ⟨hk₀, hν, hη, hσ, hlin⟩)

private noncomputable def threeDimRadius (k₀ : ℝ) (ω ν η σ : Euc 3) : ℝ :=
  Classical.choose (exists_threeDimWitness k₀ ω ν η σ)

/-- Canonical open neighborhood `U ⊆ ℝ³` of `0` for the 3D implicit parameterization. -/
@[no_expose] noncomputable def threeDimNbhdU (k₀ : ℝ) (ω ν η σ : Euc 3) : Set (Euc 3) :=
  Metric.ball 0 (threeDimRadius k₀ ω ν η σ)

/-- Canonical open interval `J ⊆ ℝ` around `0` for the 3D implicit parameterization. -/
@[no_expose] noncomputable def threeDimNbhdJ (k₀ : ℝ) (ω ν η σ : Euc 3) : Set ℝ :=
  Metric.ball 0 (threeDimRadius k₀ ω ν η σ)

/-- Canonical smooth implicit map `η̂ : U × J × J → S_{e_3}` for the 3D coupling equations. -/
@[no_expose] noncomputable def threeDimEtaHat (k₀ : ℝ) (ω ν η σ : Euc 3) :
    Euc 3 × ℝ × ℝ → Euc 3 :=
  Classical.choose (Classical.choose_spec (exists_threeDimWitness k₀ ω ν η σ))

/-- Canonical smooth implicit map `σ̂ : U × J × J → Σ₂` for the 3D coupling equations. -/
@[no_expose] noncomputable def threeDimSigmaHat (k₀ : ℝ) (ω ν η σ : Euc 3) :
    Euc 3 × ℝ × ℝ → Euc 3 :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (exists_threeDimWitness k₀ ω ν η σ)))

private theorem threeDimWitness_spec (k₀ : ℝ) (ω ν η σ : Euc 3) :
    HasThreeDimWitness k₀ ω ν η σ (threeDimRadius k₀ ω ν η σ)
      (threeDimEtaHat k₀ ω ν η σ) (threeDimSigmaHat k₀ ω ν η σ) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_threeDimWitness k₀ ω ν η σ)))

theorem isOpen_threeDimNbhdU (k₀ : ℝ) (ω ν η σ : Euc 3) :
    IsOpen (threeDimNbhdU k₀ ω ν η σ) :=
  Metric.isOpen_ball

theorem zero_mem_threeDimNbhdU (k₀ : ℝ) (ω ν η σ : Euc 3) :
    (0 : Euc 3) ∈ threeDimNbhdU k₀ ω ν η σ :=
  Metric.mem_ball_self (threeDimWitness_spec k₀ ω ν η σ).1

theorem isOpen_threeDimNbhdJ (k₀ : ℝ) (ω ν η σ : Euc 3) :
    IsOpen (threeDimNbhdJ k₀ ω ν η σ) :=
  Metric.isOpen_ball

theorem zero_mem_threeDimNbhdJ (k₀ : ℝ) (ω ν η σ : Euc 3) :
    (0 : ℝ) ∈ threeDimNbhdJ k₀ ω ν η σ :=
  Metric.mem_ball_self (threeDimWitness_spec k₀ ω ν η σ).1

theorem contDiffOn_threeDimEtaHat {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) :
    ContDiffOn ℝ ⊤ (threeDimEtaHat k₀ ω ν η σ)
      (threeDimNbhdU k₀ ω ν η σ ×ˢ (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :=
  ((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).1

theorem contDiffOn_threeDimSigmaHat {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) :
    ContDiffOn ℝ ⊤ (threeDimSigmaHat k₀ ω ν η σ)
      (threeDimNbhdU k₀ ω ν η σ ×ˢ (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :=
  ((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.1

theorem threeDimEtaHat_zero {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) :
    threeDimEtaHat k₀ ω ν η σ (0, 0, 0) = η :=
  ((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.1

theorem threeDimSigmaHat_zero {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) :
    threeDimSigmaHat k₀ ω ν η σ (0, 0, 0) = σ :=
  ((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.1

theorem threeDimEtaHat_mem_hemisphere {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    threeDimEtaHat k₀ ω ν η σ p ∈ hemisphere k₀ (stdLastBasis 3) :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.1 p hp).1

theorem threeDimSigmaHat_mem_sigmaTwo {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    threeDimSigmaHat k₀ ω ν η σ p ∈ sigmaTwo k₀ ω ν :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.1 p hp).2.1

theorem threeDimEtaHat_sub_threeDimSigmaHat {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p =
      (η - σ) + p.1 + p.2.1 • ν :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.1 p hp).2.2.1

theorem threeDimEtaHat_sub_householderReflect_threeDimSigmaHat {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3))
    (hσ : σ ∈ sigmaTwo k₀ ω ν) (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    threeDimEtaHat k₀ ω ν η σ p - householderReflect ν (threeDimSigmaHat k₀ ω ν η σ p) =
      (η - householderReflect ν σ) + p.1 + p.2.2 • ν :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.1 p hp).2.2.2.1

theorem linearIndependent_threeDim_on {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    LinearIndependent ℝ ![threeDimEtaHat k₀ ω ν η σ p, threeDimSigmaHat k₀ ω ν η σ p, ν] :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.1 p hp).2.2.2.2

/-- Existence of local smooth implicit solutions `(η̂, σ̂)` solving the 3D coupling system
(`\label{lem:pointsonline}`). -/
theorem exists_smooth_implicitPair {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) :
    ∃ (U : Set (Euc 3)) (J : Set ℝ) (ηHat σHat : Euc 3 × ℝ × ℝ → Euc 3),
      IsOpen U ∧ (0 : Euc 3) ∈ U ∧ IsOpen J ∧ (0 : ℝ) ∈ J ∧
      ContDiffOn ℝ ⊤ ηHat (U ×ˢ (J ×ˢ J)) ∧ ContDiffOn ℝ ⊤ σHat (U ×ˢ (J ×ˢ J)) ∧
      ηHat (0, 0, 0) = η ∧ σHat (0, 0, 0) = σ ∧
      ∀ w ∈ U, ∀ δ ∈ J, ∀ ε ∈ J,
        ηHat (w, δ, ε) ∈ hemisphere k₀ (stdLastBasis 3) ∧
        σHat (w, δ, ε) ∈ sigmaTwo k₀ ω ν ∧
        (η - σ) + w + δ • ν = ηHat (w, δ, ε) - σHat (w, δ, ε) ∧
        (η - householderReflect ν σ) + w + ε • ν =
          ηHat (w, δ, ε) - householderReflect ν (σHat (w, δ, ε)) := by
  refine ⟨threeDimNbhdU k₀ ω ν η σ, threeDimNbhdJ k₀ ω ν η σ,
    threeDimEtaHat k₀ ω ν η σ, threeDimSigmaHat k₀ ω ν η σ,
    isOpen_threeDimNbhdU k₀ ω ν η σ, zero_mem_threeDimNbhdU k₀ ω ν η σ,
    isOpen_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ,
    contDiffOn_threeDimEtaHat hk₀ hν hη hσ hlin, contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin,
    threeDimEtaHat_zero hk₀ hν hη hσ hlin, threeDimSigmaHat_zero hk₀ hν hη hσ hlin, ?_⟩
  intro w hw δ hδ ε hε
  have hp : (w, δ, ε) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) := ⟨hw, hδ, hε⟩
  exact ⟨threeDimEtaHat_mem_hemisphere hk₀ hν hη hσ hlin hp,
    threeDimSigmaHat_mem_sigmaTwo hk₀ hν hη hσ hlin hp,
    (threeDimEtaHat_sub_threeDimSigmaHat hk₀ hν hη hσ hlin hp).symm,
    (threeDimEtaHat_sub_householderReflect_threeDimSigmaHat hk₀ hν hη hσ hlin hp).symm⟩

/-- On the fiber `(-η + etaTilde, 0, 0)`, `threeDimSigmaHat` stays constant at `σ`
(`\label{thConstantSol}`). -/
theorem threeDimSigmaHat_sub_eq {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {etaTilde : Euc 3}
    (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ threeDimNbhdU k₀ ω ν η σ) :
    threeDimSigmaHat k₀ ω ν η σ (-η + etaTilde, 0, 0) = σ :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.2 etaTilde hEtaTilde hw).2

/-- On the fiber `(-η + etaTilde, 0, 0)`, `threeDimEtaHat` equals `etaTilde`
(`\label{thConstantSol}`). -/
theorem threeDimEtaHat_sub_eq {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {etaTilde : Euc 3}
    (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ threeDimNbhdU k₀ ω ν η σ) :
    threeDimEtaHat k₀ ω ν η σ (-η + etaTilde, 0, 0) = etaTilde :=
  (((threeDimWitness_spec k₀ ω ν η σ).2 hk₀ hν hη hσ hlin).2.2.2.2.2 etaTilde hEtaTilde hw).1

/-! ### Partial derivatives and dual basis formulas (`\label{thSigma}`) -/

/-- Partial derivative `∂_ε f` of `f : Euc 3 × ℝ × ℝ → F` in the third coordinate. -/
noncomputable def partialEps {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc 3 × ℝ × ℝ → F) (p : Euc 3 × ℝ × ℝ) : F :=
  fderiv ℝ (fun e ↦ f (p.1, p.2.1, e)) p.2.2 1

theorem partialEps_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc 3 × ℝ × ℝ → F) (p : Euc 3 × ℝ × ℝ) :
    partialEps f p = fderiv ℝ (fun e ↦ f (p.1, p.2.1, e)) p.2.2 1 := rfl

/-- Partial derivative `∂_δ f` of `f : Euc 3 × ℝ × ℝ → F` in the second coordinate. -/
noncomputable def partialDelta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc 3 × ℝ × ℝ → F) (p : Euc 3 × ℝ × ℝ) : F :=
  fderiv ℝ (fun d ↦ f (p.1, d, p.2.2)) p.2.1 1

theorem partialDelta_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc 3 × ℝ × ℝ → F) (p : Euc 3 × ℝ × ℝ) :
    partialDelta f p = fderiv ℝ (fun d ↦ f (p.1, d, p.2.2)) p.2.1 1 := rfl

/-- Mixed second partial derivative `∂_{δε} f` of `f : Euc 3 × ℝ × ℝ → F`. -/
noncomputable def partialDeltaEps {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc 3 × ℝ × ℝ → F) (p : Euc 3 × ℝ × ℝ) : F :=
  partialDelta (partialEps f) p

theorem partialDeltaEps_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc 3 × ℝ × ℝ → F) (p : Euc 3 × ℝ × ℝ) :
    partialDeltaEps f p = partialDelta (partialEps f) p := rfl

/-- First dual basis vector `(b₂ × b₃) / ⟪b₁, b₂ × b₃⟫` to `(b₁, b₂, b₃)` in `Euc 3`. -/
noncomputable def dualVec₁ (b₁ b₂ b₃ : Euc 3) : Euc 3 :=
  (1 / ⟪b₁, cross3 b₂ b₃⟫_ℝ) • cross3 b₂ b₃

theorem dualVec₁_def (b₁ b₂ b₃ : Euc 3) :
    dualVec₁ b₁ b₂ b₃ = (1 / ⟪b₁, cross3 b₂ b₃⟫_ℝ) • cross3 b₂ b₃ := rfl

/-- Second dual basis vector `(b₃ × b₁) / ⟪b₂, b₃ × b₁⟫` to `(b₁, b₂, b₃)` in `Euc 3`. -/
noncomputable def dualVec₂ (b₁ b₂ b₃ : Euc 3) : Euc 3 :=
  (1 / ⟪b₂, cross3 b₃ b₁⟫_ℝ) • cross3 b₃ b₁

theorem dualVec₂_def (b₁ b₂ b₃ : Euc 3) :
    dualVec₂ b₁ b₂ b₃ = (1 / ⟪b₂, cross3 b₃ b₁⟫_ℝ) • cross3 b₃ b₁ := rfl

/-- Third dual basis vector `(b₁ × b₂) / ⟪b₃, b₁ × b₂⟫` to `(b₁, b₂, b₃)` in `Euc 3`. -/
noncomputable def dualVec₃ (b₁ b₂ b₃ : Euc 3) : Euc 3 :=
  (1 / ⟪b₃, cross3 b₁ b₂⟫_ℝ) • cross3 b₁ b₂

theorem dualVec₃_def (b₁ b₂ b₃ : Euc 3) :
    dualVec₃ b₁ b₂ b₃ = (1 / ⟪b₃, cross3 b₁ b₂⟫_ℝ) • cross3 b₁ b₂ := rfl

private theorem eq_sum_dualVec {b₁ b₂ b₃ : Euc 3} (hlin : LinearIndependent ℝ ![b₁, b₂, b₃])
    (x : Euc 3) :
    x = ⟪x, b₁⟫_ℝ • dualVec₁ b₁ b₂ b₃ + ⟪x, b₂⟫_ℝ • dualVec₂ b₁ b₂ b₃ +
      ⟪x, b₃⟫_ℝ • dualVec₃ b₁ b₂ b₃ := by
  have hdet : ⟪b₁, cross3 b₂ b₃⟫_ℝ ≠ 0 :=
    (triple_product_ne_zero_iff_linearIndependent b₁ b₂ b₃).2 hlin
  have hc3 : ⟪b₃, cross3 b₁ b₂⟫_ℝ = ⟪b₁, cross3 b₂ b₃⟫_ℝ := (inner_cross3_comm b₁ b₂ b₃).symm
  have hc2 : ⟪b₂, cross3 b₃ b₁⟫_ℝ = ⟪b₁, cross3 b₂ b₃⟫_ℝ := by
    rw [← hc3]; exact (inner_cross3_comm b₃ b₁ b₂).symm
  have hmul := congrArg ((1 / ⟪b₁, cross3 b₂ b₃⟫_ℝ) • ·) (triple_product_smul_eq b₁ b₂ b₃ x)
  rw [smul_smul, one_div_mul_cancel hdet, one_smul] at hmul
  conv_lhs => rw [hmul]
  rw [dualVec₁_def, dualVec₂_def, dualVec₃_def, hc2, hc3, smul_add, smul_add,
    smul_comm (1 / ⟪b₁, cross3 b₂ b₃⟫_ℝ), smul_comm (1 / ⟪b₁, cross3 b₂ b₃⟫_ℝ),
    smul_comm (1 / ⟪b₁, cross3 b₂ b₃⟫_ℝ)]

private theorem hasDerivAt_slice_eps {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc 3 × ℝ × ℝ → F} {S : Set (Euc 3 × ℝ × ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ f S) {p : Euc 3 × ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun e ↦ f (p.1, p.2.1, e)) (partialEps f p) p.2.2 := by
  have hfAt : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ (fun e ↦ f (p.1, p.2.1, e)) p.2.2 :=
    hfAt.comp p.2.2
      ((differentiableAt_const p.1).prodMk
        ((differentiableAt_const p.2.1).prodMk differentiableAt_id))
  rw [partialEps_def, fderiv_apply_one_eq_deriv]; exact hdiff.hasDerivAt

private theorem hasDerivAt_slice_delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc 3 × ℝ × ℝ → F} {S : Set (Euc 3 × ℝ × ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ f S) {p : Euc 3 × ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun d ↦ f (p.1, d, p.2.2)) (partialDelta f p) p.2.1 := by
  have hfAt : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ (fun d ↦ f (p.1, d, p.2.2)) p.2.1 :=
    hfAt.comp p.2.1
      ((differentiableAt_const p.1).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const p.2.2)))
  rw [partialDelta_def, fderiv_apply_one_eq_deriv]; exact hdiff.hasDerivAt

private theorem hasDerivAt_partialEps_delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc 3 × ℝ × ℝ → F} {S : Set (Euc 3 × ℝ × ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ⊤ f S) {p : Euc 3 × ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun d ↦ partialEps f (p.1, d, p.2.2)) (partialDeltaEps f p) p.2.1 := by
  have hev : partialEps f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 0, 1) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    have hqAt : DifferentiableAt ℝ f q :=
      (hf.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun e ↦ (q.1, q.2.1, e)) (0, 0, 1) q.2.2 :=
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
    have hcomp : HasDerivAt (fun e ↦ f (q.1, q.2.1, e)) (fderiv ℝ f q (0, 0, 1)) q.2.2 :=
      hqAt.hasFDerivAt.comp_hasDerivAt q.2.2 hcurve
    rw [partialEps_def, fderiv_apply_one_eq_deriv, hcomp.deriv]
  have hdiff_fd : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q (0, 0, 1)) p :=
    ((hf.contDiffAt (hS.mem_nhds hp)).hasFDerivAt_fderiv
      (by simp)).differentiableAt.clm_apply (differentiableAt_const _)
  have hdiff_pe : DifferentiableAt ℝ (partialEps f) p :=
    hdiff_fd.congr_of_eventuallyEq hev
  have hdiff_d : DifferentiableAt ℝ (fun d ↦ partialEps f (p.1, d, p.2.2)) p.2.1 := by
    change DifferentiableAt ℝ (partialEps f ∘ fun d ↦ (p.1, d, p.2.2)) p.2.1
    exact hdiff_pe.comp p.2.1
      ((differentiableAt_const p.1).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const p.2.2)))
  rw [partialDeltaEps_def, partialDelta_def, fderiv_apply_one_eq_deriv]; exact hdiff_d.hasDerivAt

private theorem thSigma_nu_projs {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    ⟪partialEps (threeDimSigmaHat k₀ ω ν η σ) p, ν⟫_ℝ = 1 / 2 ∧
      ⟪partialDelta (threeDimSigmaHat k₀ ω ν η σ) p, ν⟫_ℝ = -(1 / 2) ∧
      ⟪partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p, ν⟫_ℝ = 0 := by
  let U := threeDimNbhdU k₀ ω ν η σ
  let J := threeDimNbhdJ k₀ ω ν η σ
  let S := U ×ˢ (J ×ˢ J)
  let ηHat := threeDimEtaHat k₀ ω ν η σ
  let σHat := threeDimSigmaHat k₀ ω ν η σ
  have hS : IsOpen S := (isOpen_threeDimNbhdU k₀ ω ν η σ).prod
    ((isOpen_threeDimNbhdJ k₀ ω ν η σ).prod (isOpen_threeDimNbhdJ k₀ ω ν η σ))
  have hσ_cd : ContDiffOn ℝ ⊤ σHat S := contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin
  have hinner_nu_on : ∀ q ∈ S, ⟪σHat q, ν⟫_ℝ = ⟪σ, ν⟫_ℝ + (q.2.2 - q.2.1) / 2 := by
    intro q hq
    have hdiff1 := threeDimEtaHat_sub_threeDimSigmaHat hk₀ hν hη hσ hlin hq
    have hdiff2 := threeDimEtaHat_sub_householderReflect_threeDimSigmaHat hk₀ hν hη hσ hlin hq
    have hsub : householderReflect ν (σHat q) - σHat q =
        householderReflect ν σ - σ + (q.2.1 - q.2.2) • ν := by
      have h1 : (ηHat q - σHat q) - (ηHat q - householderReflect ν (σHat q)) =
          ((η - σ) + q.1 + q.2.1 • ν) - ((η - householderReflect ν σ) + q.1 + q.2.2 • ν) := by
        rw [hdiff1, hdiff2]
      have h2 : householderReflect ν (σHat q) - σHat q =
          (ηHat q - σHat q) - (ηHat q - householderReflect ν (σHat q)) := by abel
      rw [h2, h1]; module
    rw [householderReflect_def, householderReflect_def] at hsub
    have hvec : (-2 * ⟪σHat q, ν⟫_ℝ) • ν = (-2 * ⟪σ, ν⟫_ℝ + q.2.1 - q.2.2) • ν := by
      calc (-2 * ⟪σHat q, ν⟫_ℝ) • ν = σHat q - (2 * ⟪σHat q, ν⟫_ℝ) • ν - σHat q := by module
        _ = σ - (2 * ⟪σ, ν⟫_ℝ) • ν - σ + (q.2.1 - q.2.2) • ν := hsub
        _ = (-2 * ⟪σ, ν⟫_ℝ + q.2.1 - q.2.2) • ν := by module
    have hnu_ne : ν ≠ 0 := by intro h0; rw [h0, norm_zero] at hν; norm_num at hν
    linarith [smul_left_injective ℝ hnu_ne hvec]
  have hpe_nu : ∀ q ∈ S, ⟪partialEps σHat q, ν⟫_ℝ = 1 / 2 := by
    intro q hq
    have hderiv_lhs : HasDerivAt (fun e ↦ ⟪σHat (q.1, q.2.1, e), ν⟫_ℝ)
        ⟪partialEps σHat q, ν⟫_ℝ q.2.2 := by
      simpa using (hasDerivAt_slice_eps hS hσ_cd hq).inner ℝ (hasDerivAt_const q.2.2 ν)
    have hderiv_rhs : HasDerivAt (fun e ↦ ⟪σ, ν⟫_ℝ + (e - q.2.1) / 2) (1 / 2) q.2.2 :=
      ((((hasDerivAt_id q.2.2).sub_const q.2.1).div_const 2).const_add ⟪σ, ν⟫_ℝ).congr_deriv
        (by norm_num)
    have heq : (fun e ↦ ⟪σ, ν⟫_ℝ + (e - q.2.1) / 2) =ᶠ[𝓝 q.2.2]
        fun e ↦ ⟪σHat (q.1, q.2.1, e), ν⟫_ℝ := by
      filter_upwards [(isOpen_threeDimNbhdJ k₀ ω ν η σ).mem_nhds hq.2.2] with e he
      exact (hinner_nu_on (q.1, q.2.1, e) ⟨hq.1, hq.2.1, he⟩).symm
    exact (hderiv_lhs.congr_of_eventuallyEq heq).unique hderiv_rhs
  have hev_d : ∀ᶠ d in 𝓝 p.2.1, (p.1, d, p.2.2) ∈ S := by
    filter_upwards [(isOpen_threeDimNbhdJ k₀ ω ν η σ).mem_nhds hp.2.1] with d hd
    exact ⟨hp.1, hd, hp.2.2⟩
  refine ⟨hpe_nu p hp, ?_, ?_⟩
  · have hderiv_lhs : HasDerivAt (fun d ↦ ⟪σHat (p.1, d, p.2.2), ν⟫_ℝ)
        ⟪partialDelta σHat p, ν⟫_ℝ p.2.1 := by
      simpa using (hasDerivAt_slice_delta hS hσ_cd hp).inner ℝ (hasDerivAt_const p.2.1 ν)
    have hderiv_rhs : HasDerivAt (fun d ↦ ⟪σ, ν⟫_ℝ + (p.2.2 - d) / 2) (-(1 / 2)) p.2.1 :=
      ((((hasDerivAt_const p.2.1 p.2.2).sub (hasDerivAt_id p.2.1)).div_const 2).const_add
        ⟪σ, ν⟫_ℝ).congr_deriv (by norm_num)
    have heq : (fun d ↦ ⟪σ, ν⟫_ℝ + (p.2.2 - d) / 2) =ᶠ[𝓝 p.2.1]
        fun d ↦ ⟪σHat (p.1, d, p.2.2), ν⟫_ℝ := by
      filter_upwards [hev_d] with d hd
      exact (hinner_nu_on (p.1, d, p.2.2) hd).symm
    exact (hderiv_lhs.congr_of_eventuallyEq heq).unique hderiv_rhs
  · have hderiv_lhs : HasDerivAt (fun d ↦ ⟪partialEps σHat (p.1, d, p.2.2), ν⟫_ℝ)
        ⟪partialDeltaEps σHat p, ν⟫_ℝ p.2.1 := by
      simpa using (hasDerivAt_partialEps_delta hS hσ_cd hp).inner ℝ (hasDerivAt_const p.2.1 ν)
    have heq : (fun _ ↦ (1 / 2 : ℝ)) =ᶠ[𝓝 p.2.1]
        fun d ↦ ⟪partialEps σHat (p.1, d, p.2.2), ν⟫_ℝ := by
      filter_upwards [hev_d] with d hd
      exact (hpe_nu (p.1, d, p.2.2) hd).symm
    exact (hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const p.2.1 (1 / 2 : ℝ))

private theorem thSigma_Y_projs {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    ⟪partialEps (threeDimSigmaHat k₀ ω ν η σ) p,
        threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ = 0 ∧
      ⟪partialDelta (threeDimSigmaHat k₀ ω ν η σ) p,
        threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ =
        -⟪threeDimEtaHat k₀ ω ν η σ p, ν⟫_ℝ ∧
      ⟪partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p,
        threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ = -(1 / 2) := by
  let S := threeDimNbhdU k₀ ω ν η σ ×ˢ
    (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)
  let ηHat := threeDimEtaHat k₀ ω ν η σ
  let σHat := threeDimSigmaHat k₀ ω ν η σ
  have hS : IsOpen S := (isOpen_threeDimNbhdU k₀ ω ν η σ).prod
    ((isOpen_threeDimNbhdJ k₀ ω ν η σ).prod (isOpen_threeDimNbhdJ k₀ ω ν η σ))
  have hσ_cd : ContDiffOn ℝ ⊤ σHat S := contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin
  let Y : Euc 3 × ℝ × ℝ → Euc 3 := fun q ↦ (η - σ) + q.1 + q.2.1 • ν
  have hY_eq : ∀ q ∈ S, ηHat q - σHat q = Y q := fun q hq ↦
    threeDimEtaHat_sub_threeDimSigmaHat hk₀ hν hη hσ hlin hq
  have hY_orth : ∀ q ∈ S, 2 * ⟪σHat q, Y q⟫_ℝ + ⟪Y q, Y q⟫_ℝ = 0 := by
    intro q hq
    have hηn : ‖ηHat q‖ = k₀ :=
      norm_eq_of_mem_hemisphere (threeDimEtaHat_mem_hemisphere hk₀ hν hη hσ hlin hq)
    have hσn : ‖σHat q‖ = k₀ := norm_eq_of_mem_hemisphere
      (sigmaTwo_subset_hemisphere _ _ _ (threeDimSigmaHat_mem_sigmaTwo hk₀ hν hη hσ hlin hq))
    have hη_add : ηHat q = σHat q + Y q := by rw [← hY_eq q hq]; abel
    have hsq : ‖σHat q + Y q‖ ^ 2 = ‖σHat q‖ ^ 2 := by rw [← hη_add, hηn, hσn]
    rw [norm_add_sq_real] at hsq
    simp only [← real_inner_self_eq_norm_sq] at hsq
    linarith
  have hY_deriv_d : ∀ d : ℝ, HasDerivAt (fun t ↦ Y (p.1, t, p.2.2)) ν d := fun d ↦ by
    simpa [Y] using ((hasDerivAt_id d).smul_const ν).const_add ((η - σ) + p.1)
  have hpe_Y : ∀ q ∈ S, ⟪partialEps σHat q, Y q⟫_ℝ = 0 := by
    intro q hq
    have hderiv_lhs : HasDerivAt
        (fun e ↦ 2 * ⟪σHat (q.1, q.2.1, e), Y q⟫_ℝ + ⟪Y q, Y q⟫_ℝ)
        (2 * ⟪partialEps σHat q, Y q⟫_ℝ) q.2.2 := by
      have h1 : HasDerivAt (fun e ↦ ⟪σHat (q.1, q.2.1, e), Y q⟫_ℝ)
          ⟪partialEps σHat q, Y q⟫_ℝ q.2.2 := by
        simpa using (hasDerivAt_slice_eps hS hσ_cd hq).inner ℝ (hasDerivAt_const q.2.2 (Y q))
      exact (h1.const_mul 2).add_const ⟪Y q, Y q⟫_ℝ
    have heq : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 q.2.2]
        fun e ↦ 2 * ⟪σHat (q.1, q.2.1, e), Y q⟫_ℝ + ⟪Y q, Y q⟫_ℝ := by
      filter_upwards [(isOpen_threeDimNbhdJ k₀ ω ν η σ).mem_nhds hq.2.2] with e he
      exact (hY_orth (q.1, q.2.1, e) ⟨hq.1, hq.2.1, he⟩).symm
    linarith [(hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const q.2.2 (0 : ℝ))]
  have hev_d : ∀ᶠ d in 𝓝 p.2.1, (p.1, d, p.2.2) ∈ S := by
    filter_upwards [(isOpen_threeDimNbhdJ k₀ ω ν η σ).mem_nhds hp.2.1] with d hd
    exact ⟨hp.1, hd, hp.2.2⟩
  rw [hY_eq p hp]
  refine ⟨hpe_Y p hp, ?_, ?_⟩
  · have hderiv_lhs : HasDerivAt
        (fun d ↦ 2 * ⟪σHat (p.1, d, p.2.2), Y (p.1, d, p.2.2)⟫_ℝ +
          ⟪Y (p.1, d, p.2.2), Y (p.1, d, p.2.2)⟫_ℝ)
        (2 * (⟪σHat p, ν⟫_ℝ + ⟪partialDelta σHat p, Y p⟫_ℝ) +
          (⟪Y p, ν⟫_ℝ + ⟪ν, Y p⟫_ℝ)) p.2.1 :=
      (((hasDerivAt_slice_delta hS hσ_cd hp).inner ℝ (hY_deriv_d p.2.1)).const_mul 2).add
        ((hY_deriv_d p.2.1).inner ℝ (hY_deriv_d p.2.1))
    have heq : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 p.2.1]
        fun d ↦ 2 * ⟪σHat (p.1, d, p.2.2), Y (p.1, d, p.2.2)⟫_ℝ +
          ⟪Y (p.1, d, p.2.2), Y (p.1, d, p.2.2)⟫_ℝ := by
      filter_upwards [hev_d] with d hd
      exact (hY_orth (p.1, d, p.2.2) hd).symm
    have h0 := (hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const p.2.1 (0 : ℝ))
    have hη_add : σHat p + Y p = ηHat p := by rw [← hY_eq p hp]; abel
    have hsum : ⟪σHat p, ν⟫_ℝ + ⟪Y p, ν⟫_ℝ = ⟪ηHat p, ν⟫_ℝ := by rw [← inner_add_left, hη_add]
    have hcomm : ⟪ν, Y p⟫_ℝ = ⟪Y p, ν⟫_ℝ := real_inner_comm _ _
    linarith [h0, hsum, hcomm]
  · have hderiv_lhs : HasDerivAt
        (fun d ↦ ⟪partialEps σHat (p.1, d, p.2.2), Y (p.1, d, p.2.2)⟫_ℝ)
        (⟪partialEps σHat p, ν⟫_ℝ + ⟪partialDeltaEps σHat p, Y p⟫_ℝ) p.2.1 :=
      (hasDerivAt_partialEps_delta hS hσ_cd hp).inner ℝ (hY_deriv_d p.2.1)
    have heq : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 p.2.1]
        fun d ↦ ⟪partialEps σHat (p.1, d, p.2.2), Y (p.1, d, p.2.2)⟫_ℝ := by
      filter_upwards [hev_d] with d hd
      exact (hpe_Y (p.1, d, p.2.2) hd).symm
    have h0 := (hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const p.2.1 (0 : ℝ))
    linarith [(thSigma_nu_projs hk₀ hν hη hσ hlin hp).1]

private theorem thSigma_sigma_projs {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    ⟪partialEps (threeDimSigmaHat k₀ ω ν η σ) p, threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ = 0 ∧
      ⟪partialDelta (threeDimSigmaHat k₀ ω ν η σ) p, threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ = 0 ∧
      ⟪partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p, threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ =
        -⟪partialEps (threeDimSigmaHat k₀ ω ν η σ) p,
          partialDelta (threeDimSigmaHat k₀ ω ν η σ) p⟫_ℝ := by
  let S := threeDimNbhdU k₀ ω ν η σ ×ˢ
    (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)
  let σHat := threeDimSigmaHat k₀ ω ν η σ
  have hS : IsOpen S := (isOpen_threeDimNbhdU k₀ ω ν η σ).prod
    ((isOpen_threeDimNbhdJ k₀ ω ν η σ).prod (isOpen_threeDimNbhdJ k₀ ω ν η σ))
  have hσ_cd : ContDiffOn ℝ ⊤ σHat S := contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin
  have hnorm_sq_on : ∀ q ∈ S, ⟪σHat q, σHat q⟫_ℝ = k₀ ^ 2 := fun q hq ↦ by
    rw [real_inner_self_eq_norm_sq,
      norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _
        (threeDimSigmaHat_mem_sigmaTwo hk₀ hν hη hσ hlin hq))]
  have hpe_sigma : ∀ q ∈ S, ⟪partialEps σHat q, σHat q⟫_ℝ = 0 := by
    intro q hq
    have hderiv_lhs : HasDerivAt (fun e ↦ ⟪σHat (q.1, q.2.1, e), σHat (q.1, q.2.1, e)⟫_ℝ)
        (⟪σHat q, partialEps σHat q⟫_ℝ + ⟪partialEps σHat q, σHat q⟫_ℝ) q.2.2 :=
      (hasDerivAt_slice_eps hS hσ_cd hq).inner ℝ (hasDerivAt_slice_eps hS hσ_cd hq)
    have heq : (fun _ ↦ k₀ ^ 2) =ᶠ[𝓝 q.2.2]
        fun e ↦ ⟪σHat (q.1, q.2.1, e), σHat (q.1, q.2.1, e)⟫_ℝ := by
      filter_upwards [(isOpen_threeDimNbhdJ k₀ ω ν η σ).mem_nhds hq.2.2] with e he
      exact (hnorm_sq_on (q.1, q.2.1, e) ⟨hq.1, hq.2.1, he⟩).symm
    have h0 := (hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const q.2.2 (k₀ ^ 2))
    have hcomm : ⟪σHat q, partialEps σHat q⟫_ℝ = ⟪partialEps σHat q, σHat q⟫_ℝ :=
      real_inner_comm _ _
    linarith
  have hev_d : ∀ᶠ d in 𝓝 p.2.1, (p.1, d, p.2.2) ∈ S := by
    filter_upwards [(isOpen_threeDimNbhdJ k₀ ω ν η σ).mem_nhds hp.2.1] with d hd
    exact ⟨hp.1, hd, hp.2.2⟩
  refine ⟨hpe_sigma p hp, ?_, ?_⟩
  · have hderiv_lhs : HasDerivAt (fun d ↦ ⟪σHat (p.1, d, p.2.2), σHat (p.1, d, p.2.2)⟫_ℝ)
        (⟪σHat p, partialDelta σHat p⟫_ℝ + ⟪partialDelta σHat p, σHat p⟫_ℝ) p.2.1 :=
      (hasDerivAt_slice_delta hS hσ_cd hp).inner ℝ (hasDerivAt_slice_delta hS hσ_cd hp)
    have heq : (fun _ ↦ k₀ ^ 2) =ᶠ[𝓝 p.2.1]
        fun d ↦ ⟪σHat (p.1, d, p.2.2), σHat (p.1, d, p.2.2)⟫_ℝ := by
      filter_upwards [hev_d] with d hd
      exact (hnorm_sq_on (p.1, d, p.2.2) hd).symm
    have h0 := (hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const p.2.1 (k₀ ^ 2))
    have hcomm : ⟪σHat p, partialDelta σHat p⟫_ℝ = ⟪partialDelta σHat p, σHat p⟫_ℝ :=
      real_inner_comm _ _
    linarith
  · have hderiv_lhs : HasDerivAt
        (fun d ↦ ⟪partialEps σHat (p.1, d, p.2.2), σHat (p.1, d, p.2.2)⟫_ℝ)
        (⟪partialEps σHat p, partialDelta σHat p⟫_ℝ +
          ⟪partialDeltaEps σHat p, σHat p⟫_ℝ) p.2.1 :=
      (hasDerivAt_partialEps_delta hS hσ_cd hp).inner ℝ (hasDerivAt_slice_delta hS hσ_cd hp)
    have heq : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 p.2.1]
        fun d ↦ ⟪partialEps σHat (p.1, d, p.2.2), σHat (p.1, d, p.2.2)⟫_ℝ := by
      filter_upwards [hev_d] with d hd
      exact (hpe_sigma (p.1, d, p.2.2) hd).symm
    linarith [(hderiv_lhs.congr_of_eventuallyEq heq).unique (hasDerivAt_const p.2.1 (0 : ℝ))]

/-- First and mixed second partial derivatives of `threeDimSigmaHat` on `U × (J × J)` in terms of
the dual basis `(v₁, v₂, v₃)` to `(ν, η̂ - σ̂, σ̂)` (`\label{thSigma}`). -/
theorem thSigma {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {p : Euc 3 × ℝ × ℝ}
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    partialEps (threeDimSigmaHat k₀ ω ν η σ) p =
        (1 / 2 : ℝ) •
          dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
            (threeDimSigmaHat k₀ ω ν η σ p) ∧
      partialDelta (threeDimSigmaHat k₀ ω ν η σ) p =
        (-(1 / 2 : ℝ)) •
            dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
              (threeDimSigmaHat k₀ ω ν η σ p) -
          ⟪threeDimEtaHat k₀ ω ν η σ p, ν⟫_ℝ •
            dualVec₂ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
              (threeDimSigmaHat k₀ ω ν η σ p) ∧
      partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p =
        (-(1 / 2 : ℝ)) •
            dualVec₂ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
              (threeDimSigmaHat k₀ ω ν η σ p) +
          ((1 / 4 : ℝ) *
              ‖dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
                (threeDimSigmaHat k₀ ω ν η σ p)‖ ^ 2 +
            (1 / 2 : ℝ) * ⟪threeDimEtaHat k₀ ω ν η σ p, ν⟫_ℝ *
              ⟪dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
                  (threeDimSigmaHat k₀ ω ν η σ p),
                dualVec₂ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
                  (threeDimSigmaHat k₀ ω ν η σ p)⟫_ℝ) •
            dualVec₃ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
              (threeDimSigmaHat k₀ ω ν η σ p) := by
  obtain ⟨hpe_nu, hpd_nu, hpde_nu⟩ := thSigma_nu_projs hk₀ hν hη hσ hlin hp
  obtain ⟨hpe_Y, hpd_Y, hpde_Y⟩ := thSigma_Y_projs hk₀ hν hη hσ hlin hp
  obtain ⟨hpe_s, hpd_s, hpde_s⟩ := thSigma_sigma_projs hk₀ hν hη hσ hlin hp
  have hlin_p : LinearIndependent ℝ ![ν,
      threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p,
      threeDimSigmaHat k₀ ω ν η σ p] := by
    rw [← triple_product_ne_zero_iff_linearIndependent]
    have htriple : ⟪ν, cross3 (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
        (threeDimSigmaHat k₀ ω ν η σ p)⟫_ℝ =
        ⟪threeDimEtaHat k₀ ω ν η σ p, cross3 (threeDimSigmaHat k₀ ω ν η σ p) ν⟫_ℝ := by
      rw [cross3_sub_left, cross3_self, sub_zero, inner_cross3_comm, inner_cross3_comm]
    rw [htriple, triple_product_ne_zero_iff_linearIndependent]
    exact linearIndependent_threeDim_on hk₀ hν hη hσ hlin hp
  have heps : partialEps (threeDimSigmaHat k₀ ω ν η σ) p =
      (1 / 2 : ℝ) • dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
        (threeDimSigmaHat k₀ ω ν η σ p) := by
    conv_lhs => rw [eq_sum_dualVec hlin_p (partialEps (threeDimSigmaHat k₀ ω ν η σ) p)]
    rw [hpe_nu, hpe_Y, hpe_s, zero_smul, zero_smul, add_zero, add_zero]
  have hdelta : partialDelta (threeDimSigmaHat k₀ ω ν η σ) p =
      (-(1 / 2 : ℝ)) • dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
          (threeDimSigmaHat k₀ ω ν η σ p) -
        ⟪threeDimEtaHat k₀ ω ν η σ p, ν⟫_ℝ •
          dualVec₂ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
            (threeDimSigmaHat k₀ ω ν η σ p) := by
    conv_lhs => rw [eq_sum_dualVec hlin_p (partialDelta (threeDimSigmaHat k₀ ω ν η σ) p)]
    rw [hpd_nu, hpd_Y, hpd_s, zero_smul, add_zero]; module
  refine ⟨heps, hdelta, ?_⟩
  have hpde_s' : ⟪partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p,
      threeDimSigmaHat k₀ ω ν η σ p⟫_ℝ =
      (1 / 4 : ℝ) * ‖dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
          (threeDimSigmaHat k₀ ω ν η σ p)‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪threeDimEtaHat k₀ ω ν η σ p, ν⟫_ℝ *
          ⟪dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
              (threeDimSigmaHat k₀ ω ν η σ p),
            dualVec₂ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
              (threeDimSigmaHat k₀ ω ν η σ p)⟫_ℝ := by
    rw [hpde_s, heps, hdelta, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  conv_lhs => rw [eq_sum_dualVec hlin_p (partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p)]
  rw [hpde_nu, zero_smul, zero_add, hpde_Y, hpde_s']

/-! ### Simplified derivative formulas at `(-η + etaTilde, 0, 0)` (`\label{thSigmaSimple}`) -/

/-- Coefficient `μ(etaTilde) = 1 / ⟪ν × etaTilde, σ⟫` (`\label{eqMu}`). -/
noncomputable def coeffMu (ν σ etaTilde : Euc 3) : ℝ :=
  1 / ⟪cross3 ν etaTilde, σ⟫_ℝ

theorem coeffMu_def (ν σ etaTilde : Euc 3) :
    coeffMu ν σ etaTilde = 1 / ⟪cross3 ν etaTilde, σ⟫_ℝ := rfl

/-- Coefficient
`γ(etaTilde) = (1 / ‖σ‖²) (⟪etaTilde, ν⟫ ⟪etaTilde × σ, ν × σ⟫ - (1/2) ‖etaTilde × σ‖²)`
(`\label{eqGamma}`). -/
noncomputable def coeffGamma (ν σ etaTilde : Euc 3) : ℝ :=
  (1 / ‖σ‖ ^ 2) *
    (⟪etaTilde, ν⟫_ℝ * ⟪cross3 etaTilde σ, cross3 ν σ⟫_ℝ - (1 / 2 : ℝ) * ‖cross3 etaTilde σ‖ ^ 2)

theorem coeffGamma_def (ν σ etaTilde : Euc 3) :
    coeffGamma ν σ etaTilde =
      (1 / ‖σ‖ ^ 2) *
        (⟪etaTilde, ν⟫_ℝ * ⟪cross3 etaTilde σ, cross3 ν σ⟫_ℝ -
          (1 / 2 : ℝ) * ‖cross3 etaTilde σ‖ ^ 2) := rfl

/-- Coefficient `α(etaTilde) = ⟪σ, ν⟫ γ(etaTilde)` (`\label{eqAlpha}`). -/
noncomputable def coeffAlpha (ν σ etaTilde : Euc 3) : ℝ :=
  ⟪σ, ν⟫_ℝ * coeffGamma ν σ etaTilde

theorem coeffAlpha_def (ν σ etaTilde : Euc 3) :
    coeffAlpha ν σ etaTilde = ⟪σ, ν⟫_ℝ * coeffGamma ν σ etaTilde := rfl

/-- Coefficient `β(etaTilde) = 1 / μ(etaTilde)² - (⟪σ, etaTilde⟫ - k₀²) γ(etaTilde)`
(`\label{eqBeta}`). -/
noncomputable def coeffBeta (k₀ : ℝ) (ν σ etaTilde : Euc 3) : ℝ :=
  1 / coeffMu ν σ etaTilde ^ 2 - (⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) * coeffGamma ν σ etaTilde

theorem coeffBeta_def (k₀ : ℝ) (ν σ etaTilde : Euc 3) :
    coeffBeta k₀ ν σ etaTilde =
      1 / coeffMu ν σ etaTilde ^ 2 - (⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) * coeffGamma ν σ etaTilde := rfl

private theorem norm_sq_smul_piProj_cross3 (σ ν etaTilde : Euc 3) :
    ‖σ‖ ^ 2 • piProj σ (cross3 ν etaTilde) =
      ⟪σ, etaTilde⟫_ℝ • cross3 ν σ - ⟪σ, ν⟫_ℝ • cross3 etaTilde σ := by
  by_cases hσ : σ = 0
  · simp [hσ]
  · have hσ_sq : ‖σ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hσ)
    have h1 : cross3 σ (cross3 (cross3 ν etaTilde) σ) = ‖σ‖ ^ 2 • piProj σ (cross3 ν etaTilde) := by
      rw [cross3_cross3_right, real_inner_self_eq_norm_sq, piProj_def, smul_sub, smul_smul,
        mul_div_cancel₀ _ hσ_sq, real_inner_comm σ (cross3 ν etaTilde)]
    have h2 : cross3 σ (cross3 (cross3 ν etaTilde) σ) =
        ⟪σ, etaTilde⟫_ℝ • cross3 ν σ - ⟪σ, ν⟫_ℝ • cross3 etaTilde σ := by
      rw [cross3_cross3_left, cross3_sub_right, cross3_smul_right, cross3_smul_right,
        real_inner_comm ν σ, real_inner_comm etaTilde σ, cross3_anticomm σ etaTilde,
        cross3_anticomm σ ν, smul_neg, smul_neg]
      module
    rw [← h1, h2]

private theorem dualVec_at_sub {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {etaTilde : Euc 3}
    (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ threeDimNbhdU k₀ ω ν η σ) :
    let p := (-η + etaTilde, (0 : ℝ), (0 : ℝ))
    let v₁ := dualVec₁ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
      (threeDimSigmaHat k₀ ω ν η σ p)
    let v₂ := dualVec₂ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
      (threeDimSigmaHat k₀ ω ν η σ p)
    let v₃ := dualVec₃ ν (threeDimEtaHat k₀ ω ν η σ p - threeDimSigmaHat k₀ ω ν η σ p)
      (threeDimSigmaHat k₀ ω ν η σ p)
    v₁ = coeffMu ν σ etaTilde • cross3 etaTilde σ ∧
      v₂ = -coeffMu ν σ etaTilde • cross3 ν σ ∧
      v₃ = coeffMu ν σ etaTilde • cross3 ν (etaTilde - σ) := by
  have hη_eq := threeDimEtaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hw
  have hσ_eq := threeDimSigmaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hw
  have hd1 : ⟪ν, cross3 etaTilde σ⟫_ℝ = ⟪cross3 ν etaTilde, σ⟫_ℝ := by
    rw [inner_cross3_comm, real_inner_comm]
  have hd2 : ⟪etaTilde - σ, cross3 σ ν⟫_ℝ = ⟪cross3 ν etaTilde, σ⟫_ℝ := by
    rw [inner_sub_left, inner_cross3_left, sub_zero, inner_cross3_comm, hd1]
  have hd3 : ⟪σ, cross3 ν (etaTilde - σ)⟫_ℝ = ⟪cross3 ν etaTilde, σ⟫_ℝ := by
    rw [cross3_sub_right, inner_sub_right, inner_cross3_right, sub_zero, real_inner_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [dualVec₁_def, hη_eq, hσ_eq, cross3_sub_left, cross3_self, sub_zero, hd1,
      coeffMu_def]
  · rw [dualVec₂_def, hη_eq, hσ_eq, hd2, cross3_anticomm σ ν, smul_neg, neg_smul, coeffMu_def]
  · simp only [dualVec₃_def, hη_eq, hσ_eq, hd3, coeffMu_def]

/-- Simplified first `ε`-derivative of `σ̂` at `(-η + etaTilde, 0, 0)`
(`\label{thSigmaSimple}`). -/
theorem partialEps_threeDimSigmaHat_eq {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {etaTilde : Euc 3}
    (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ threeDimNbhdU k₀ ω ν η σ) :
    partialEps (threeDimSigmaHat k₀ ω ν η σ) (-η + etaTilde, 0, 0) =
      ((1 / 2 : ℝ) * coeffMu ν σ etaTilde) • cross3 etaTilde σ := by
  have hp : (-η + etaTilde, (0 : ℝ), (0 : ℝ)) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) :=
    ⟨hw, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
  have hts := (thSigma hk₀ hν hη hσ hlin hp).1
  have hv := (dualVec_at_sub hk₀ hν hη hσ hlin hEtaTilde hw).1
  rw [hts, hv, smul_smul]

/-- Simplified first `δ`-derivative of `σ̂` at `(-η + etaTilde, 0, 0)` (`\label{thSigmaSimple}`).
Note: `appendix.tex` line 168 prints `- μ(η') ⟪η', ν⟫ (ν × σ)`; the true sign on the second term
is `+` because `v₂(η') = -μ(η') (ν × σ)`. -/
theorem partialDelta_threeDimSigmaHat_eq {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {etaTilde : Euc 3}
    (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ threeDimNbhdU k₀ ω ν η σ) :
    partialDelta (threeDimSigmaHat k₀ ω ν η σ) (-η + etaTilde, 0, 0) =
      (-(1 / 2 : ℝ) * coeffMu ν σ etaTilde) • cross3 etaTilde σ +
        (coeffMu ν σ etaTilde * ⟪etaTilde, ν⟫_ℝ) • cross3 ν σ := by
  have hp : (-η + etaTilde, (0 : ℝ), (0 : ℝ)) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) :=
    ⟨hw, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
  have hts := (thSigma hk₀ hν hη hσ hlin hp).2.1
  have hη_eq := threeDimEtaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hw
  obtain ⟨hv1, hv2, _⟩ := dualVec_at_sub hk₀ hν hη hσ hlin hEtaTilde hw
  rw [hts, hv1, hv2, hη_eq]
  module

/-- Orthogonal projection of the mixed derivative `∂_{δε} σ̂(-η + etaTilde, 0, 0)` onto `σ^⊥`
(`\label{thSigmaSimple}`). -/
theorem piProj_partialDeltaEps_threeDimSigmaHat_eq {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {etaTilde : Euc 3}
    (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ threeDimNbhdU k₀ ω ν η σ) :
    piProj σ (partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) (-η + etaTilde, 0, 0)) =
      ((1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 3) •
        (coeffAlpha ν σ etaTilde • cross3 etaTilde σ +
          coeffBeta k₀ ν σ etaTilde • cross3 ν σ) := by
  have hp : (-η + etaTilde, (0 : ℝ), (0 : ℝ)) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) :=
    ⟨hw, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
  have hts := (thSigma hk₀ hν hη hσ hlin hp).2.2
  have hη_eq := threeDimEtaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hw
  have hσ_eq := threeDimSigmaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hw
  obtain ⟨hv1, hv2, hv3⟩ := dualVec_at_sub hk₀ hν hη hσ hlin hEtaTilde hw
  have hlin_p := linearIndependent_threeDim_on hk₀ hν hη hσ hlin hp
  rw [hη_eq, hσ_eq] at hlin_p
  have htriple : ⟪cross3 ν etaTilde, σ⟫_ℝ ≠ 0 := by
    rw [real_inner_comm]
    have hperm : ⟪σ, cross3 ν etaTilde⟫_ℝ = ⟪etaTilde, cross3 σ ν⟫_ℝ :=
      inner_cross3_comm σ ν etaTilde
    rw [hperm]
    exact (triple_product_ne_zero_iff_linearIndependent etaTilde σ ν).2 hlin_p
  have hmu_ne : coeffMu ν σ etaTilde ≠ 0 := by rw [coeffMu_def]; exact one_div_ne_zero htriple
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hk0_sq_ne : k₀ ^ 2 ≠ 0 := pow_ne_zero 2 hk₀.ne'
  have hpi_lin : ∀ a b : ℝ, ∀ x y : Euc 3,
      piProj σ (a • x + b • y) = a • piProj σ x + b • piProj σ y := by
    intro a b x y; simp only [piProj_def, inner_add_left, real_inner_smul_left]; module
  have hpi_v2 : piProj σ (cross3 ν σ) = cross3 ν σ :=
    piProj_eq_self_of_inner_eq_zero (inner_cross3_self_right ν σ)
  have hpi_cross : piProj σ (cross3 ν etaTilde) =
      (1 / k₀ ^ 2) • (⟪σ, etaTilde⟫_ℝ • cross3 ν σ - ⟪σ, ν⟫_ℝ • cross3 etaTilde σ) := by
    have hnorm := norm_sq_smul_piProj_cross3 σ ν etaTilde
    rw [hσ_norm] at hnorm
    calc piProj σ (cross3 ν etaTilde) = (1 / k₀ ^ 2) • (k₀ ^ 2 • piProj σ (cross3 ν etaTilde)) := by
          rw [smul_smul, one_div_mul_cancel hk0_sq_ne, one_smul]
      _ = (1 / k₀ ^ 2) • (⟪σ, etaTilde⟫_ℝ • cross3 ν σ - ⟪σ, ν⟫_ℝ • cross3 etaTilde σ) := by
          rw [hnorm]
  have hpi_v3 : piProj σ (cross3 ν (etaTilde - σ)) =
      (1 / k₀ ^ 2) • ((⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) • cross3 ν σ - ⟪σ, ν⟫_ℝ • cross3 etaTilde σ) := by
    have hsub : piProj σ (cross3 ν (etaTilde - σ)) =
        piProj σ (cross3 ν etaTilde) - piProj σ (cross3 ν σ) := by
      rw [cross3_sub_right]
      conv_lhs =>
        arg 2
        rw [sub_eq_add_neg, ← one_smul ℝ (cross3 ν etaTilde), ← neg_one_smul ℝ (cross3 ν σ)]
      rw [hpi_lin, one_smul, neg_one_smul, sub_eq_add_neg]
    rw [hsub, hpi_cross, hpi_v2]
    have hk_eq : cross3 ν σ = (1 / k₀ ^ 2) • (k₀ ^ 2 • cross3 ν σ) := by
      rw [smul_smul, one_div_mul_cancel hk0_sq_ne, one_smul]
    conv_lhs => rhs; rw [hk_eq]
    rw [← smul_sub]
    congr 1; module
  have hcoeff_v3 : (1 / 4 : ℝ) * ‖coeffMu ν σ etaTilde • cross3 etaTilde σ‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪etaTilde, ν⟫_ℝ *
        ⟪coeffMu ν σ etaTilde • cross3 etaTilde σ, -coeffMu ν σ etaTilde • cross3 ν σ⟫_ℝ =
      -(1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 2 * k₀ ^ 2 * coeffGamma ν σ etaTilde := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right, coeffGamma_def, hσ_norm]
    field_simp [hk₀.ne']; ring
  rw [hts, hv1, hv2, hv3, hη_eq, hpi_lin]
  have hpi_neg : piProj σ (-coeffMu ν σ etaTilde • cross3 ν σ) =
      -coeffMu ν σ etaTilde • cross3 ν σ := by
    rw [piProj_def, real_inner_smul_left, inner_cross3_self_right, mul_zero, zero_div,
      zero_smul, sub_zero]
  have hpi_smul3 : piProj σ (coeffMu ν σ etaTilde • cross3 ν (etaTilde - σ)) =
      coeffMu ν σ etaTilde • piProj σ (cross3 ν (etaTilde - σ)) := by
    simp only [piProj_def, real_inner_smul_left]; module
  rw [hpi_neg, hpi_smul3, hpi_v3, hcoeff_v3, coeffAlpha_def, coeffBeta_def]
  have hmu_sq : coeffMu ν σ etaTilde =
      coeffMu ν σ etaTilde ^ 3 * (1 / coeffMu ν σ etaTilde ^ 2) := by
    field_simp [hmu_ne]
  have hstep1 : (-(1 / 2 : ℝ)) • (-coeffMu ν σ etaTilde • cross3 ν σ) +
      (-(1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 2 * k₀ ^ 2 * coeffGamma ν σ etaTilde) •
        (coeffMu ν σ etaTilde • ((1 / k₀ ^ 2) •
          ((⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) • cross3 ν σ - ⟪σ, ν⟫_ℝ • cross3 etaTilde σ))) =
      ((1 / 2 : ℝ) * coeffMu ν σ etaTilde) • cross3 ν σ +
        ((1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 3) •
          ((⟪σ, ν⟫_ℝ * coeffGamma ν σ etaTilde) • cross3 etaTilde σ -
            ((⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) * coeffGamma ν σ etaTilde) • cross3 ν σ) := by
    simp only [smul_sub, smul_smul, ← mul_assoc]
    have hc1 : -(1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 2 * k₀ ^ 2 * coeffGamma ν σ etaTilde *
        coeffMu ν σ etaTilde * (1 / k₀ ^ 2) * (⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) =
        -((1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 3 *
          ((⟪σ, etaTilde⟫_ℝ - k₀ ^ 2) * coeffGamma ν σ etaTilde)) := by
      field_simp [hk₀.ne']
    have hc2 : -(1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 2 * k₀ ^ 2 * coeffGamma ν σ etaTilde *
        coeffMu ν σ etaTilde * (1 / k₀ ^ 2) * ⟪σ, ν⟫_ℝ =
        -((1 / 2 : ℝ) * coeffMu ν σ etaTilde ^ 3 * (⟪σ, ν⟫_ℝ * coeffGamma ν σ etaTilde)) := by
      field_simp [hk₀.ne']
    rw [hc1, hc2]; module
  rw [hstep1]
  conv_lhs => lhs; rw [hmu_sq]
  module

/-! ### Orthogonal basis coordinates and coefficient expressions (`\label{thCoeff}`) -/

/-- First coordinate `η'₁ = ⟪η', σ⟫ / ‖σ‖²` of `η'` in the orthogonal basis
`(σ, (ν × σ)/‖ν × σ‖², (σ × (ν × σ))/‖ν × σ‖²)`. -/
noncomputable def etaCoord₁ (σ etaTilde : Euc 3) : ℝ := ⟪etaTilde, σ⟫_ℝ / ‖σ‖ ^ 2

theorem etaCoord₁_def (σ etaTilde : Euc 3) :
    etaCoord₁ σ etaTilde = ⟪etaTilde, σ⟫_ℝ / ‖σ‖ ^ 2 := rfl

/-- Second coordinate `η'₂ = ⟪η', ν × σ⟫` of `η'` in the orthogonal basis
`(σ, (ν × σ)/‖ν × σ‖², (σ × (ν × σ))/‖ν × σ‖²)`. -/
noncomputable def etaCoord₂ (ν σ etaTilde : Euc 3) : ℝ := ⟪etaTilde, cross3 ν σ⟫_ℝ

theorem etaCoord₂_def (ν σ etaTilde : Euc 3) :
    etaCoord₂ ν σ etaTilde = ⟪etaTilde, cross3 ν σ⟫_ℝ := rfl

/-- Third coordinate `η'₃ = ⟪η', σ × (ν × σ)⟫ / ‖σ‖²` of `η'` in the orthogonal basis
`(σ, (ν × σ)/‖ν × σ‖², (σ × (ν × σ))/‖ν × σ‖²)`. -/
noncomputable def etaCoord₃ (ν σ etaTilde : Euc 3) : ℝ :=
  ⟪etaTilde, cross3 σ (cross3 ν σ)⟫_ℝ / ‖σ‖ ^ 2

theorem etaCoord₃_def (ν σ etaTilde : Euc 3) :
    etaCoord₃ ν σ etaTilde = ⟪etaTilde, cross3 σ (cross3 ν σ)⟫_ℝ / ‖σ‖ ^ 2 := rfl

/-- Basis expansion of `etaTilde` in `(σ, (ν × σ)/‖ν × σ‖², (σ × (ν × σ))/‖ν × σ‖²)`
(`\label{eq:etaBasis}`, `\label{thCoeff}`). -/
theorem eq_etaCoord_sum {ν σ : Euc 3} (hcross : cross3 ν σ ≠ 0) (etaTilde : Euc 3) :
    etaTilde = etaCoord₁ σ etaTilde • σ +
      etaCoord₂ ν σ etaTilde • ((1 / ‖cross3 ν σ‖ ^ 2) • cross3 ν σ) +
      etaCoord₃ ν σ etaTilde • ((1 / ‖cross3 ν σ‖ ^ 2) • cross3 σ (cross3 ν σ)) := by
  have hσ_ne : σ ≠ 0 := by intro h0; apply hcross; simp [h0]
  have hσ_sq : ‖σ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hσ_ne)
  have hc_sq : ‖cross3 ν σ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hcross)
  have hb23 : cross3 (cross3 ν σ) (cross3 σ (cross3 ν σ)) = ‖cross3 ν σ‖ ^ 2 • σ := by
    have hccc : crossProduct (crossProduct (WithLp.ofLp ν) (WithLp.ofLp σ))
        (crossProduct (crossProduct (WithLp.ofLp ν) (WithLp.ofLp σ)) (WithLp.ofLp σ)) =
        (WithLp.ofLp ν ⬝ᵥ crossProduct (crossProduct (WithLp.ofLp ν) (WithLp.ofLp σ))
          (WithLp.ofLp σ)) • WithLp.ofLp σ :=
      TauCeti.cross_cross_cross_eq_smul _ _ _
    have hdot : -(WithLp.ofLp ν ⬝ᵥ crossProduct (crossProduct (WithLp.ofLp ν) (WithLp.ofLp σ))
        (WithLp.ofLp σ)) = ‖cross3 ν σ‖ ^ 2 := by
      rw [← dotProduct_neg, cross_anticomm, ← triple_product_permutation,
        ← real_inner_self_eq_norm_sq, real_inner_eq_dotProduct_three, cross3_def,
        WithLp.ofLp_toLp]
    rw [cross3_anticomm σ (cross3 ν σ), cross3_neg_right]
    ext i
    change -(crossProduct (crossProduct (WithLp.ofLp ν) (WithLp.ofLp σ))
      (crossProduct (crossProduct (WithLp.ofLp ν) (WithLp.ofLp σ)) (WithLp.ofLp σ)) i) =
      ‖cross3 ν σ‖ ^ 2 * σ i
    rw [hccc, Pi.smul_apply, smul_eq_mul, ← neg_mul, hdot]
  have hb31 : cross3 (cross3 σ (cross3 ν σ)) σ = ‖σ‖ ^ 2 • cross3 ν σ := by
    rw [cross3_cross3_left, real_inner_self_eq_norm_sq, inner_cross3_self_right, zero_smul,
      sub_zero]
  have htp : ⟪σ, cross3 (cross3 ν σ) (cross3 σ (cross3 ν σ))⟫_ℝ = ‖cross3 ν σ‖ ^ 2 * ‖σ‖ ^ 2 := by
    rw [hb23, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hexp := triple_product_smul_eq σ (cross3 ν σ) (cross3 σ (cross3 ν σ)) etaTilde
  rw [htp, hb23, hb31] at hexp
  have hmul := congrArg ((1 / (‖cross3 ν σ‖ ^ 2 * ‖σ‖ ^ 2)) • ·) hexp
  have hprod_ne : ‖cross3 ν σ‖ ^ 2 * ‖σ‖ ^ 2 ≠ 0 := mul_ne_zero hc_sq hσ_sq
  rw [smul_smul, one_div_mul_cancel hprod_ne, one_smul] at hmul
  conv_lhs => rw [hmul]
  rw [etaCoord₁_def, etaCoord₂_def, etaCoord₃_def]
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1
    · congr 1; field_simp [hc_sq, hσ_sq]
    · congr 1; field_simp [hc_sq, hσ_sq]
  · congr 1; field_simp [hc_sq, hσ_sq]

/-- Coordinate identity `⟪etaTilde, ν⟫ = η'₁ ⟪σ, ν⟫ + η'₃`
(`\label{eqEtaNu}`, `\label{thCoeff}`). -/
theorem inner_eta_nu_eq_etaCoord {k₀ : ℝ} (hk₀ : 0 < k₀) {ν σ : Euc 3} (hσ : ‖σ‖ = k₀)
    (etaTilde : Euc 3) :
    ⟪etaTilde, ν⟫_ℝ = etaCoord₁ σ etaTilde * ⟪σ, ν⟫_ℝ + etaCoord₃ ν σ etaTilde := by
  have hk_sq : k₀ ^ 2 ≠ 0 := pow_ne_zero 2 hk₀.ne'
  rw [etaCoord₁_def, etaCoord₃_def, cross3_cross3_right, real_inner_self_eq_norm_sq, hσ,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  field_simp [hk_sq]; ring

/-- Expression for `etaTilde × σ` in the orthogonal basis (`\label{thCoeff}`). -/
theorem cross3_eta_sigma_eq_etaCoord {k₀ : ℝ} {ν σ : Euc 3} (hσ : ‖σ‖ = k₀)
    (hcross : cross3 ν σ ≠ 0) (etaTilde : Euc 3) :
    cross3 etaTilde σ =
      (-etaCoord₂ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2) • cross3 σ (cross3 ν σ) +
        (k₀ ^ 2 * etaCoord₃ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2) • cross3 ν σ := by
  conv_lhs => rw [eq_etaCoord_sum hcross etaTilde]
  rw [cross3_add_left, cross3_add_left, cross3_smul_left, cross3_self, smul_zero, zero_add,
    cross3_smul_left, cross3_smul_left, cross3_smul_left, cross3_smul_left,
    cross3_anticomm (cross3 ν σ) σ, cross3_cross3_left, real_inner_self_eq_norm_sq,
    inner_cross3_self_right, zero_smul, sub_zero, hσ]
  simp only [smul_neg, smul_smul, ← neg_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Coordinate expression `μ(etaTilde) = -1 / η'₂` (`\label{thCoeff}`). -/
theorem coeffMu_eq_etaCoord (ν σ etaTilde : Euc 3) :
    coeffMu ν σ etaTilde = -1 / etaCoord₂ ν σ etaTilde := by
  have h1 : ⟪cross3 ν etaTilde, σ⟫_ℝ = -⟪etaTilde, cross3 ν σ⟫_ℝ := by
    have hcomm : ⟪cross3 ν etaTilde, σ⟫_ℝ = ⟪σ, cross3 ν etaTilde⟫_ℝ := real_inner_comm _ _
    rw [hcomm, inner_cross3_comm σ ν etaTilde, cross3_anticomm σ ν, inner_neg_right]
  rw [coeffMu_def, etaCoord₂_def, h1]; ring

/-- Coordinate expression for `γ(etaTilde)` (`\label{thCoeff}`). -/
theorem coeffGamma_eq_etaCoord {k₀ : ℝ} (hk₀ : 0 < k₀) {ν σ : Euc 3} (hσ : ‖σ‖ = k₀)
    (hcross : cross3 ν σ ≠ 0) (etaTilde : Euc 3) :
    coeffGamma ν σ etaTilde =
      ⟪σ, ν⟫_ℝ * etaCoord₁ σ etaTilde * etaCoord₃ ν σ etaTilde -
        etaCoord₂ ν σ etaTilde ^ 2 / (2 * ‖cross3 ν σ‖ ^ 2) +
        (1 - k₀ ^ 2 / (2 * ‖cross3 ν σ‖ ^ 2)) * etaCoord₃ ν σ etaTilde ^ 2 := by
  have hk_sq : k₀ ^ 2 ≠ 0 := pow_ne_zero 2 hk₀.ne'
  have hc_sq : ‖cross3 ν σ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hcross)
  have hinner_cross : ⟪cross3 etaTilde σ, cross3 ν σ⟫_ℝ = k₀ ^ 2 * etaCoord₃ ν σ etaTilde := by
    rw [etaCoord₃_def, hσ, mul_div_cancel₀ _ hk_sq, cross3_cross3_right,
      real_inner_self_eq_norm_sq, hσ, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, inner_cross3_cross3, real_inner_self_eq_norm_sq, hσ]
    ring
  have hnorm_cross : ‖cross3 etaTilde σ‖ ^ 2 =
      k₀ ^ 2 * etaCoord₂ ν σ etaTilde ^ 2 / ‖cross3 ν σ‖ ^ 2 +
        k₀ ^ 4 * etaCoord₃ ν σ etaTilde ^ 2 / ‖cross3 ν σ‖ ^ 2 := by
    rw [cross3_eta_sigma_eq_etaCoord hσ hcross etaTilde, ← real_inner_self_eq_norm_sq]
    have horth1 : ⟪cross3 σ (cross3 ν σ), cross3 ν σ⟫_ℝ = 0 := inner_cross3_self_right _ _
    have horth2 : ⟪cross3 ν σ, cross3 σ (cross3 ν σ)⟫_ℝ = 0 := inner_cross3_right _ _
    have hnorm3 : ‖cross3 σ (cross3 ν σ)‖ ^ 2 = k₀ ^ 2 * ‖cross3 ν σ‖ ^ 2 := by
      simp [norm_cross3_sq, hσ]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      horth1, horth2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm3]
    field_simp [hc_sq]; ring
  rw [coeffGamma_def, hσ, inner_eta_nu_eq_etaCoord hk₀ hσ etaTilde, hinner_cross, hnorm_cross]
  field_simp [hk_sq, hc_sq]; ring

/-- Coordinate expression `α(etaTilde) = ⟪σ, ν⟫ γ(etaTilde)` (`\label{thCoeff}`). -/
theorem coeffAlpha_eq_etaCoord {k₀ : ℝ} (hk₀ : 0 < k₀) {ν σ : Euc 3} (hσ : ‖σ‖ = k₀)
    (hcross : cross3 ν σ ≠ 0) (etaTilde : Euc 3) :
    coeffAlpha ν σ etaTilde =
      ⟪σ, ν⟫_ℝ *
        (⟪σ, ν⟫_ℝ * etaCoord₁ σ etaTilde * etaCoord₃ ν σ etaTilde -
          etaCoord₂ ν σ etaTilde ^ 2 / (2 * ‖cross3 ν σ‖ ^ 2) +
          (1 - k₀ ^ 2 / (2 * ‖cross3 ν σ‖ ^ 2)) * etaCoord₃ ν σ etaTilde ^ 2) := by
  rw [coeffAlpha_def, coeffGamma_eq_etaCoord hk₀ hσ hcross etaTilde]

/-- Coordinate expression `β(etaTilde) = η'₂² - k₀² (η'₁ - 1) γ(etaTilde)`
(`\label{thCoeff}`). -/
theorem coeffBeta_eq_etaCoord {k₀ : ℝ} (hk₀ : 0 < k₀) {ν σ : Euc 3} (hσ : ‖σ‖ = k₀)
    (etaTilde : Euc 3) :
    coeffBeta k₀ ν σ etaTilde =
      etaCoord₂ ν σ etaTilde ^ 2 -
        k₀ ^ 2 * (etaCoord₁ σ etaTilde - 1) * coeffGamma ν σ etaTilde := by
  have hk_sq : k₀ ^ 2 ≠ 0 := pow_ne_zero 2 hk₀.ne'
  rw [coeffBeta_def, coeffMu_eq_etaCoord]
  have hinner : ⟪σ, etaTilde⟫_ℝ - k₀ ^ 2 = k₀ ^ 2 * (etaCoord₁ σ etaTilde - 1) := by
    rw [etaCoord₁_def, hσ, real_inner_comm]; field_simp [hk_sq]
  have hmu2 : 1 / (-1 / etaCoord₂ ν σ etaTilde) ^ 2 = etaCoord₂ ν σ etaTilde ^ 2 := by
    by_cases h2 : etaCoord₂ ν σ etaTilde = 0
    · simp [h2]
    · field_simp [h2]
  rw [hinner, hmu2]

/-- Sphere constraint `‖etaTilde‖ = k₀` expressed in orthogonal basis coordinates
(`k₀² η'₁² + η'₂² / ‖ν × σ‖² + k₀² η'₃² / ‖ν × σ‖² = k₀²`). -/
theorem etaCoord_sphere_eq {k₀ : ℝ} {ν σ etaTilde : Euc 3} (hσ : ‖σ‖ = k₀)
    (hcross : cross3 ν σ ≠ 0) (hEtaTilde : ‖etaTilde‖ = k₀) :
    k₀ ^ 2 * etaCoord₁ σ etaTilde ^ 2 +
      etaCoord₂ ν σ etaTilde ^ 2 / ‖cross3 ν σ‖ ^ 2 +
      k₀ ^ 2 * etaCoord₃ ν σ etaTilde ^ 2 / ‖cross3 ν σ‖ ^ 2 = k₀ ^ 2 := by
  have hc_sq : ‖cross3 ν σ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hcross)
  have hnorm_b3 : ‖cross3 σ (cross3 ν σ)‖ ^ 2 = k₀ ^ 2 * ‖cross3 ν σ‖ ^ 2 := by
    simp [norm_cross3_sq, hσ]
  have hsq : ‖etaTilde‖ ^ 2 = k₀ ^ 2 := by rw [hEtaTilde]
  conv_lhs at hsq => rw [eq_etaCoord_sum hcross etaTilde, ← real_inner_self_eq_norm_sq]
  have h12 : ⟪σ, cross3 ν σ⟫_ℝ = 0 := inner_cross3_right ν σ
  have h21 : ⟪cross3 ν σ, σ⟫_ℝ = 0 := inner_cross3_self_right ν σ
  have h13 : ⟪σ, cross3 σ (cross3 ν σ)⟫_ℝ = 0 := inner_cross3_left σ (cross3 ν σ)
  have h31 : ⟪cross3 σ (cross3 ν σ), σ⟫_ℝ = 0 := inner_cross3_self_left σ (cross3 ν σ)
  have h23 : ⟪cross3 ν σ, cross3 σ (cross3 ν σ)⟫_ℝ = 0 := inner_cross3_right σ (cross3 ν σ)
  have h32 : ⟪cross3 σ (cross3 ν σ), cross3 ν σ⟫_ℝ = 0 := inner_cross3_self_right σ (cross3 ν σ)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h12, h21, h13, h31, h23, h32, real_inner_self_eq_norm_sq, mul_zero, add_zero, zero_add] at hsq
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, one_pow,
    hσ, hnorm_b3] at hsq
  field_simp [hc_sq] at hsq ⊢
  linarith [hsq]

end Papers.arxiv_2602_17344

end
