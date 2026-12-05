module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo De Leonardis, Alessandro
   Mazzoccoli, Pierluigi Vellucci, "Chirp-Induced Non-Separable Gabor Windows on
   $\mathbb{R}^d$", arXiv:2606.09300, https://arxiv.org/abs/2606.09300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09300.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Chirp Transport of Gabor Systems, Frames, Duals, and Iterations

Formalization of Sections 4 and 6 of De Leonardis–Mazzoccoli–Vellucci (`arXiv:2606.09300`):
- `lem:chirp_covariance`: phase-space covariance `π(S_C(x, ω)) U_C = e^{π i xᵀ C x} U_C π(x, ω)`.
- `prop:mixed_conjugacy`: unitary conjugacy of mixed Gabor reconstruction operators.
- `cor:transport_duality`: invariance of Gabor frames, bounds, and dual pairs under `(U_C, S_C)`.
- `cor:frame_operator_conjugacy`: conjugacy of frame operators and canonical dual windows.
- `cor:approx_dual_transport`: preservation of approximate duality and error `‖I - Θ‖`.
- `rem:neumann_series` and `thm:iteration_transport`: Neumann-series representation of `S⁻¹` and
  chirp transport + `L²` convergence of iterative exact-dual approximations.
- `cor:compact_support_iteration`: preservation of compact support, `C^∞`, and Schwartz class.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate Matrix SchwartzMap

namespace Papers.arxiv_2606_09300

/-! ### Chirp covariance on time-frequency shifts (`lem:chirp_covariance`) -/

section ChirpCovariance

variable {d : ℕ}

/-- Pointwise chirp covariance for symmetric `C`:
`π(S_C(x, ω)) (U_C f) = e^{π i xᵀ C x} U_C (π(x, ω) f)`. -/
theorem timeFreqShiftFun_shearMap_quadraticChirpFun {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (x ω : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (t : EuclideanSpace ℝ (Fin d)) :
    Gabor.Euclidean.timeFreqShiftFun (shearMap C (x, ω)).1 (shearMap C (x, ω)).2
        (fun s ↦ Metaplectic.quadraticChirpFun C s * f s) t =
      Metaplectic.quadraticChirpFun C x *
        (Metaplectic.quadraticChirpFun C t * Gabor.Euclidean.timeFreqShiftFun x ω f t) := by
  simp only [shearMap_apply, Gabor.Euclidean.timeFreqShiftFun_apply]
  have hquad := Metaplectic.quadraticChirpFun_mul_neg_sub hC t x
  have hcx_inner :
      ⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), x⟫_ℝ =
        ⟪x, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ :=
    real_inner_comm _ _
  have hct_inner :
      ⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), t⟫_ℝ =
        ⟪t, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ :=
    real_inner_comm _ _
  have hinv1 :
      Metaplectic.quadraticChirpFun (-C) (t - x) *
        Metaplectic.quadraticChirpFun C (t - x) = 1 := by
    rw [Metaplectic.quadraticChirpFun_neg,
      inv_mul_cancel₀ (Metaplectic.quadraticChirpFun_ne_zero C _)]
  have hinv2 :
      Complex.exp (-Real.pi * Complex.I *
            (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), x⟫_ℝ : ℂ)) *
          Metaplectic.quadraticChirpFun C x = 1 := by
    rw [Metaplectic.quadraticChirpFun_eq_inner, hcx_inner, ← Complex.exp_add]
    have hz :
        -Real.pi * Complex.I *
            (⟪x, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ : ℂ) +
          Real.pi * Complex.I *
            (⟪x, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ : ℂ) = 0 := by
      ring
    rw [hz, Complex.exp_zero]
  have hdiff :
      Metaplectic.quadraticChirpFun C t * Metaplectic.quadraticChirpFun C x =
        Metaplectic.quadraticChirpFun C (t - x) *
          Complex.exp (2 * Real.pi * Complex.I *
            (⟪t, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ : ℂ)) := by
    have hmul := congrArg
      (fun z ↦ z * (Metaplectic.quadraticChirpFun C (t - x) *
        Metaplectic.quadraticChirpFun C x)) hquad
    calc Metaplectic.quadraticChirpFun C t * Metaplectic.quadraticChirpFun C x
        = (Metaplectic.quadraticChirpFun C t * Metaplectic.quadraticChirpFun (-C) (t - x)) *
            (Metaplectic.quadraticChirpFun C (t - x) *
              Metaplectic.quadraticChirpFun C x) := by
              rw [mul_assoc, ← mul_assoc (Metaplectic.quadraticChirpFun (-C) (t - x)), hinv1,
                one_mul]
      _ = (Complex.exp (-Real.pi * Complex.I *
              (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), x⟫_ℝ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), t⟫_ℝ : ℂ))) *
            (Metaplectic.quadraticChirpFun C (t - x) *
              Metaplectic.quadraticChirpFun C x) := hmul
      _ = (Complex.exp (-Real.pi * Complex.I *
              (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), x⟫_ℝ : ℂ)) *
            Metaplectic.quadraticChirpFun C x) *
            (Metaplectic.quadraticChirpFun C (t - x) *
              Complex.exp (2 * Real.pi * Complex.I *
                (⟪WithLp.toLp 2 (C.mulVec (WithLp.ofLp x)), t⟫_ℝ : ℂ))) := by ring
      _ = Metaplectic.quadraticChirpFun C (t - x) *
            Complex.exp (2 * Real.pi * Complex.I *
              (⟪t, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ : ℂ)) := by
              rw [hinv2, one_mul, hct_inner]
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hmulVec : C *ᵥ WithLp.ofLp x = C.mulVec (WithLp.ofLp x) := rfl
  calc (Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (⟪t, WithLp.toLp 2 (C *ᵥ WithLp.ofLp x)⟫_ℝ : ℂ))) *
        (Metaplectic.quadraticChirpFun C (t - x) * f (t - x))
      = Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) *
          (Metaplectic.quadraticChirpFun C (t - x) *
            Complex.exp (2 * Real.pi * Complex.I *
              (⟪t, WithLp.toLp 2 (C.mulVec (WithLp.ofLp x))⟫_ℝ : ℂ))) *
          f (t - x) := by rw [hmulVec]; ring
    _ = Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) *
          (Metaplectic.quadraticChirpFun C t * Metaplectic.quadraticChirpFun C x) *
          f (t - x) := by rw [← hdiff]
    _ = Metaplectic.quadraticChirpFun C x *
          (Metaplectic.quadraticChirpFun C t *
            (Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) * f (t - x))) := by ring

/-- **Chirp covariance (`lem:chirp_covariance`)**: for symmetric `C`,
`π(S_C(x, ω)) U_C f = exp (π i xᵀ C x) • U_C (π(x, ω) f)` in `L²(ℝᵈ, ℂ)`. -/
theorem timeFreqShiftLp_shearMap_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Gabor.Euclidean.timeFreqShiftLp (shearMap C (x, ω)).1 (shearMap C (x, ω)).2
        (Metaplectic.chirpLp C f) =
      Metaplectic.quadraticChirpFun C x •
        Metaplectic.chirpLp C (Gabor.Euclidean.timeFreqShiftLp x ω f) := by
  refine Lp.ext ?_
  have hshift :
      (fun t : EuclideanSpace ℝ (Fin d) ↦ (Metaplectic.chirpLp C f : _ → ℂ) (t - x)) =ᵐ[volume]
        fun t ↦ Metaplectic.quadraticChirpFun C (t - x) * f (t - x) :=
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) x)
      |>.quasiMeasurePreserving.ae_eq_comp (Metaplectic.coeFn_chirpLp C f)
  filter_upwards
    [Gabor.Euclidean.coeFn_timeFreqShiftLp (shearMap C (x, ω)).1 (shearMap C (x, ω)).2
      (Metaplectic.chirpLp C f),
    hshift,
    Lp.coeFn_smul (Metaplectic.quadraticChirpFun C x)
      (Metaplectic.chirpLp C (Gabor.Euclidean.timeFreqShiftLp x ω f)),
    Metaplectic.coeFn_chirpLp C (Gabor.Euclidean.timeFreqShiftLp x ω f),
    Gabor.Euclidean.coeFn_timeFreqShiftLp x ω f] with t htL hs htR hc htfs
  have hsx : (shearMap C (x, ω)).1 = x := by simp
  rw [htL, Gabor.Euclidean.timeFreqShiftFun_apply, hsx, hs, htR, Pi.smul_apply, smul_eq_mul, hc,
    htfs]
  have hpt := timeFreqShiftFun_shearMap_quadraticChirpFun hC x ω f t
  simpa only [Gabor.Euclidean.timeFreqShiftFun_apply, hsx] using hpt

/-- Inverse-chirp covariance identity:
`U_C⁻¹ (π(x, ω) (U_C f)) = exp (π i xᵀ C x) • π(S_{-C}(x, ω)) f`. -/
theorem chirpLp_symm_timeFreqShiftLp_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (x ω : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (Metaplectic.chirpLp C).symm (Gabor.Euclidean.timeFreqShiftLp x ω (Metaplectic.chirpLp C f)) =
      Metaplectic.quadraticChirpFun C x •
        Gabor.Euclidean.timeFreqShiftLp (shearMap (-C) (x, ω)).1 (shearMap (-C) (x, ω)).2 f := by
  have hcomp : shearMap C (shearMap (-C) (x, ω)) = (x, ω) := shearMap_comp_neg C (x, ω)
  have hx : (shearMap (-C) (x, ω)).1 = x := by simp
  have hcov := timeFreqShiftLp_shearMap_chirpLp hC
    (shearMap (-C) (x, ω)).1 (shearMap (-C) (x, ω)).2 f
  have h1 : (shearMap C ((shearMap (-C) (x, ω)).1, (shearMap (-C) (x, ω)).2)).1 = x := by
    rw [Prod.mk.eta, hcomp]
  have h2 : (shearMap C ((shearMap (-C) (x, ω)).1, (shearMap (-C) (x, ω)).2)).2 = ω := by
    rw [Prod.mk.eta, hcomp]
  rw [h1, h2] at hcov
  have hres := congrArg (Metaplectic.chirpLp C).symm hcov
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply] at hres
  rw [hx] at hres ⊢
  exact hres

/-- Inner-product covariance under chirp:
`⟪π(S_C p) (U_C g), f⟫ = exp (-π i p.1ᵀ C p.1) * ⟪π(p) g, U_C⁻¹ f⟫`. -/
theorem inner_timeFreqShiftLp_shearMap_chirpLp {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪Gabor.Euclidean.timeFreqShiftLp (shearMap C p).1 (shearMap C p).2
        (Metaplectic.chirpLp C g), f⟫_ℂ =
      Metaplectic.quadraticChirpFun (-C) p.1 *
        ⟪Gabor.Euclidean.timeFreqShiftLp p.1 p.2 g, (Metaplectic.chirpLp C).symm f⟫_ℂ := by
  rw [← Prod.mk.eta (p := p), timeFreqShiftLp_shearMap_chirpLp hC, inner_smul_left,
    starRingEnd_apply, Complex.star_def, Metaplectic.star_quadraticChirpFun]
  congr 1
  calc ⟪Metaplectic.chirpLp C (Gabor.Euclidean.timeFreqShiftLp p.1 p.2 g), f⟫_ℂ
      = ⟪Metaplectic.chirpLp C (Gabor.Euclidean.timeFreqShiftLp p.1 p.2 g),
          Metaplectic.chirpLp C ((Metaplectic.chirpLp C).symm f)⟫_ℂ := by
            rw [(Metaplectic.chirpLp C).apply_symm_apply]
    _ = ⟪Gabor.Euclidean.timeFreqShiftLp p.1 p.2 g, (Metaplectic.chirpLp C).symm f⟫_ℂ :=
        (Metaplectic.chirpLp C).inner_map_map _ _

end ChirpCovariance

/-! ### Bessel, mixed reconstruction, frame, and dual transport (`prop:mixed_conjugacy`,
`cor:transport_duality`, `cor:frame_operator_conjugacy`) -/

section MixedAndFrameTransport

variable {d : ℕ}

private def shearSetEquiv (C : Matrix (Fin d) (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ↥Λ ≃ ↥(shearMap C '' Λ) :=
  Equiv.Set.image (shearMap C) Λ (shearMap_injective C)

private lemma shearSetEquiv_coe (C : Matrix (Fin d) (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (p : ↥Λ) :
    ((shearSetEquiv C Λ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      shearMap C p.1 := rfl

private lemma gaborSystemLp_chirpLp_comp_shearSetEquiv {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (gaborSystemLp (Metaplectic.chirpLp C g) (shearMap C '' Λ) ∘ shearSetEquiv C Λ) =
      fun p : ↥Λ ↦ Metaplectic.quadraticChirpFun C p.1.1 •
        Metaplectic.chirpLp C (gaborSystemLp g Λ p) := by
  ext1 p
  simp only [Function.comp_apply, gaborSystemLp_apply, shearSetEquiv_coe]
  exact timeFreqShiftLp_shearMap_chirpLp hC p.1.1 p.1.2 g

/-- Bessel property is preserved and reflected by `(U_C, S_C)` for symmetric `C`. -/
theorem isGaborBesselLp_chirpLp_image_iff {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ} :
    IsGaborBesselLp (Metaplectic.chirpLp C g) (shearMap C '' Λ) B ↔ IsGaborBesselLp g Λ B := by
  rw [isGaborBesselLp_iff, isGaborBesselLp_iff,
    ← InnerProductSpace.isBesselFamily_comp_equiv_iff (𝕜 := ℂ) (shearSetEquiv C Λ),
    gaborSystemLp_chirpLp_comp_shearSetEquiv hC g Λ,
    InnerProductSpace.isBesselFamily_unit_smul_iff
      (fun p : ↥Λ ↦ Metaplectic.norm_quadraticChirpFun C p.1.1),
    InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff (Metaplectic.chirpLp C)]

/-- Forward transport of a `B`-Bessel Gabor system under `(U_C, S_C)`. -/
theorem IsGaborBesselLp.chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) :
    IsGaborBesselLp (Metaplectic.chirpLp C g) (shearMap C '' Λ) B :=
  (isGaborBesselLp_chirpLp_image_iff hC).mpr hg

/-- **Unitary conjugacy of mixed Gabor reconstruction (`prop:mixed_conjugacy`)**:
`Θ_{U_C g, U_C γ, S_C Λ} = U_C ∘ Θ_{g, γ, Λ} ∘ U_C⁻¹`. -/
theorem mixedReconstructionCLM_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) (hC : C.IsSymm) :
    mixedReconstructionCLM (hg.chirpTransport hC) (hγ.chirpTransport hC) =
      ((Metaplectic.chirpLp C).toContinuousLinearEquiv :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
        ((mixedReconstructionCLM hg hγ).comp
          ((Metaplectic.chirpLp C).symm.toContinuousLinearEquiv :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  ext1 f
  have hsum_L := (hγ.chirpTransport hC).hasSum_synthesisCLM ((hg.chirpTransport hC).analysisCLM f)
  simp only [IsGaborBesselLp.analysisCLM_apply] at hsum_L
  rw [← (shearSetEquiv C Λ).hasSum_iff] at hsum_L
  have hterm :
      ((fun q : ↥(shearMap C '' Λ) ↦
          ⟪gaborSystemLp (Metaplectic.chirpLp C g) (shearMap C '' Λ) q, f⟫_ℂ •
            gaborSystemLp (Metaplectic.chirpLp C γ) (shearMap C '' Λ) q) ∘
          shearSetEquiv C Λ) =
      fun p : ↥Λ ↦
        Metaplectic.chirpLp C
          ((hg.analysisCLM ((Metaplectic.chirpLp C).symm f) p) • gaborSystemLp γ Λ p) := by
    ext1 p
    have hu :
        Metaplectic.quadraticChirpFun (-C) p.1.1 * Metaplectic.quadraticChirpFun C p.1.1 = 1 := by
      rw [Metaplectic.quadraticChirpFun_neg,
        inv_mul_cancel₀ (Metaplectic.quadraticChirpFun_ne_zero C _)]
    simp only [Function.comp_apply, gaborSystemLp_apply, shearSetEquiv_coe,
      IsGaborBesselLp.analysisCLM_apply]
    rw [inner_timeFreqShiftLp_shearMap_chirpLp hC p.1 g f,
      timeFreqShiftLp_shearMap_chirpLp hC p.1.1 p.1.2 γ, map_smul, smul_smul]
    congr 1
    calc Metaplectic.quadraticChirpFun (-C) p.1.1 *
          ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g,
            (Metaplectic.chirpLp C).symm f⟫_ℂ *
          Metaplectic.quadraticChirpFun C p.1.1
        = (Metaplectic.quadraticChirpFun (-C) p.1.1 * Metaplectic.quadraticChirpFun C p.1.1) *
          ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g,
            (Metaplectic.chirpLp C).symm f⟫_ℂ := by ring
      _ = ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g,
            (Metaplectic.chirpLp C).symm f⟫_ℂ := by
          rw [hu, one_mul]
  rw [hterm] at hsum_L
  have hsum_R := (((Metaplectic.chirpLp C).toContinuousLinearEquiv :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).hasSum
    (hγ.hasSum_synthesisCLM (hg.analysisCLM ((Metaplectic.chirpLp C).symm f))))
  have heq := hsum_L.unique hsum_R
  simpa only [mixedReconstructionCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using heq

/-- Pointwise form of unitary conjugacy for mixed Gabor reconstruction. -/
theorem mixedReconstructionCLM_chirpTransport_apply {C : Matrix (Fin d) (Fin d) ℝ}
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) (hC : C.IsSymm)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    mixedReconstructionCLM (hg.chirpTransport hC) (hγ.chirpTransport hC) f =
      Metaplectic.chirpLp C (mixedReconstructionCLM hg hγ ((Metaplectic.chirpLp C).symm f)) := by
  have h := DFunLike.congr_fun (mixedReconstructionCLM_chirpTransport hg hγ hC) f
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h

private lemma isHilbertFrame_unit_smul_iff {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {v : ι → H} {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsHilbertFrame 𝕜 v A B := by
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪u i • v i, x⟫_𝕜‖ ^ 2 = ‖⟪v i, x⟫_𝕜‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

/-- **Frame-bound transport (`cor:transport_duality`, part 1)**:
`G(U_C g, S_C Λ)` is an `(A, B)`-Gabor frame iff `G(g, Λ)` is an `(A, B)`-Gabor frame. -/
theorem isGaborFrameLp_chirpTransport_iff {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ} :
    IsGaborFrameLp (Metaplectic.chirpLp C g) (shearMap C '' Λ) A B ↔
      IsGaborFrameLp g Λ A B := by
  rw [isGaborFrameLp_iff, isGaborFrameLp_iff,
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff (𝕜 := ℂ) (shearSetEquiv C Λ),
    gaborSystemLp_chirpLp_comp_shearSetEquiv hC g Λ,
    isHilbertFrame_unit_smul_iff (fun p : ↥Λ ↦ Metaplectic.norm_quadraticChirpFun C p.1.1),
    InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (Metaplectic.chirpLp C)]

/-- Forward transport of an `(A, B)`-Gabor frame under `(U_C, S_C)`. -/
theorem IsGaborFrameLp.chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm) :
    IsGaborFrameLp (Metaplectic.chirpLp C g) (shearMap C '' Λ) A B :=
  (isGaborFrameLp_chirpTransport_iff hC).mpr hf

/-- **Dual-frame transport (`cor:transport_duality`, part 2)**:
`U_C γ` is a dual Gabor window of `U_C g` on `S_C Λ` iff `γ` is a dual Gabor window of `g` on
`Λ`. -/
theorem isDualGaborLp_chirpTransport_iff {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsDualGaborLp (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ) (shearMap C '' Λ) ↔
      IsDualGaborLp g γ Λ := by
  rw [isDualGaborLp_iff, isDualGaborLp_iff,
    ← InnerProductSpace.isDualFrame_comp_equiv_iff (𝕜 := ℂ) (shearSetEquiv C Λ),
    gaborSystemLp_chirpLp_comp_shearSetEquiv hC g Λ,
    gaborSystemLp_chirpLp_comp_shearSetEquiv hC γ Λ,
    InnerProductSpace.isDualFrame_unit_smul_iff
      (fun p : ↥Λ ↦ Metaplectic.norm_quadraticChirpFun C p.1.1),
    InnerProductSpace.isDualFrame_map_linearIsometryEquiv_iff (Metaplectic.chirpLp C)]

/-- Forward transport of a dual Gabor window under `(U_C, S_C)`. -/
theorem IsDualGaborLp.chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hd : IsDualGaborLp g γ Λ) (hC : C.IsSymm) :
    IsDualGaborLp (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ) (shearMap C '' Λ) :=
  (isDualGaborLp_chirpTransport_iff hC).mpr hd

/-- **Frame-operator conjugacy (`cor:frame_operator_conjugacy`, part 1)**:
`S_{U_C g, S_C Λ} = U_C ∘ S_{g, Λ} ∘ U_C⁻¹`. -/
theorem frameCLM_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) :
    (hg.chirpTransport hC).frameCLM =
      ((Metaplectic.chirpLp C).toContinuousLinearEquiv :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
        (hg.frameCLM.comp
          ((Metaplectic.chirpLp C).symm.toContinuousLinearEquiv :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  rw [IsGaborBesselLp.frameCLM_eq_comp, ← mixedReconstructionCLM_def,
    mixedReconstructionCLM_chirpTransport hg hg hC, mixedReconstructionCLM_def,
    ← IsGaborBesselLp.frameCLM_eq_comp]

/-- Pointwise conjugacy of the frame operator `S_{U_C g, S_C Λ}`. -/
theorem frameCLM_chirpTransport_apply {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (hg.chirpTransport hC).frameCLM f =
      Metaplectic.chirpLp C (hg.frameCLM ((Metaplectic.chirpLp C).symm f)) := by
  have h := DFunLike.congr_fun (frameCLM_chirpTransport hg hC) f
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h

/-- Equivalence-level conjugacy of the invertible Gabor frame operator. -/
theorem frameEquiv_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm) :
    (hf.chirpTransport hC).frameEquiv =
      ((Metaplectic.chirpLp C).symm.toContinuousLinearEquiv.trans hf.frameEquiv).trans
        (Metaplectic.chirpLp C).toContinuousLinearEquiv := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  simp only [IsGaborFrameLp.frameEquiv_apply, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact frameCLM_chirpTransport_apply hf.isGaborBesselLp hC f

/-- Pointwise application of the transported frame equivalence. -/
theorem frameEquiv_chirpTransport_apply {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (hf.chirpTransport hC).frameEquiv f =
      Metaplectic.chirpLp C (hf.frameEquiv ((Metaplectic.chirpLp C).symm f)) := by
  rw [frameEquiv_chirpTransport hf hC]
  rfl

/-- Inverse-equivalence conjugacy of the transported frame operator. -/
theorem frameEquiv_symm_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm) :
    (hf.chirpTransport hC).frameEquiv.symm =
      ((Metaplectic.chirpLp C).symm.toContinuousLinearEquiv.trans hf.frameEquiv.symm).trans
        (Metaplectic.chirpLp C).toContinuousLinearEquiv := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [ContinuousLinearEquiv.symm_apply_eq, frameEquiv_chirpTransport_apply hf hC]
  simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Continuous linear map conjugacy for `S_{U_C g, S_C Λ}⁻¹`. -/
theorem coe_frameEquiv_symm_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm) :
    ((hf.chirpTransport hC).frameEquiv.symm :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      ((Metaplectic.chirpLp C).toContinuousLinearEquiv :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
        (((hf.frameEquiv.symm :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
          ((Metaplectic.chirpLp C).symm.toContinuousLinearEquiv :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))) := by
  ext1 f
  rw [ContinuousLinearEquiv.coe_coe, frameEquiv_symm_chirpTransport hf hC]
  rfl

/-- Pointwise conjugacy for `S_{U_C g, S_C Λ}⁻¹`. -/
theorem frameEquiv_symm_chirpTransport_apply {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (hf.chirpTransport hC).frameEquiv.symm f =
      Metaplectic.chirpLp C (hf.frameEquiv.symm ((Metaplectic.chirpLp C).symm f)) := by
  rw [frameEquiv_symm_chirpTransport hf hC]
  rfl

/-- **Canonical-dual transport (`cor:frame_operator_conjugacy`, part 2)**:
the canonical dual window of `U_C g` on `S_C Λ` is `U_C g̃`. -/
theorem canonicalDualLp_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) (hC : C.IsSymm) :
    canonicalDualLp (hf.chirpTransport hC) = Metaplectic.chirpLp C (canonicalDualLp hf) := by
  rw [canonicalDualLp_def, canonicalDualLp_def, frameEquiv_symm_chirpTransport_apply hf hC,
    (Metaplectic.chirpLp C).symm_apply_apply]

end MixedAndFrameTransport

/-! ### Approximate dual transport (`cor:approx_dual_transport`) -/

section ApproxDualTransport

variable {d : ℕ}

private lemma opNorm_linearIsometryEquiv_comp_conj {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (e : H ≃ₗᵢ[𝕜] H) (T : H →L[𝕜] H) :
    ‖((e.toContinuousLinearEquiv : H →L[𝕜] H).comp
        (T.comp (e.symm.toContinuousLinearEquiv : H →L[𝕜] H)))‖ = ‖T‖ := by
  let M : H →L[𝕜] H :=
    (e.toContinuousLinearEquiv : H →L[𝕜] H).comp
      (T.comp (e.symm.toContinuousLinearEquiv : H →L[𝕜] H))
  change ‖M‖ = ‖T‖
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    change ‖e (T (e.symm x))‖ ≤ ‖T‖ * ‖x‖
    rw [e.norm_map]
    exact (T.le_opNorm (e.symm x)).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    have hx : T x = e.symm (M (e x)) := by
      simp [M]
    calc ‖T x‖ = ‖e.symm (M (e x))‖ := by rw [hx]
      _ = ‖M (e x)‖ := e.symm.norm_map _
      _ ≤ ‖M‖ * ‖e x‖ := M.le_opNorm (e x)
      _ = ‖M‖ * ‖x‖ := by rw [e.norm_map]

/-- **Approximate-dual error invariance (`cor:approx_dual_transport`, part 1)**:
`‖I - Θ_{U_C g, U_C γ, S_C Λ}‖ = ‖I - Θ_{g, γ, Λ}‖`. -/
theorem approxDualError_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) (hC : C.IsSymm) :
    approxDualError (hg.chirpTransport hC) (hγ.chirpTransport hC) = approxDualError hg hγ := by
  rw [approxDualError_def, approxDualError_def, mixedReconstructionCLM_chirpTransport hg hγ hC]
  let U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Metaplectic.chirpLp C).toContinuousLinearEquiv
  let Uinv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Metaplectic.chirpLp C).symm.toContinuousLinearEquiv
  have hUUinv : U.comp Uinv = ContinuousLinearMap.id ℂ _ := by
    ext1 x
    exact (Metaplectic.chirpLp C).apply_symm_apply x
  have hid :
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
        U.comp ((mixedReconstructionCLM hg hγ).comp Uinv) =
      U.comp ((ContinuousLinearMap.id ℂ _ - mixedReconstructionCLM hg hγ).comp Uinv) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_sub, hUUinv]
  change ‖ContinuousLinearMap.id ℂ _ - U.comp ((mixedReconstructionCLM hg hγ).comp Uinv)‖ =
    ‖ContinuousLinearMap.id ℂ _ - mixedReconstructionCLM hg hγ‖
  rw [hid]
  exact opNorm_linearIsometryEquiv_comp_conj (Metaplectic.chirpLp C)
    (ContinuousLinearMap.id ℂ _ - mixedReconstructionCLM hg hγ)

/-- **Approximate-dual transport (`cor:approx_dual_transport`, part 2)**:
`(G(U_C g, S_C Λ), G(U_C γ, S_C Λ))` is approximately dual iff `(G(g, Λ), G(γ, Λ))` is. -/
theorem isApproxDualGaborLp_chirpTransport_iff {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsApproxDualGaborLp (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ) (shearMap C '' Λ) ↔
      IsApproxDualGaborLp g γ Λ := by
  rw [isApproxDualGaborLp_iff, isApproxDualGaborLp_iff]
  constructor
  · rintro ⟨Bg, Bγ, hg', hγ', hlt⟩
    have hg : IsGaborBesselLp g Λ Bg := (isGaborBesselLp_chirpLp_image_iff hC).mp hg'
    have hγ : IsGaborBesselLp γ Λ Bγ := (isGaborBesselLp_chirpLp_image_iff hC).mp hγ'
    refine ⟨Bg, Bγ, hg, hγ, ?_⟩
    rw [← approxDualError_chirpTransport hg hγ hC,
      approxDualError_congr_bound (hg.chirpTransport hC) hg' (hγ.chirpTransport hC) hγ']
    exact hlt
  · rintro ⟨Bg, Bγ, hg, hγ, hlt⟩
    refine ⟨Bg, Bγ, hg.chirpTransport hC, hγ.chirpTransport hC, ?_⟩
    rw [approxDualError_chirpTransport hg hγ hC]
    exact hlt

/-- Forward transport of approximate duality under `(U_C, S_C)`. -/
theorem IsApproxDualGaborLp.chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (ha : IsApproxDualGaborLp g γ Λ) (hC : C.IsSymm) :
    IsApproxDualGaborLp (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ) (shearMap C '' Λ) :=
  (isApproxDualGaborLp_chirpTransport_iff hC).mpr ha

end ApproxDualTransport

/-! ### Neumann series and transport of exact-dual iterations (`rem:neumann_series`,
`thm:iteration_transport`) -/

section IterationTransport

variable {d : ℕ}

private lemma clm_pow_apply_norm_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] (R : H →L[𝕜] H) (x : H) (n : ℕ) :
    ‖(R ^ n) x‖ ≤ ‖R‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', pow_succ']
      change ‖R ((R ^ n) x)‖ ≤ ‖R‖ * ‖R‖ ^ n * ‖x‖
      calc ‖R ((R ^ n) x)‖ ≤ ‖R‖ * ‖(R ^ n) x‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (‖R‖ ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg R)
        _ = ‖R‖ * ‖R‖ ^ n * ‖x‖ := (mul_assoc _ _ _).symm

/-- Operator-norm Neumann series representation (`rem:neumann_series`):
if `‖I - ρ S_{g, Λ}‖ < 1` with `ρ > 0`, then `S_{g, Λ}⁻¹ = ρ • ∑' n, (I - ρ S_{g, Λ}) ^ n`. -/
theorem frameEquiv_symm_eq_tsum_neumann
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) {B' : ℝ} (hg : IsGaborBesselLp g Λ B') {ρ : ℝ}
    (_hρ : 0 < ρ)
    (hR : ‖ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM‖ < 1) :
    (hf.frameEquiv.symm :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (ρ : ℂ) • ∑' n : ℕ, (ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM) ^ n := by
  let H := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let R : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - (ρ : ℂ) • hg.frameCLM
  let T : H →L[ℂ] H := (ρ : ℂ) • ∑' n : ℕ, R ^ n
  let S : H →L[ℂ] H := (hf.frameEquiv : H →L[ℂ] H)
  let u := Units.oneSub R hR
  have h1R : u.val = (ρ : ℂ) • hg.frameCLM := by
    change (1 : H →L[ℂ] H) - R = (ρ : ℂ) • hg.frameCLM
    change ContinuousLinearMap.id ℂ H -
        (ContinuousLinearMap.id ℂ H - (ρ : ℂ) • hg.frameCLM) =
      (ρ : ℂ) • hg.frameCLM
    exact sub_sub_cancel _ _
  have hS_eq : hg.frameCLM = S := by
    dsimp only [S]
    rw [hf.coe_frameEquiv]
    exact hg.frameCLM_congr_bound hf.isGaborBesselLp
  have hTS : T * S = 1 := by
    dsimp only [T]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ← ContinuousLinearMap.comp_smul, ← hS_eq, ← h1R]
    change u.inv * u.val = 1
    exact u.inv_val
  ext1 x
  have hx := congrArg (fun M : H →L[ℂ] H ↦ M (hf.frameEquiv.symm x)) hTS
  change T (S (hf.frameEquiv.symm x)) = hf.frameEquiv.symm x at hx
  have hSSinv : S (hf.frameEquiv.symm x) = x := hf.frameEquiv.apply_symm_apply x
  rw [hSSinv] at hx
  exact hx.symm

/-- Operator-norm `HasSum` Neumann series for `S_{g, Λ}⁻¹` (`rem:neumann_series`). -/
theorem hasSum_neumann_frameEquiv_symm
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) {B' : ℝ} (hg : IsGaborBesselLp g Λ B') {ρ : ℝ}
    (hρ : 0 < ρ)
    (hR : ‖ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (ρ : ℂ) • (ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM) ^ n)
      (hf.frameEquiv.symm :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let R : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM
  have hsum : HasSum (fun n : ℕ ↦ R ^ n) (Ring.inverse (1 - R)) :=
    hasSum_geom_series_inverse R hR
  have htsum : Ring.inverse (1 - R) = ∑' n : ℕ, R ^ n := hsum.tsum_eq.symm
  rw [htsum] at hsum
  rw [frameEquiv_symm_eq_tsum_neumann hf hg hρ hR]
  exact hsum.const_smul (ρ : ℂ)

/-- Recursive dual iteration `γ^{(n+1)} := ρ g + (I - ρ S_{g, Λ}) γ^{(n)}`. -/
def dualIter (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  | 0 => γ₀
  | n + 1 =>
      (ρ : ℂ) • g +
        (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
          (ρ : ℂ) • hg.frameCLM) (dualIter g hg ρ γ₀ n)

@[simp] theorem dualIter_zero (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    dualIter g hg ρ γ₀ 0 = γ₀ := by rfl

@[simp] theorem dualIter_succ (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ) :
    dualIter g hg ρ γ₀ (n + 1) =
      (ρ : ℂ) • g +
        (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
          (ρ : ℂ) • hg.frameCLM) (dualIter g hg ρ γ₀ n) := by rfl

/-- Chirp transport of the recursive dual iteration (`thm:iteration_transport`, part 1):
`U_C (γ^{(n)}) = Γ_C^{(n)}`. -/
theorem dualIter_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ) :
    Metaplectic.chirpLp C (dualIter g hg ρ γ₀ n) =
      dualIter (Metaplectic.chirpLp C g) (hg.chirpTransport hC) ρ
        (Metaplectic.chirpLp C γ₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [dualIter_succ, dualIter_succ, map_add, map_smul, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply, ← ih, frameCLM_chirpTransport_apply hg hC,
        (Metaplectic.chirpLp C).symm_apply_apply]

/-- Transport of exact duality along the iteration (`thm:iteration_transport`, part 2). -/
theorem isDualGaborLp_dualIter_chirpTransport {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ)
    (hd : IsDualGaborLp g (dualIter g hg ρ γ₀ n) Λ) :
    IsDualGaborLp (Metaplectic.chirpLp C g)
      (dualIter (Metaplectic.chirpLp C g) (hg.chirpTransport hC) ρ
        (Metaplectic.chirpLp C γ₀) n)
      (shearMap C '' Λ) := by
  rw [← dualIter_chirpTransport g hg hC ρ γ₀ n]
  exact hd.chirpTransport hC

/-- Explicit closed form for `dualIter` (`thm:iteration_transport`):
`γ^{(n)} = R^n γ₀ + ρ ∑_{k < n} R^k g` where `R := I - ρ S_{g, Λ}`. -/
theorem dualIter_closed_form (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ) :
    let R : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM
    dualIter g hg ρ γ₀ n = (R ^ n) γ₀ + (ρ : ℂ) • ∑ k ∈ Finset.range n, (R ^ k) g := by
  dsimp only
  let R : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM
  change dualIter g hg ρ γ₀ n = (R ^ n) γ₀ + (ρ : ℂ) • ∑ k ∈ Finset.range n, (R ^ k) g
  induction n with
  | zero => simp
  | succ n ih =>
      rw [dualIter_succ]
      change (ρ : ℂ) • g + R (dualIter g hg ρ γ₀ n) =
        (R ^ (n + 1)) γ₀ + (ρ : ℂ) • ∑ k ∈ Finset.range (n + 1), (R ^ k) g
      rw [ih, map_add, map_smul, map_sum]
      have hpow_g : ∀ k : ℕ, R ((R ^ k) g) = (R ^ (k + 1)) g := fun k ↦ by
        rw [pow_succ']
        rfl
      have hpow_γ : R ((R ^ n) γ₀) = (R ^ (n + 1)) γ₀ := by
        rw [pow_succ']
        rfl
      simp_rw [hpow_g]
      rw [hpow_γ, Finset.sum_range_succ' (fun k ↦ (R ^ k) g) n, pow_zero]
      have h1g : (1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) g = g := rfl
      rw [h1g, smul_add]
      abel

/-- Explicit Neumann-tail norm estimate for `‖γ^{(n)} - g̃‖` (`main.tex:1464-1469`). -/
theorem norm_dualIter_sub_canonicalDualLp_le
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) {B' : ℝ} (hg : IsGaborBesselLp g Λ B') {ρ : ℝ}
    (hρ : 0 < ρ)
    (hR : ‖ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM‖ < 1)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ) :
    let R : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM
    ‖dualIter g hg ρ γ₀ n - canonicalDualLp hf‖ ≤
      ‖R‖ ^ n * ‖γ₀‖ + ρ * ‖∑' k : ℕ, (R ^ (k + n)) g‖ := by
  dsimp only
  let R : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM
  change ‖dualIter g hg ρ γ₀ n - canonicalDualLp hf‖ ≤
    ‖R‖ ^ n * ‖γ₀‖ + ρ * ‖∑' k : ℕ, (R ^ (k + n)) g‖
  have hsum_op : Summable fun k : ℕ ↦ R ^ k := summable_geometric_of_norm_lt_one hR
  have hsum_g : Summable fun k : ℕ ↦ (R ^ k) g :=
    (ContinuousLinearMap.apply ℂ _ g).summable hsum_op
  have hdual : canonicalDualLp hf = (ρ : ℂ) • ∑' k : ℕ, (R ^ k) g := by
    rw [canonicalDualLp_def, ← ContinuousLinearEquiv.coe_coe,
      frameEquiv_symm_eq_tsum_neumann hf hg hρ hR, smul_apply]
    change (ρ : ℂ) • (ContinuousLinearMap.apply ℂ _ g) (∑' k : ℕ, R ^ k) =
      (ρ : ℂ) • ∑' k : ℕ, (R ^ k) g
    rw [(ContinuousLinearMap.apply ℂ _ g).map_tsum hsum_op]
    rfl
  have htail :
      ∑ k ∈ Finset.range n, (R ^ k) g - ∑' k : ℕ, (R ^ k) g = -∑' k : ℕ, (R ^ (k + n)) g := by
    rw [← Summable.sum_add_tsum_nat_add n hsum_g]
    abel
  rw [dualIter_closed_form, hdual, add_sub_assoc, ← smul_sub, htail, smul_neg]
  have htri := norm_add_le ((R ^ n) γ₀) (-((ρ : ℂ) • ∑' k : ℕ, (R ^ (k + n)) g))
  refine htri.trans ?_
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  linarith [clm_pow_apply_norm_le R γ₀ n]

/-- **Convergence of the exact-dual iteration (`thm:iteration_transport`, part 3a)**:
`γ^{(n)} → g̃` in `L²(ℝᵈ, ℂ)`. -/
theorem tendsto_dualIter_canonicalDualLp
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) {B' : ℝ} (hg : IsGaborBesselLp g Λ B') {ρ : ℝ}
    (hρ : 0 < ρ)
    (hR : ‖ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM‖ < 1)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (dualIter g hg ρ γ₀) atTop (𝓝 (canonicalDualLp hf)) := by
  let R : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM
  have hsum_op : Summable fun k : ℕ ↦ R ^ k := summable_geometric_of_norm_lt_one hR
  have hsum_g : Summable fun k : ℕ ↦ (R ^ k) g :=
    (ContinuousLinearMap.apply ℂ _ g).summable hsum_op
  have h1 : Tendsto (fun n : ℕ ↦ ‖R‖ ^ n * ‖γ₀‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg R) hR).mul_const ‖γ₀‖
  have h2 : Tendsto (fun n : ℕ ↦ ρ * ‖∑' k : ℕ, (R ^ (k + n)) g‖) atTop (𝓝 0) := by
    have htail_eq : ∀ n : ℕ,
        ∑' k : ℕ, (R ^ (k + n)) g = (∑' k : ℕ, (R ^ k) g) - ∑ k ∈ Finset.range n, (R ^ k) g :=
      fun n ↦ eq_sub_of_add_eq' (Summable.sum_add_tsum_nat_add n hsum_g)
    have htail_lim : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (R ^ (k + n)) g) atTop (𝓝 0) := by
      simp_rw [htail_eq]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℕ, (R ^ k) g)).sub hsum_g.hasSum.tendsto_sum_nat
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul htail_lim.norm
  have hrhs : Tendsto (fun n : ℕ ↦ ‖R‖ ^ n * ‖γ₀‖ + ρ * ‖∑' k : ℕ, (R ^ (k + n)) g‖) atTop
      (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (norm_dualIter_sub_canonicalDualLp_le hf hg hρ hR γ₀) hrhs)

/-- **Convergence of the chirp-transported exact-dual iteration (`thm:iteration_transport`,
part 3b)**: `Γ_C^{(n)} → U_C g̃ = \widetilde{U_C g}` in `L²(ℝᵈ, ℂ)`. -/
theorem tendsto_dualIter_chirpTransport_canonicalDualLp {C : Matrix (Fin d) (Fin d) ℝ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) {B' : ℝ} (hg : IsGaborBesselLp g Λ B') (hC : C.IsSymm)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hR : ‖ContinuousLinearMap.id ℂ _ - (ρ : ℂ) • hg.frameCLM‖ < 1)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto
        (dualIter (Metaplectic.chirpLp C g) (hg.chirpTransport hC) ρ (Metaplectic.chirpLp C γ₀))
        atTop (𝓝 (canonicalDualLp (hf.chirpTransport hC))) := by
  have hlim := ((Metaplectic.chirpLp C).continuous.tendsto (canonicalDualLp hf)).comp
    (tendsto_dualIter_canonicalDualLp hf hg hρ hR γ₀)
  rw [← canonicalDualLp_chirpTransport hf hC] at hlim
  exact hlim.congr fun n ↦ dualIter_chirpTransport g hg hC ρ γ₀ n

end IterationTransport

/-! ### Preservation of compact support, smoothness, and Schwartz class
(`cor:compact_support_iteration`) -/

section CompactSupportAndSchwartz

variable {d : ℕ}

/-- Multiplication by the quadratic chirp `Metaplectic.quadraticChirpFun C` preserves compact
support. -/
theorem hasCompactSupport_quadraticChirpFun_mul (C : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ Metaplectic.quadraticChirpFun C x * f x) :=
  hf.mul_left

/-- Multiplication by the quadratic chirp `Metaplectic.quadraticChirpFun C` preserves continuity.
-/
theorem continuous_quadraticChirpFun_mul (C : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ Metaplectic.quadraticChirpFun C x * f x) :=
  (Metaplectic.continuous_quadraticChirpFun C).mul hf

/-- Multiplication by the quadratic chirp `Metaplectic.quadraticChirpFun C` preserves `C^∞`
smoothness. -/
theorem contDiff_quadraticChirpFun_mul (C : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Metaplectic.quadraticChirpFun C x * f x) :=
  (Metaplectic.hasTemperateGrowth_quadraticChirpFun C).1.mul hf

/-- **Preservation of compact support and Schwartz membership along the iteration
(`cor:compact_support_iteration`)**:
if `γ^{(n)}` is compactly supported (resp. Schwartz), then so is `Γ_C^{(n)} = U_C γ^{(n)}`. -/
theorem compactSupport_and_schwartz_iteration_transport {C : Matrix (Fin d) (Fin d) ℝ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hC : C.IsSymm) (ρ : ℝ)
    (γ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ((∀ n : ℕ, ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport φ ∧
        (⇑(dualIter g hg ρ γ₀ n) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] φ) →
      ∀ n : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin d) → ℂ, HasCompactSupport ψ ∧
        (⇑(dualIter (Metaplectic.chirpLp C g) (hg.chirpTransport hC) ρ
          (Metaplectic.chirpLp C γ₀) n) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] ψ) ∧
    ((∀ n : ℕ, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        dualIter g hg ρ γ₀ n = φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) →
      ∀ n : ℕ, ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        dualIter (Metaplectic.chirpLp C g) (hg.chirpTransport hC) ρ
            (Metaplectic.chirpLp C γ₀) n =
          ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨fun hcs n ↦ ?_, fun hsch n ↦ ?_⟩
  · obtain ⟨φ, hφ_supp, hφ_ae⟩ := hcs n
    refine ⟨fun x ↦ Metaplectic.quadraticChirpFun C x * φ x,
      hasCompactSupport_quadraticChirpFun_mul C hφ_supp, ?_⟩
    rw [← dualIter_chirpTransport g hg hC ρ γ₀ n]
    filter_upwards [Metaplectic.coeFn_chirpLp C (dualIter g hg ρ γ₀ n), hφ_ae] with x hx1 hx2
    rw [hx1, hx2]
  · obtain ⟨φ, hφ⟩ := hsch n
    refine ⟨Metaplectic.chirpSchwartz C φ, ?_⟩
    rw [← dualIter_chirpTransport g hg hC ρ γ₀ n, hφ]
    exact (Metaplectic.toLp_chirpSchwartz C φ).symm

end CompactSupportAndSchwartz

end Papers.arxiv_2606_09300
