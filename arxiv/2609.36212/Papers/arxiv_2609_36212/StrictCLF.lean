module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36212.SphericalModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Explicit Strict Control Lyapunov Function for the 3D Nonholonomic Vehicle

Formalization of the explicit strict control Lyapunov function $V(\Theta)$ in
`3D_IOC_ACC_V2.tex` (Equations (15)–(20) and Corollary 1), its
directional derivatives $\nu_i = L_{g_i} V$, its global quadratic sandwich bounds in
$|\Theta|_{\mathcal{D}}^2$, compactness of sublevel sets on $\Sigma$, exact zero-locus
characterization on $\Sigma$, and `isStrictCLF_sphericalCLF`.

## Main declarations

- `etaAux`, `clfError1`, `clfError2`, `sphericalCLF`, `nu1`, `nu2`, `nu3`
- `contDiffOn_sphericalCLF`, `hasFDerivAt_sphericalCLF`, `nu1_eq`, `nu2_eq`, `nu3_eq`
- `sphericalCLF_quadratic_sandwich`, `isCompact_sublevel_sphericalCLF`, `nu_eq_zero_iff`
- `isStrictCLF_sphericalCLF`, `benchmark_sphericalCLF_and_initial_states`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology Real

namespace Papers.arxiv_2609_36212

section StrictCLFConstruction

/-- Auxiliary nonlinear elevation-damping term `η(δ, ζ)`. -/
noncomputable def etaAux (k₂ k₃ δ ζ : ℝ) : ℝ :=
  (k₃ * Real.sin ζ + Real.tan ζ) / √(1 + k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2)

/-- First virtual-heading error `e₁(Θ) = γ + arctan(k₂ δ cos ζ)`. -/
noncomputable def clfError1 (k₂ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Θ 2 + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))

/-- Second pitch-error `e₂(Θ) = θ + arctan(η(δ, ζ))`. -/
noncomputable def clfError2 (k₂ k₃ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Θ 4 + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))

/-- Explicit strict CLF `V(Θ) = (1/2)(k₁ ρ² + k₂ δ² + k₃ tan² ζ + k₄ e₁² + k₅ e₂²)`. -/
noncomputable def sphericalCLF (k₁ k₂ k₃ k₄ k₅ : ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (1 / 2) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 + k₃ * Real.tan (Θ 3) ^ 2 +
    k₄ * clfError1 k₂ Θ ^ 2 + k₅ * clfError2 k₂ k₃ Θ ^ 2)

/-- First Lie derivative `ν₁(Θ) = L_{ḡ₁} V(Θ)`. -/
noncomputable def nu1 (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) gBar1 Θ

/-- Second Lie derivative `ν₂(Θ) = L_{g₂} V(Θ)`. -/
noncomputable def nu2 (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) (fun _ ↦ g2Vec) Θ

/-- Third Lie derivative `ν₃(Θ) = L_{ḡ₃} V(Θ)`. -/
noncomputable def nu3 (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) (fun _ ↦ gBar3) Θ

theorem etaAux_def (k₂ k₃ δ ζ : ℝ) :
    etaAux k₂ k₃ δ ζ =
      (k₃ * Real.sin ζ + Real.tan ζ) / √(1 + k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2) := rfl

theorem clfError1_def (k₂ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    clfError1 k₂ Θ = Θ 2 + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)) := rfl

theorem clfError2_def (k₂ k₃ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    clfError2 k₂ k₃ Θ = Θ 4 + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3)) := rfl

theorem sphericalCLF_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ =
      (1 / 2) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 + k₃ * Real.tan (Θ 3) ^ 2 +
        k₄ * clfError1 k₂ Θ ^ 2 + k₅ * clfError2 k₂ k₃ Θ ^ 2) := rfl

theorem nu1_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    nu1 k₁ k₂ k₃ k₄ k₅ Θ = lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) gBar1 Θ := rfl

theorem nu2_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    nu2 k₁ k₂ k₃ k₄ k₅ Θ = lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) (fun _ ↦ g2Vec) Θ := rfl

theorem nu3_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    nu3 k₁ k₂ k₃ k₄ k₅ Θ = lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) (fun _ ↦ gBar3) Θ := rfl

@[simp] theorem clfError1_zero (k₂ : ℝ) : clfError1 k₂ 0 = 0 := by simp [clfError1]
@[simp] theorem etaAux_zero (k₂ k₃ : ℝ) : etaAux k₂ k₃ 0 0 = 0 := by simp [etaAux]
@[simp] theorem clfError2_zero (k₂ k₃ : ℝ) : clfError2 k₂ k₃ 0 = 0 := by simp [clfError2, etaAux]
@[simp] theorem sphericalCLF_zero (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    sphericalCLF k₁ k₂ k₃ k₄ k₅ 0 = 0 := by simp [sphericalCLF]

private lemma contDiffOn_proj (i : Fin 5) :
    ContDiffOn ℝ ⊤ (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ i) openCylinderOmega :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

private lemma contDiffOn_tan_coord :
    ContDiffOn ℝ ⊤ (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Real.tan (Θ 3)) openCylinderOmega := by
  intro Θ hΘ
  have hcos : Real.cos (Θ 3) ≠ 0 := (cos_pos_of_mem_openCylinderOmega hΘ).ne'
  exact ((Real.contDiffAt_tan.mpr hcos).comp Θ
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).contDiff.contDiffAt).contDiffWithinAt

theorem contDiffOn_clfError1 (k₂ : ℝ) :
    ContDiffOn ℝ ⊤ (clfError1 k₂) openCylinderOmega :=
  (contDiffOn_proj 2).add
    (Real.contDiff_arctan.comp_contDiffOn
      ((contDiffOn_const.mul (contDiffOn_proj 1)).mul (contDiffOn_proj 3).cos))

theorem contDiffOn_etaAux_coord (k₂ k₃ : ℝ) :
    ContDiffOn ℝ ⊤ (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ etaAux k₂ k₃ (Θ 1) (Θ 3))
      openCylinderOmega := by
  have hnum : ContDiffOn ℝ ⊤
      (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ k₃ * Real.sin (Θ 3) + Real.tan (Θ 3))
      openCylinderOmega :=
    (contDiffOn_const.mul (contDiffOn_proj 3).sin).add contDiffOn_tan_coord
  have hrad : ContDiffOn ℝ ⊤
      (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ 1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2)
      openCylinderOmega :=
    contDiffOn_const.add
      ((contDiffOn_const.mul ((contDiffOn_proj 1).pow 2)).mul ((contDiffOn_proj 3).cos.pow 2))
  have hsqrt : ContDiffOn ℝ ⊤
      (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ √(1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2))
      openCylinderOmega :=
    hrad.sqrt fun Θ _ ↦ by positivity
  exact hnum.div hsqrt fun Θ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

theorem contDiffOn_clfError2 (k₂ k₃ : ℝ) :
    ContDiffOn ℝ ⊤ (clfError2 k₂ k₃) openCylinderOmega :=
  (contDiffOn_proj 4).add (Real.contDiff_arctan.comp_contDiffOn (contDiffOn_etaAux_coord k₂ k₃))

theorem contDiffOn_sphericalCLF (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContDiffOn ℝ ⊤ (sphericalCLF k₁ k₂ k₃ k₄ k₅) openCylinderOmega :=
  contDiffOn_const.mul (((((contDiffOn_const.mul ((contDiffOn_proj 0).pow 2)).add
    (contDiffOn_const.mul ((contDiffOn_proj 1).pow 2))).add
    (contDiffOn_const.mul (contDiffOn_tan_coord.pow 2))).add
    (contDiffOn_const.mul ((contDiffOn_clfError1 k₂).pow 2))).add
    (contDiffOn_const.mul ((contDiffOn_clfError2 k₂ k₃).pow 2)))

theorem contDiffOn_gBar1 : ContDiffOn ℝ ⊤ gBar1 openCylinderOmega := by
  rw [contDiffOn_euclidean]
  intro i
  have hp0 := contDiffOn_proj 0
  have hp2 := contDiffOn_proj 2
  have hp3 := contDiffOn_proj 3
  have hp4 := contDiffOn_proj 4
  fin_cases i
  · exact hp0.mul ((hp4.sin.mul hp3.sin).sub ((hp4.cos.mul hp3.cos).mul hp2.cos))
  · exact (hp4.cos.div hp3.cos fun Θ hΘ ↦
      (cos_pos_of_mem_openCylinderOmega hΘ).ne').mul hp2.sin
  · exact (hp4.cos.div hp3.cos fun Θ hΘ ↦
      (cos_pos_of_mem_openCylinderOmega hΘ).ne').mul hp2.sin
  · exact ((hp4.cos.mul hp3.sin).mul hp2.cos).add (hp4.sin.mul hp3.cos)
  · exact contDiffOn_const

private lemma differentiableAt_of_contDiffOn_open {f : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f openCylinderOmega) {Θ : EuclideanSpace ℝ (Fin 5)}
    (hΘ : Θ ∈ openCylinderOmega) : DifferentiableAt ℝ f Θ :=
  ((hf Θ hΘ).contDiffAt (isOpen_openCylinderOmega.mem_nhds hΘ)).differentiableAt (by simp)

/-- Explicit `HasFDerivAt` of `sphericalCLF` on `openCylinderOmega`. -/
theorem hasFDerivAt_sphericalCLF (k₁ k₂ k₃ k₄ k₅ : ℝ)
    {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ openCylinderOmega) :
    HasFDerivAt (sphericalCLF k₁ k₂ k₃ k₄ k₅)
      ((k₁ * Θ 0) • EuclideanSpace.proj (0 : Fin 5) +
        (k₂ * Θ 1) • EuclideanSpace.proj (1 : Fin 5) +
        (k₃ * (Real.tan (Θ 3) / Real.cos (Θ 3) ^ 2)) • EuclideanSpace.proj (3 : Fin 5) +
        (k₄ * clfError1 k₂ Θ) • fderiv ℝ (clfError1 k₂) Θ +
        (k₅ * clfError2 k₂ k₃ Θ) • fderiv ℝ (clfError2 k₂ k₃) Θ) Θ := by
  have hcos : Real.cos (Θ 3) ≠ 0 := (cos_pos_of_mem_openCylinderOmega hΘ).ne'
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₁ * x 0 ^ 2))
      ((k₁ * Θ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) Θ := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt (x := Θ)
    have h := ((hp.pow 2).const_mul k₁).const_mul (1 / 2 : ℝ)
    have heq1 : (fun x : EuclideanSpace ℝ (Fin 5) ↦
        (1 / 2 : ℝ) * (k₁ * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) x) ^ 2)) =
        fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₁ * x 0 ^ 2) := rfl
    have heq2 : ((1 / 2 : ℝ) • k₁ • (2 • (Θ 0) ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) =
        (k₁ * Θ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) := by
      ext v; simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    rw [← heq1, ← heq2]
    exact h
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₂ * x 1 ^ 2))
      ((k₂ * Θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) Θ := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).hasFDerivAt (x := Θ)
    have h := ((hp.pow 2).const_mul k₂).const_mul (1 / 2 : ℝ)
    have heq1 : (fun x : EuclideanSpace ℝ (Fin 5) ↦
        (1 / 2 : ℝ) * (k₂ * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) x) ^ 2)) =
        fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₂ * x 1 ^ 2) := rfl
    have heq2 : ((1 / 2 : ℝ) • k₂ • (2 • (Θ 1) ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) =
        (k₂ * Θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) := by
      ext v; simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    rw [← heq1, ← heq2]
    exact h
  have htan : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.tan (x 3))
      ((1 / Real.cos (Θ 3) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)) Θ := by
    have h := (Real.hasDerivAt_tan hcos).comp_hasFDerivAt Θ
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).hasFDerivAt
    have heq1 : (Real.tan ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5))) =
        fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.tan (x 3) := rfl
    rwa [heq1] at h
  have h3 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₃ * Real.tan (x 3) ^ 2))
      ((k₃ * (Real.tan (Θ 3) / Real.cos (Θ 3) ^ 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)) Θ := by
    have h := ((htan.pow 2).const_mul k₃).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have he1 := differentiableAt_of_contDiffOn_open (contDiffOn_clfError1 k₂) hΘ
  have h4 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₄ * clfError1 k₂ x ^ 2))
      ((k₄ * clfError1 k₂ Θ) • fderiv ℝ (clfError1 k₂) Θ) Θ := by
    have h := ((he1.hasFDerivAt.pow 2).const_mul k₄).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have he2 := differentiableAt_of_contDiffOn_open (contDiffOn_clfError2 k₂ k₃) hΘ
  have h5 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 / 2 : ℝ) * (k₅ * clfError2 k₂ k₃ x ^ 2))
      ((k₅ * clfError2 k₂ k₃ Θ) • fderiv ℝ (clfError2 k₂ k₃) Θ) Θ := by
    have h := ((he2.hasFDerivAt.pow 2).const_mul k₅).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have hsum := (((h0.add h1).add h3).add h4).add h5
  have hfn : (fun x : EuclideanSpace ℝ (Fin 5) ↦
      (1 / 2 : ℝ) * (k₁ * x 0 ^ 2) + (1 / 2 : ℝ) * (k₂ * x 1 ^ 2) +
        (1 / 2 : ℝ) * (k₃ * Real.tan (x 3) ^ 2) +
        (1 / 2 : ℝ) * (k₄ * clfError1 k₂ x ^ 2) +
        (1 / 2 : ℝ) * (k₅ * clfError2 k₂ k₃ x ^ 2)) =
      sphericalCLF k₁ k₂ k₃ k₄ k₅ := by
    funext x; rw [sphericalCLF]; ring
  change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦
      (1 / 2 : ℝ) * (k₁ * x 0 ^ 2) + (1 / 2 : ℝ) * (k₂ * x 1 ^ 2) +
        (1 / 2 : ℝ) * (k₃ * Real.tan (x 3) ^ 2) +
        (1 / 2 : ℝ) * (k₄ * clfError1 k₂ x ^ 2) +
        (1 / 2 : ℝ) * (k₅ * clfError2 k₂ k₃ x ^ 2)) _ Θ at hsum
  rwa [hfn] at hsum

/-- Closed-form expression for `ν₁ = L_{ḡ₁} V` on `openCylinderOmega`. -/
theorem nu1_eq (k₁ k₂ k₃ k₄ k₅ : ℝ) {Θ : EuclideanSpace ℝ (Fin 5)}
    (hΘ : Θ ∈ openCylinderOmega) :
    nu1 k₁ k₂ k₃ k₄ k₅ Θ =
      k₁ * Θ 0 * gBar1 Θ 0 + k₂ * Θ 1 * gBar1 Θ 1 +
        k₃ * (Real.tan (Θ 3) / Real.cos (Θ 3) ^ 2) * gBar1 Θ 3 +
        k₄ * clfError1 k₂ Θ * fderiv ℝ (clfError1 k₂) Θ (gBar1 Θ) +
        k₅ * clfError2 k₂ k₃ Θ * fderiv ℝ (clfError2 k₂ k₃) Θ (gBar1 Θ) := by
  rw [nu1, lieDerivV_def, (hasFDerivAt_sphericalCLF k₁ k₂ k₃ k₄ k₅ hΘ).fderiv]
  simp [mul_assoc]

/-- Closed-form identity `ν₂(Θ) = k₅ e₂(Θ)` on `openCylinderOmega`. -/
theorem nu2_eq (k₁ k₂ k₃ k₄ k₅ : ℝ) {Θ : EuclideanSpace ℝ (Fin 5)}
    (hΘ : Θ ∈ openCylinderOmega) :
    nu2 k₁ k₂ k₃ k₄ k₅ Θ = k₅ * clfError2 k₂ k₃ Θ := by
  have hV : DifferentiableAt ℝ (sphericalCLF k₁ k₂ k₃ k₄ k₅) Θ :=
    (hasFDerivAt_sphericalCLF k₁ k₂ k₃ k₄ k₅ hΘ).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ Θ + t • g2Vec) g2Vec 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const g2Vec |>.const_add Θ
  have hcomp : HasDerivAt (fun t : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ + t • g2Vec))
      (nu2 k₁ k₂ k₃ k₄ k₅ Θ) 0 := by
    have hV0 : HasFDerivAt (sphericalCLF k₁ k₂ k₃ k₄ k₅)
        (fderiv ℝ (sphericalCLF k₁ k₂ k₃ k₄ k₅) Θ) (Θ + (0 : ℝ) • g2Vec) := by
      simpa using hV.hasFDerivAt
    have h := hV0.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ + t • g2Vec)) _ 0 at h
    simpa [nu2, lieDerivV_def] using h
  have hfn : (fun t : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ + t • g2Vec)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
        k₃ * Real.tan (Θ 3) ^ 2 + k₄ * clfError1 k₂ Θ ^ 2 +
        k₅ * (Θ 4 + t + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))) ^ 2) := by
    funext t
    have hc0 : (Θ + t • g2Vec) 0 = Θ 0 := by simp [g2Vec_apply_0]
    have hc1 : (Θ + t • g2Vec) 1 = Θ 1 := by simp [g2Vec_apply_1]
    have hc2 : (Θ + t • g2Vec) 2 = Θ 2 := by simp [g2Vec_apply_2]
    have hc3 : (Θ + t • g2Vec) 3 = Θ 3 := by simp [g2Vec_apply_3]
    have hc4 : (Θ + t • g2Vec) 4 = Θ 4 + t := by simp [g2Vec_apply_4]
    simp [sphericalCLF, clfError1, clfError2, hc0, hc1, hc2, hc3, hc4]
  have hdirect : HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
        k₃ * Real.tan (Θ 3) ^ 2 + k₄ * clfError1 k₂ Θ ^ 2 +
        k₅ * (Θ 4 + t + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))) ^ 2))
      (k₅ * clfError2 k₂ k₃ Θ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Θ 4 + t + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (Θ 4)).add_const _
    have hsq := (hlin.pow 2).const_mul k₅
    have hadd : HasDerivAt (fun t : ℝ ↦ k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
        k₃ * Real.tan (Θ 3) ^ 2 + k₄ * clfError1 k₂ Θ ^ 2 +
        k₅ * (Θ 4 + t + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))) ^ 2)
        (k₅ * (↑2 * (Θ 4 + 0 + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))) ^ (2 - 1) * 1)) 0 :=
      hsq.const_add _
    convert hadd.const_mul (1 / 2 : ℝ) using 1
    simp [clfError2]; ring
  rw [hfn] at hcomp
  exact hcomp.unique hdirect

/-- Closed-form identity `ν₃(Θ) = -k₄ e₁(Θ)` on `openCylinderOmega`. -/
theorem nu3_eq (k₁ k₂ k₃ k₄ k₅ : ℝ) {Θ : EuclideanSpace ℝ (Fin 5)}
    (hΘ : Θ ∈ openCylinderOmega) :
    nu3 k₁ k₂ k₃ k₄ k₅ Θ = -k₄ * clfError1 k₂ Θ := by
  have hV : DifferentiableAt ℝ (sphericalCLF k₁ k₂ k₃ k₄ k₅) Θ :=
    (hasFDerivAt_sphericalCLF k₁ k₂ k₃ k₄ k₅ hΘ).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ Θ + t • gBar3) gBar3 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const gBar3 |>.const_add Θ
  have hcomp : HasDerivAt (fun t : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ + t • gBar3))
      (nu3 k₁ k₂ k₃ k₄ k₅ Θ) 0 := by
    have hV0 : HasFDerivAt (sphericalCLF k₁ k₂ k₃ k₄ k₅)
        (fderiv ℝ (sphericalCLF k₁ k₂ k₃ k₄ k₅) Θ) (Θ + (0 : ℝ) • gBar3) := by
      simpa using hV.hasFDerivAt
    have h := hV0.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ + t • gBar3)) _ 0 at h
    simpa [nu3, lieDerivV_def] using h
  have hfn : (fun t : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ + t • gBar3)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
        k₃ * Real.tan (Θ 3) ^ 2 +
        k₄ * (Θ 2 - t + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ 2 +
        k₅ * clfError2 k₂ k₃ Θ ^ 2) := by
    funext t
    have hc0 : (Θ + t • gBar3) 0 = Θ 0 := by simp [gBar3_apply_0]
    have hc1 : (Θ + t • gBar3) 1 = Θ 1 := by simp [gBar3_apply_1]
    have hc2 : (Θ + t • gBar3) 2 = Θ 2 - t := by simp [gBar3_apply_2, sub_eq_add_neg]
    have hc3 : (Θ + t • gBar3) 3 = Θ 3 := by simp [gBar3_apply_3]
    have hc4 : (Θ + t • gBar3) 4 = Θ 4 := by simp [gBar3_apply_4]
    simp [sphericalCLF, clfError1, clfError2, hc0, hc1, hc2, hc3, hc4]
  have hdirect : HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
        k₃ * Real.tan (Θ 3) ^ 2 +
        k₄ * (Θ 2 - t + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ 2 +
        k₅ * clfError2 k₂ k₃ Θ ^ 2))
      (-k₄ * clfError1 k₂ Θ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Θ 2 - t + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)))
        (-1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).neg.const_add (Θ 2)).add_const
        (Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)))
      simpa [sub_eq_add_neg] using h
    have hsq := (hlin.pow 2).const_mul k₄
    have hadd := (hsq.add_const (k₅ * clfError2 k₂ k₃ Θ ^ 2)).const_add
      (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 + k₃ * Real.tan (Θ 3) ^ 2)
    have hmul := hadd.const_mul (1 / 2 : ℝ)
    have heqfn : (fun y : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
        k₃ * Real.tan (Θ 3) ^ 2 +
        (k₄ * ((fun t ↦ Θ 2 - t + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ 2) y +
          k₅ * clfError2 k₂ k₃ Θ ^ 2))) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
          k₃ * Real.tan (Θ 3) ^ 2 +
          k₄ * (Θ 2 - t + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ 2 +
          k₅ * clfError2 k₂ k₃ Θ ^ 2) := by
      funext t; dsimp; ring
    have hval : (1 / 2 : ℝ) * (k₄ * (((2 : ℕ) : ℝ) * (Θ 2 - 0 +
        Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ (2 - 1) * (-1))) =
        -k₄ * clfError1 k₂ Θ := by
      change (1 / 2 : ℝ) * (k₄ * (((2 : ℕ) : ℝ) * (Θ 2 - 0 +
        Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ (2 - 1) * (-1))) =
        -k₄ * (Θ 2 + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)))
      norm_num; ring
    have hmul' : HasDerivAt
        (fun y : ℝ ↦ (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 +
          k₃ * Real.tan (Θ 3) ^ 2 +
          (k₄ * ((fun t ↦ Θ 2 - t + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ 2) y +
            k₅ * clfError2 k₂ k₃ Θ ^ 2)))
        ((1 / 2 : ℝ) * (k₄ * (((2 : ℕ) : ℝ) * (Θ 2 - 0 +
          Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))) ^ (2 - 1) * (-1)))) 0 := hmul
    rw [heqfn, hval] at hmul'
    exact hmul'
  rw [hfn] at hcomp
  exact hcomp.unique hdirect

theorem contDiffOn_nu1 (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContDiffOn ℝ ⊤ (nu1 k₁ k₂ k₃ k₄ k₅) openCylinderOmega := by
  intro Θ hΘ
  have hfd := (contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ hΘ).fderivWithin_right_apply
    (contDiffOn_gBar1 Θ hΘ) isOpen_openCylinderOmega.uniqueDiffOn le_rfl hΘ
  refine hfd.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_openCylinderOmega.mem_nhds hΘ)] with x hx
    rw [nu1, lieDerivV_def, fderivWithin_of_isOpen isOpen_openCylinderOmega hx]
  · rw [nu1, lieDerivV_def, fderivWithin_of_isOpen isOpen_openCylinderOmega hΘ]

theorem contDiffOn_nu2 (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContDiffOn ℝ ⊤ (nu2 k₁ k₂ k₃ k₄ k₅) openCylinderOmega := by
  refine ((contDiffOn_const (c := k₅)).mul (contDiffOn_clfError2 k₂ k₃)).congr ?_
  intro Θ hΘ; exact nu2_eq k₁ k₂ k₃ k₄ k₅ hΘ

theorem contDiffOn_nu3 (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContDiffOn ℝ ⊤ (nu3 k₁ k₂ k₃ k₄ k₅) openCylinderOmega := by
  refine ((contDiffOn_const (c := -k₄)).mul (contDiffOn_clfError1 k₂)).congr ?_
  intro Θ hΘ; exact nu3_eq k₁ k₂ k₃ k₄ k₅ hΘ

theorem continuousOn_nu1 (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContinuousOn (nu1 k₁ k₂ k₃ k₄ k₅) openCylinderOmega :=
  (contDiffOn_nu1 k₁ k₂ k₃ k₄ k₅).continuousOn

theorem continuousOn_nu2 (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContinuousOn (nu2 k₁ k₂ k₃ k₄ k₅) openCylinderOmega :=
  (contDiffOn_nu2 k₁ k₂ k₃ k₄ k₅).continuousOn

theorem continuousOn_nu3 (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ContinuousOn (nu3 k₁ k₂ k₃ k₄ k₅) openCylinderOmega :=
  (contDiffOn_nu3 k₁ k₂ k₃ k₄ k₅).continuousOn

private lemma sq_add_sq_le_two_mul_add {a b c d : ℝ} (ha : |a| ≤ b + c * d)
    (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_hd : 0 ≤ d) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 * d ^ 2 := by
  rw [← sq_abs a]
  have h1 : |a| ^ 2 ≤ (b + c * d) ^ 2 := sq_le_sq' (by linarith [abs_nonneg a]) ha
  have h2 : (b + c * d) ^ 2 ≤ 2 * b ^ 2 + 2 * (c * d) ^ 2 := by
    nlinarith [sq_nonneg (b - c * d)]
  nlinarith [h1, h2, mul_pow c d 2]

private lemma sum_five_sq_le {a₀ a₁ a₂ a₃ a₄ : ℝ} (_h₀ : 0 ≤ a₀) (_h₁ : 0 ≤ a₁) (_h₂ : 0 ≤ a₂)
    (_h₃ : 0 ≤ a₃) (_h₄ : 0 ≤ a₄) :
    (a₀ + a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 5 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  have h01 : 2 * a₀ * a₁ ≤ a₀ ^ 2 + a₁ ^ 2 := by nlinarith [sq_nonneg (a₀ - a₁)]
  have h02 : 2 * a₀ * a₂ ≤ a₀ ^ 2 + a₂ ^ 2 := by nlinarith [sq_nonneg (a₀ - a₂)]
  have h03 : 2 * a₀ * a₃ ≤ a₀ ^ 2 + a₃ ^ 2 := by nlinarith [sq_nonneg (a₀ - a₃)]
  have h04 : 2 * a₀ * a₄ ≤ a₀ ^ 2 + a₄ ^ 2 := by nlinarith [sq_nonneg (a₀ - a₄)]
  have h12 : 2 * a₁ * a₂ ≤ a₁ ^ 2 + a₂ ^ 2 := by nlinarith [sq_nonneg (a₁ - a₂)]
  have h13 : 2 * a₁ * a₃ ≤ a₁ ^ 2 + a₃ ^ 2 := by nlinarith [sq_nonneg (a₁ - a₃)]
  have h14 : 2 * a₁ * a₄ ≤ a₁ ^ 2 + a₄ ^ 2 := by nlinarith [sq_nonneg (a₁ - a₄)]
  have h23 : 2 * a₂ * a₃ ≤ a₂ ^ 2 + a₃ ^ 2 := by nlinarith [sq_nonneg (a₂ - a₃)]
  have h24 : 2 * a₂ * a₄ ≤ a₂ ^ 2 + a₄ ^ 2 := by nlinarith [sq_nonneg (a₂ - a₄)]
  have h34 : 2 * a₃ * a₄ ≤ a₃ ^ 2 + a₄ ^ 2 := by nlinarith [sq_nonneg (a₃ - a₄)]
  linarith

/-- Global quadratic sandwich bounds `c₁ |Θ|_𝒟² ≤ V(Θ) ≤ c₂ |Θ|_𝒟²` on `Σ` for positive
gains `k₁..k₅ > 0`. -/
theorem sphericalCLF_quadratic_sandwich {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ Θ ∈ domainSigma,
      c₁ * metricGaugeD Θ ^ 2 ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ∧
        sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c₂ * metricGaugeD Θ ^ 2 := by
  let A : ℝ := 1 + k₂ ^ 2 + (k₃ + 1) ^ 2
  let m : ℝ := min k₁ (min k₂ (min k₃ (min k₄ k₅)))
  have hm : 0 < m := lt_min hk₁ (lt_min hk₂ (lt_min hk₃ (lt_min hk₄ hk₅)))
  let c₁ : ℝ := m / (40 * A)
  let c₂ : ℝ := (k₁ + k₂ + k₃ + 2 * k₄ * (1 + k₂ ^ 2) + 4 * k₅ * (k₃ + 1) ^ 2 + 1) / 2
  have hA : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg k₂, sq_nonneg (k₃ + 1)]
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨c₁, c₂, hc₁, hc₂, fun Θ hΘ ↦ ?_⟩
  have hcos_pos : 0 < Real.cos (Θ 3) :=
    cos_pos_of_mem_openCylinderOmega (domainSigma_subset_openCylinderOmega hΘ)
  have hcos_le : Real.cos (Θ 3) ≤ 1 := Real.cos_le_one (Θ 3)
  have hsin_eq : Real.sin (Θ 3) = Real.tan (Θ 3) * Real.cos (Θ 3) := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have habs_sin : |Real.sin (Θ 3)| ≤ |Real.tan (Θ 3)| := by
    rw [hsin_eq, abs_mul, abs_of_pos hcos_pos]
    exact mul_le_of_le_one_right (abs_nonneg _) hcos_le
  have hsqrt_ge : 1 ≤ √(1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2) := by
    have hnn : 0 ≤ k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2 := by positivity
    have hle : (1 : ℝ) ≤ 1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2 :=
      le_add_of_nonneg_right hnn
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2) := Real.sqrt_le_sqrt hle
  have heta_bound : |etaAux k₂ k₃ (Θ 1) (Θ 3)| ≤ (k₃ + 1) * |Real.tan (Θ 3)| := by
    rw [etaAux, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    calc |k₃ * Real.sin (Θ 3) + Real.tan (Θ 3)| / √(1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2)
        ≤ |k₃ * Real.sin (Θ 3) + Real.tan (Θ 3)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hsqrt_ge
      _ = |k₃ * Real.sin (Θ 3) + Real.tan (Θ 3)| := div_one _
      _ ≤ |k₃ * Real.sin (Θ 3)| + |Real.tan (Θ 3)| := abs_add_le _ _
      _ = k₃ * |Real.sin (Θ 3)| + |Real.tan (Θ 3)| := by rw [abs_mul, abs_of_pos hk₃]
      _ ≤ k₃ * |Real.tan (Θ 3)| + |Real.tan (Θ 3)| := by gcongr
      _ = (k₃ + 1) * |Real.tan (Θ 3)| := by ring
  have harc1 : |Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))| ≤ k₂ * |Θ 1| := by
    calc |Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3))|
        ≤ |k₂ * Θ 1 * Real.cos (Θ 3)| := Real.abs_arctan_le_abs
      _ = k₂ * |Θ 1| * Real.cos (Θ 3) := by
          rw [abs_mul, abs_mul, abs_of_pos hk₂, abs_of_pos hcos_pos]
      _ ≤ k₂ * |Θ 1| := mul_le_of_le_one_right (by positivity) hcos_le
  have harc2 : |Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3))| ≤ (k₃ + 1) * |Real.tan (Θ 3)| :=
    Real.abs_arctan_le_abs.trans heta_bound
  have hγ_le : |Θ 2| ≤ |clfError1 k₂ Θ| + k₂ * |Θ 1| := by
    have hsub : Θ 2 = clfError1 k₂ Θ - Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)) := by
      rw [clfError1]; ring
    exact (hsub ▸ abs_sub _ _).trans (by linarith)
  have hθ_le : |Θ 4| ≤ |clfError2 k₂ k₃ Θ| + (k₃ + 1) * |Real.tan (Θ 3)| := by
    have hsub : Θ 4 = clfError2 k₂ k₃ Θ - Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3)) := by
      rw [clfError2]; ring
    exact (hsub ▸ abs_sub _ _).trans (by linarith)
  have hγ_sq : Θ 2 ^ 2 ≤ 2 * clfError1 k₂ Θ ^ 2 + 2 * k₂ ^ 2 * Θ 1 ^ 2 := by
    have h := sq_add_sq_le_two_mul_add hγ_le (abs_nonneg _) hk₂.le (abs_nonneg _)
    rwa [sq_abs, sq_abs] at h
  have hθ_sq : Θ 4 ^ 2 ≤ 2 * clfError2 k₂ k₃ Θ ^ 2 + 2 * (k₃ + 1) ^ 2 * Real.tan (Θ 3) ^ 2 := by
    have h := sq_add_sq_le_two_mul_add hθ_le (abs_nonneg _) (by positivity) (abs_nonneg _)
    rwa [sq_abs, sq_abs] at h
  have hsum5_sq : Θ 0 ^ 2 + Θ 1 ^ 2 + Θ 2 ^ 2 + Real.tan (Θ 3) ^ 2 + Θ 4 ^ 2 ≤
      4 * A * (Θ 0 ^ 2 + Θ 1 ^ 2 + Real.tan (Θ 3) ^ 2 +
        clfError1 k₂ Θ ^ 2 + clfError2 k₂ k₃ Θ ^ 2) := by
    have h1 : Θ 0 ^ 2 + Θ 1 ^ 2 + Θ 2 ^ 2 + Real.tan (Θ 3) ^ 2 + Θ 4 ^ 2 ≤
        Θ 0 ^ 2 + (1 + 2 * k₂ ^ 2) * Θ 1 ^ 2 + (1 + 2 * (k₃ + 1) ^ 2) * Real.tan (Θ 3) ^ 2 +
          2 * clfError1 k₂ Θ ^ 2 + 2 * clfError2 k₂ k₃ Θ ^ 2 := by
      linarith
    have h2 : 1 + 2 * k₂ ^ 2 ≤ 4 * A := by dsimp [A]; nlinarith [sq_nonneg k₂, sq_nonneg (k₃ + 1)]
    have h3 : 1 + 2 * (k₃ + 1) ^ 2 ≤ 4 * A := by
      dsimp [A]; nlinarith [sq_nonneg k₂, sq_nonneg (k₃ + 1)]
    have h4 : (2 : ℝ) ≤ 4 * A := by linarith
    have hs0 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * A by linarith) (sq_nonneg (Θ 0))
    have hs1 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Θ 1))
    have hs3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.tan (Θ 3)))
    have hse1 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (clfError1 k₂ Θ))
    have hse2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (clfError2 k₂ k₃ Θ))
    linarith
  have hgauge_sq : metricGaugeD Θ ^ 2 ≤
      5 * (Θ 0 ^ 2 + Θ 1 ^ 2 + Θ 2 ^ 2 + Real.tan (Θ 3) ^ 2 + Θ 4 ^ 2) := by
    have h := sum_five_sq_le (abs_nonneg (Θ 0)) (abs_nonneg (Θ 1)) (abs_nonneg (Θ 2))
      (abs_nonneg (Real.tan (Θ 3))) (abs_nonneg (Θ 4))
    rw [metricGaugeD_def]
    simpa only [sq_abs] using h
  have hm_le_V : (m / 2) * (Θ 0 ^ 2 + Θ 1 ^ 2 + Real.tan (Θ 3) ^ 2 +
      clfError1 k₂ Θ ^ 2 + clfError2 k₂ k₃ Θ ^ 2) ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ := by
    rw [sphericalCLF]
    have hm1 : m ≤ k₁ := min_le_left _ _
    have hm2 : m ≤ k₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ k₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm4 : m ≤ k₄ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hm5 : m ≤ k₅ := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hk1m := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (Θ 0))
    have hk2m := mul_le_mul_of_nonneg_right hm2 (sq_nonneg (Θ 1))
    have hk3m := mul_le_mul_of_nonneg_right hm3 (sq_nonneg (Real.tan (Θ 3)))
    have hk4m := mul_le_mul_of_nonneg_right hm4 (sq_nonneg (clfError1 k₂ Θ))
    have hk5m := mul_le_mul_of_nonneg_right hm5 (sq_nonneg (clfError2 k₂ k₃ Θ))
    linarith
  have hlower : c₁ * metricGaugeD Θ ^ 2 ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ := by
    have hstep : metricGaugeD Θ ^ 2 ≤ 20 * A * (Θ 0 ^ 2 + Θ 1 ^ 2 + Real.tan (Θ 3) ^ 2 +
        clfError1 k₂ Θ ^ 2 + clfError2 k₂ k₃ Θ ^ 2) := by linarith
    have hpos : 0 < 20 * A := by positivity
    calc (m / (40 * A)) * metricGaugeD Θ ^ 2
        ≤ (m / (40 * A)) * (20 * A * (Θ 0 ^ 2 + Θ 1 ^ 2 + Real.tan (Θ 3) ^ 2 +
            clfError1 k₂ Θ ^ 2 + clfError2 k₂ k₃ Θ ^ 2)) := by gcongr
      _ = (m / 2) * (Θ 0 ^ 2 + Θ 1 ^ 2 + Real.tan (Θ 3) ^ 2 +
            clfError1 k₂ Θ ^ 2 + clfError2 k₂ k₃ Θ ^ 2) := by
          have heq40 : m / (40 * A) * (20 * A) = m / 2 := by field_simp [hpos.ne']; ring
          rw [← mul_assoc, heq40]
      _ ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ := hm_le_V
  have he1_sq : clfError1 k₂ Θ ^ 2 ≤ 2 * Θ 2 ^ 2 + 2 * k₂ ^ 2 * Θ 1 ^ 2 := by
    have habs : |clfError1 k₂ Θ| ≤ |Θ 2| + k₂ * |Θ 1| := by
      rw [clfError1]; exact (abs_add_le _ _).trans (by linarith)
    have h := sq_add_sq_le_two_mul_add habs (abs_nonneg _) hk₂.le (abs_nonneg _)
    rwa [sq_abs, sq_abs] at h
  have he2_sq : clfError2 k₂ k₃ Θ ^ 2 ≤ 2 * Θ 4 ^ 2 + 2 * (k₃ + 1) ^ 2 * Real.tan (Θ 3) ^ 2 := by
    have habs : |clfError2 k₂ k₃ Θ| ≤ |Θ 4| + (k₃ + 1) * |Real.tan (Θ 3)| := by
      rw [clfError2]; exact (abs_add_le _ _).trans (by linarith)
    have h := sq_add_sq_le_two_mul_add habs (abs_nonneg _) (by positivity) (abs_nonneg _)
    rwa [sq_abs, sq_abs] at h
  have hcoord_le : ∀ x : ℝ, |x| ≤ metricGaugeD Θ → x ^ 2 ≤ metricGaugeD Θ ^ 2 := fun x hx ↦ by
    rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
  have h0sq := hcoord_le (Θ 0) (by
    rw [metricGaugeD_def]; linarith [abs_nonneg (Θ 1), abs_nonneg (Θ 2),
      abs_nonneg (Real.tan (Θ 3)), abs_nonneg (Θ 4)])
  have h1sq := hcoord_le (Θ 1) (by
    rw [metricGaugeD_def]; linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 2),
      abs_nonneg (Real.tan (Θ 3)), abs_nonneg (Θ 4)])
  have h2sq := hcoord_le (Θ 2) (by
    rw [metricGaugeD_def]; linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 1),
      abs_nonneg (Real.tan (Θ 3)), abs_nonneg (Θ 4)])
  have h3sq := hcoord_le (Real.tan (Θ 3)) (by
    rw [metricGaugeD_def]; linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 1),
      abs_nonneg (Θ 2), abs_nonneg (Θ 4)])
  have h4sq := hcoord_le (Θ 4) (by
    rw [metricGaugeD_def]; linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 1),
      abs_nonneg (Θ 2), abs_nonneg (Real.tan (Θ 3))])
  have hupper : sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c₂ * metricGaugeD Θ ^ 2 := by
    rw [sphericalCLF]
    set G := metricGaugeD Θ ^ 2
    have hG : 0 ≤ G := sq_nonneg _
    have he1' : clfError1 k₂ Θ ^ 2 ≤ 2 * (1 + k₂ ^ 2) * G := by
      have hm1 : 2 * Θ 2 ^ 2 ≤ 2 * G := mul_le_mul_of_nonneg_left h2sq (by norm_num)
      have hm2 : 2 * k₂ ^ 2 * Θ 1 ^ 2 ≤ 2 * k₂ ^ 2 * G :=
        mul_le_mul_of_nonneg_left h1sq (by positivity)
      calc clfError1 k₂ Θ ^ 2 ≤ 2 * Θ 2 ^ 2 + 2 * k₂ ^ 2 * Θ 1 ^ 2 := he1_sq
        _ ≤ 2 * G + 2 * k₂ ^ 2 * G := add_le_add hm1 hm2
        _ = 2 * (1 + k₂ ^ 2) * G := by ring
    have he2' : clfError2 k₂ k₃ Θ ^ 2 ≤ 4 * (k₃ + 1) ^ 2 * G := by
      have hk31 : 1 ≤ (k₃ + 1) ^ 2 := by
        have hle : 1 ≤ k₃ + 1 := by linarith [hk₃]
        have hmul : 1 * 1 ≤ (k₃ + 1) * (k₃ + 1) := mul_le_mul hle hle zero_le_one (by positivity)
        simpa [sq] using hmul
      have hsq : G ≤ (k₃ + 1) ^ 2 * G := le_mul_of_one_le_left hG hk31
      have hm1 : 2 * Θ 4 ^ 2 ≤ 2 * G := mul_le_mul_of_nonneg_left h4sq (by norm_num)
      have hm2 : 2 * (k₃ + 1) ^ 2 * Real.tan (Θ 3) ^ 2 ≤ 2 * (k₃ + 1) ^ 2 * G :=
        mul_le_mul_of_nonneg_left h3sq (by positivity)
      calc clfError2 k₂ k₃ Θ ^ 2
          ≤ 2 * Θ 4 ^ 2 + 2 * (k₃ + 1) ^ 2 * Real.tan (Θ 3) ^ 2 := he2_sq
        _ ≤ 2 * G + 2 * (k₃ + 1) ^ 2 * G := add_le_add hm1 hm2
        _ ≤ 2 * ((k₃ + 1) ^ 2 * G) + 2 * (k₃ + 1) ^ 2 * G :=
            add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) le_rfl
        _ = 4 * (k₃ + 1) ^ 2 * G := by ring
    have hk0 := mul_le_mul_of_nonneg_left h0sq hk₁.le
    have hk1' := mul_le_mul_of_nonneg_left h1sq hk₂.le
    have hk3' := mul_le_mul_of_nonneg_left h3sq hk₃.le
    have hk4' := mul_le_mul_of_nonneg_left he1' hk₄.le
    have hk5' := mul_le_mul_of_nonneg_left he2' hk₅.le
    have hsum1 : k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 + k₃ * Real.tan (Θ 3) ^ 2 +
        k₄ * clfError1 k₂ Θ ^ 2 + k₅ * clfError2 k₂ k₃ Θ ^ 2 ≤
        k₁ * G + k₂ * G + k₃ * G + k₄ * (2 * (1 + k₂ ^ 2) * G) +
          k₅ * (4 * (k₃ + 1) ^ 2 * G) :=
      add_le_add (add_le_add (add_le_add (add_le_add hk0 hk1') hk3') hk4') hk5'
    have hsum2 : k₁ * G + k₂ * G + k₃ * G + k₄ * (2 * (1 + k₂ ^ 2) * G) +
        k₅ * (4 * (k₃ + 1) ^ 2 * G) ≤
        (k₁ + k₂ + k₃ + 2 * k₄ * (1 + k₂ ^ 2) + 4 * k₅ * (k₃ + 1) ^ 2 + 1) * G := by
      have heq : (k₁ + k₂ + k₃ + 2 * k₄ * (1 + k₂ ^ 2) + 4 * k₅ * (k₃ + 1) ^ 2 + 1) * G -
          (k₁ * G + k₂ * G + k₃ * G + k₄ * (2 * (1 + k₂ ^ 2) * G) +
            k₅ * (4 * (k₃ + 1) ^ 2 * G)) = G := by ring
      linarith [hG, heq]
    have hsum_le := hsum1.trans hsum2
    calc (1 / 2 : ℝ) * (k₁ * Θ 0 ^ 2 + k₂ * Θ 1 ^ 2 + k₃ * Real.tan (Θ 3) ^ 2 +
          k₄ * clfError1 k₂ Θ ^ 2 + k₅ * clfError2 k₂ k₃ Θ ^ 2)
        ≤ (1 / 2 : ℝ) * ((k₁ + k₂ + k₃ + 2 * k₄ * (1 + k₂ ^ 2) +
            4 * k₅ * (k₃ + 1) ^ 2 + 1) * G) := by gcongr
      _ = c₂ * G := by dsimp [c₂]; ring
  exact ⟨hlower, hupper⟩

/-- Compactness of every sublevel set `{Θ ∈ Σ | V(Θ) ≤ c}` in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isCompact_sublevel_sphericalCLF {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) (c : ℝ) :
    IsCompact {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c} := by
  by_cases hc : c < 0
  · have hempty : {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c} = ∅ := by
      ext Θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      have hnonneg : 0 ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ := by
        rw [sphericalCLF]; positivity
      linarith
    rw [hempty]
    exact isCompact_empty
  · push Not at hc
    obtain ⟨c₁, _, hc₁, _, hsand⟩ :=
      sphericalCLF_quadratic_sandwich hk₁ hk₂ hk₃ hk₄ hk₅
    let M : ℝ := √(c / c₁)
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    let B : Set (EuclideanSpace ℝ (Fin 5)) :=
      {Θ | Θ 0 ∈ Icc 0 M ∧ Θ 1 ∈ Icc (-M) M ∧ Θ 2 ∈ Icc (-M) M ∧
        Θ 3 ∈ Icc (-Real.arctan M) (Real.arctan M) ∧ Θ 4 ∈ Icc (-M) M}
    have hB_sub_Sigma : B ⊆ domainSigma := by
      intro Θ hΘ
      refine ⟨hΘ.1.1, abs_lt.mpr ⟨?_, ?_⟩⟩
      · have hneg : -(Real.pi / 2) < -Real.arctan M := neg_lt_neg (Real.arctan_lt_pi_div_two M)
        exact hneg.trans_le hΘ.2.2.2.1.1
      · exact hΘ.2.2.2.1.2.trans_lt (Real.arctan_lt_pi_div_two M)
    have hEq : {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c} =
        {Θ ∈ B | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c} := by
      ext Θ
      simp only [Set.mem_ofPred_eq]
      refine ⟨?_, fun hB ↦ ⟨hB_sub_Sigma hB.1, hB.2⟩⟩
      intro hS
      have hΘS : Θ ∈ domainSigma := hS.1
      have hVc : sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c := hS.2
      refine ⟨?_, hVc⟩
      have hsq : metricGaugeD Θ ^ 2 ≤ c / c₁ :=
        (le_div_iff₀' hc₁).mpr ((hsand Θ hΘS).1.trans hVc)
      have hgauge_le : metricGaugeD Θ ≤ M := by
        rw [← Real.sqrt_sq (metricGaugeD_nonneg Θ)]
        exact Real.sqrt_le_sqrt hsq
      have h0le : Θ 0 ≤ M := by
        rw [metricGaugeD_def] at hgauge_le
        linarith [abs_nonneg (Θ 1), abs_nonneg (Θ 2), abs_nonneg (Real.tan (Θ 3)),
          abs_nonneg (Θ 4), le_abs_self (Θ 0)]
      have h1le : |Θ 1| ≤ M := by
        rw [metricGaugeD_def] at hgauge_le
        linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 2), abs_nonneg (Real.tan (Θ 3)),
          abs_nonneg (Θ 4)]
      have h2le : |Θ 2| ≤ M := by
        rw [metricGaugeD_def] at hgauge_le
        linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 1), abs_nonneg (Real.tan (Θ 3)),
          abs_nonneg (Θ 4)]
      have htanle : |Real.tan (Θ 3)| ≤ M := by
        rw [metricGaugeD_def] at hgauge_le
        linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 1), abs_nonneg (Θ 2), abs_nonneg (Θ 4)]
      have h3le : Θ 3 ∈ Icc (-Real.arctan M) (Real.arctan M) := by
        have hmem := abs_lt.mp
          (mem_openCylinderOmega_iff.mp (domainSigma_subset_openCylinderOmega hΘS))
        have htan_bnd := abs_le.mp htanle
        rw [← Real.arctan_tan hmem.1 hmem.2, ← Real.arctan_neg]
        exact ⟨Real.arctan_mono htan_bnd.1, Real.arctan_mono htan_bnd.2⟩
      have h4le : |Θ 4| ≤ M := by
        rw [metricGaugeD_def] at hgauge_le
        linarith [abs_nonneg (Θ 0), abs_nonneg (Θ 1), abs_nonneg (Θ 2),
          abs_nonneg (Real.tan (Θ 3))]
      exact ⟨⟨hΘS.1, h0le⟩, abs_le.mp h1le, abs_le.mp h2le, h3le, abs_le.mp h4le⟩
    rw [hEq]
    have hB_closed : IsClosed B := by
      refine (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 5))).inter
        ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (1 : Fin 5))).inter
        ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (2 : Fin 5))).inter
        ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (3 : Fin 5))).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (4 : Fin 5))))))
    have hB_bounded : Bornology.IsBounded B := by
      refine isBounded_iff_forall_norm_le.mpr ⟨√(5 * max M (Real.pi / 2) ^ 2), fun Θ hΘ ↦ ?_⟩
      set R := max M (Real.pi / 2)
      have hR0 : 0 ≤ R := le_max_of_le_left hM_nonneg
      have h0b : |Θ 0| ≤ R := (abs_of_nonneg hΘ.1.1).symm ▸ hΘ.1.2.trans (le_max_left _ _)
      have h1b : |Θ 1| ≤ R := (abs_le.mpr hΘ.2.1).trans (le_max_left _ _)
      have h2b : |Θ 2| ≤ R := (abs_le.mpr hΘ.2.2.1).trans (le_max_left _ _)
      have h3b : |Θ 3| ≤ R :=
        (domainSigma_subset_openCylinderOmega (hB_sub_Sigma hΘ)).le.trans (le_max_right _ _)
      have h4b : |Θ 4| ≤ R := (abs_le.mpr hΘ.2.2.2.2).trans (le_max_left _ _)
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]
      refine Real.sqrt_le_sqrt ?_
      have hs : ∀ x : ℝ, |x| ≤ R → ‖x‖ ^ 2 ≤ R ^ 2 := fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
      linarith [hs (Θ 0) h0b, hs (Θ 1) h1b, hs (Θ 2) h2b, hs (Θ 3) h3b, hs (Θ 4) h4b]
    have hB_compact : IsCompact B := isCompact_of_isClosed_isBounded hB_closed hB_bounded
    have hV_cont : ContinuousOn (sphericalCLF k₁ k₂ k₃ k₄ k₅) B :=
      (contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).continuousOn.mono
        (hB_sub_Sigma.trans domainSigma_subset_openCylinderOmega)
    have hsub_closed : IsClosed {Θ ∈ B | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c} :=
      hV_cont.preimage_isClosed_of_isClosed hB_closed isClosed_Iic
    exact hB_compact.of_isClosed_subset hsub_closed fun _ h ↦ h.1

/-- Strict CLF zero-locus characterization: on `Σ`, `(ν₁, ν₂, ν₃) = (0, 0, 0)` iff `Θ = 0`. -/
theorem nu_eq_zero_iff {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ domainSigma) :
    (nu1 k₁ k₂ k₃ k₄ k₅ Θ = 0 ∧ nu2 k₁ k₂ k₃ k₄ k₅ Θ = 0 ∧ nu3 k₁ k₂ k₃ k₄ k₅ Θ = 0) ↔
      Θ = 0 := by
  have hΩ : Θ ∈ openCylinderOmega := domainSigma_subset_openCylinderOmega hΘ
  constructor
  · rintro ⟨hnu1, hnu2, hnu3⟩
    rw [nu2_eq k₁ k₂ k₃ k₄ k₅ hΩ] at hnu2
    rw [nu3_eq k₁ k₂ k₃ k₄ k₅ hΩ] at hnu3
    have he2 : clfError2 k₂ k₃ Θ = 0 := (mul_eq_zero.mp hnu2).resolve_left hk₅.ne'
    have he1 : clfError1 k₂ Θ = 0 := (mul_eq_zero.mp hnu3).resolve_left (neg_ne_zero.mpr hk₄.ne')
    rw [nu1_eq k₁ k₂ k₃ k₄ k₅ hΩ, he1, he2, mul_zero, mul_zero, zero_mul, zero_mul,
      add_zero, add_zero] at hnu1
    have hγ_eq : Θ 2 = -Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)) := by
      linarith [show clfError1 k₂ Θ = Θ 2 + Real.arctan (k₂ * Θ 1 * Real.cos (Θ 3)) from rfl]
    have hθ_eq : Θ 4 = -Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3)) := by
      linarith [show clfError2 k₂ k₃ Θ = Θ 4 + Real.arctan (etaAux k₂ k₃ (Θ 1) (Θ 3)) from rfl]
    set s : ℝ := √(1 + (k₂ * Θ 1 * Real.cos (Θ 3)) ^ 2)
    set r : ℝ := √(1 + etaAux k₂ k₃ (Θ 1) (Θ 3) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcos_ζ : 0 < Real.cos (Θ 3) := cos_pos_of_mem_openCylinderOmega hΩ
    have hcos_γ : Real.cos (Θ 2) = 1 / s := by rw [hγ_eq, Real.cos_neg, Real.cos_arctan]
    have hsin_γ : Real.sin (Θ 2) = -(k₂ * Θ 1 * Real.cos (Θ 3)) / s := by
      rw [hγ_eq, Real.sin_neg, Real.sin_arctan, neg_div]
    have hcos_θ : Real.cos (Θ 4) = 1 / r := by rw [hθ_eq, Real.cos_neg, Real.cos_arctan]
    have hsin_θ : Real.sin (Θ 4) = -etaAux k₂ k₃ (Θ 1) (Θ 3) / r := by
      rw [hθ_eq, Real.sin_neg, Real.sin_arctan, neg_div]
    have hs_eq : √(1 + k₂ ^ 2 * Θ 1 ^ 2 * Real.cos (Θ 3) ^ 2) = s := by
      dsimp [s]; congr 2; ring
    have heta : etaAux k₂ k₃ (Θ 1) (Θ 3) = (k₃ * Real.sin (Θ 3) + Real.tan (Θ 3)) / s := by
      rw [etaAux, hs_eq]
    have hg0 : gBar1 Θ 0 =
        -(Θ 0 / (r * s)) * ((k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) +
          Real.cos (Θ 3)) := by
      rw [gBar1_apply_0, hsin_θ, hcos_θ, hcos_γ, heta, Real.tan_eq_sin_div_cos]
      field_simp [hs_pos.ne', hr_pos.ne', hcos_ζ.ne']; ring
    have hg1 : gBar1 Θ 1 = -k₂ * Θ 1 / (r * s) := by
      rw [gBar1_apply_1, hcos_θ, hsin_γ]
      field_simp [hs_pos.ne', hr_pos.ne', hcos_ζ.ne']
    have hg3 : gBar1 Θ 3 = -k₃ * Real.sin (Θ 3) * Real.cos (Θ 3) / (r * s) := by
      rw [gBar1_apply_3, hcos_θ, hsin_θ, hcos_γ, heta, Real.tan_eq_sin_div_cos]
      field_simp [hs_pos.ne', hr_pos.ne', hcos_ζ.ne']; ring
    have hsum_eq : k₁ * Θ 0 * gBar1 Θ 0 + k₂ * Θ 1 * gBar1 Θ 1 +
        k₃ * (Real.tan (Θ 3) / Real.cos (Θ 3) ^ 2) * gBar1 Θ 3 =
        -(1 / (r * s)) * (k₁ * Θ 0 ^ 2 *
          ((k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) + Real.cos (Θ 3)) +
          k₂ ^ 2 * Θ 1 ^ 2 + k₃ ^ 2 * Real.tan (Θ 3) ^ 2) := by
      rw [hg0, hg1, hg3, Real.tan_eq_sin_div_cos]
      field_simp [hs_pos.ne', hr_pos.ne', hcos_ζ.ne']; ring
    rw [hsum_eq] at hnu1
    have hbracket : k₁ * Θ 0 ^ 2 *
        ((k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) + Real.cos (Θ 3)) +
        k₂ ^ 2 * Θ 1 ^ 2 + k₃ ^ 2 * Real.tan (Θ 3) ^ 2 = 0 := by
      have hrs : 1 / (r * s) ≠ 0 := by positivity
      have hneg : -(1 / (r * s) * (k₁ * Θ 0 ^ 2 *
          ((k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) + Real.cos (Θ 3)) +
          k₂ ^ 2 * Θ 1 ^ 2 + k₃ ^ 2 * Real.tan (Θ 3) ^ 2)) = 0 := by
        linarith
      exact (mul_eq_zero.mp (neg_eq_zero.mp hneg)).resolve_left hrs
    have hcoeff_pos : 0 <
        (k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) + Real.cos (Θ 3) := by
      have hp1 : 0 ≤ k₃ * Real.sin (Θ 3) ^ 2 := mul_nonneg hk₃.le (sq_nonneg _)
      have hp2 : 0 ≤ Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3) := div_nonneg (sq_nonneg _) hcos_ζ.le
      linarith
    have ht1 : 0 ≤ k₁ * Θ 0 ^ 2 *
        ((k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) + Real.cos (Θ 3)) :=
      mul_nonneg (mul_nonneg hk₁.le (sq_nonneg _)) hcoeff_pos.le
    have ht2 : 0 ≤ k₂ ^ 2 * Θ 1 ^ 2 := by positivity
    have ht3 : 0 ≤ k₃ ^ 2 * Real.tan (Θ 3) ^ 2 := by positivity
    have h0_zero : Θ 0 = 0 := by
      have hterm : k₁ * Θ 0 ^ 2 *
          ((k₃ * Real.sin (Θ 3) ^ 2 + Real.sin (Θ 3) ^ 2 / Real.cos (Θ 3)) + Real.cos (Θ 3)) = 0 :=
        by linarith
      have hsq : Θ 0 ^ 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right hcoeff_pos.ne')).resolve_left hk₁.ne'
      exact sq_eq_zero_iff.mp hsq
    have h1_zero : Θ 1 = 0 := by
      have hterm : k₂ ^ 2 * Θ 1 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (pow_ne_zero 2 hk₂.ne'))
    have htan_zero : Real.tan (Θ 3) = 0 := by
      have hterm : k₃ ^ 2 * Real.tan (Θ 3) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (pow_ne_zero 2 hk₃.ne'))
    have h3_zero : Θ 3 = 0 := by
      have hmem := abs_lt.mp (mem_openCylinderOmega_iff.mp hΩ)
      rw [← Real.arctan_tan hmem.1 hmem.2, htan_zero, Real.arctan_zero]
    have h2_zero : Θ 2 = 0 := by
      rw [hγ_eq, h1_zero, mul_zero, zero_mul, Real.arctan_zero, neg_zero]
    have h4_zero : Θ 4 = 0 := by
      rw [hθ_eq, h1_zero, h3_zero, etaAux_zero, Real.arctan_zero, neg_zero]
    ext i
    fin_cases i
    · exact h0_zero
    · exact h1_zero
    · exact h2_zero
    · exact h3_zero
    · exact h4_zero
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [nu1_eq k₁ k₂ k₃ k₄ k₅ zero_mem_openCylinderOmega]; simp
    · rw [nu2_eq k₁ k₂ k₃ k₄ k₅ zero_mem_openCylinderOmega]; simp
    · rw [nu3_eq k₁ k₂ k₃ k₄ k₅ zero_mem_openCylinderOmega]; simp

/-- Explicit strict CLF theorem (Corollary 1): for all positive gains `k₁, k₂, k₃, k₄, k₅ > 0`,
`sphericalCLF k₁ k₂ k₃ k₄ k₅` is a strict CLF on `Σ` in the sense of `IsStrictCLF`. -/
theorem isStrictCLF_sphericalCLF {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) :
    IsStrictCLF (sphericalCLF k₁ k₂ k₃ k₄ k₅) := by
  refine ⟨(contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).of_le (by simp), ?_, ?_⟩
  · obtain ⟨c₁, c₂, hc₁, hc₂, hsand⟩ :=
      sphericalCLF_quadratic_sandwich hk₁ hk₂ hk₃ hk₄ hk₅
    exact ⟨fun r ↦ c₁ * r ^ 2, fun r ↦ c₂ * r ^ 2,
      (ODE.isClassK_pow two_ne_zero).const_mul hc₁,
      (ODE.isClassK_pow two_ne_zero).const_mul hc₂, hsand⟩
  · intro Θ hΘ hne
    rw [exists_ctrlVec_fderiv_lt_zero_iff]
    by_contra hall
    push Not at hall
    exact hne ((nu_eq_zero_iff hk₁ hk₂ hk₃ hk₄ hk₅ hΘ).mp hall)

/-- Benchmark strict CLF instantiation with the paper's simulation gains `(0.5, 0.8, 1.2, 1.7, 1)`
and verification that the three benchmark initial conditions `Θ₁(0), Θ₂(0), Θ₃(0)` lie in `𝒟`. -/
theorem benchmark_sphericalCLF_and_initial_states :
    IsStrictCLF (sphericalCLF (0.5 : ℝ) 0.8 1.2 1.7 1) ∧
      sphState 2 (-Real.pi) 0 0 (Real.pi / 2) ∈ domainD ∧
      sphState 2 (-Real.pi / 4) Real.pi (Real.pi / 6) (Real.pi / 4) ∈ domainD ∧
      sphState 1 (Real.pi / 4) 0 (-Real.pi / 2.3) (-Real.pi / 4) ∈ domainD := by
  refine ⟨isStrictCLF_sphericalCLF (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · refine ⟨by norm_num [sphState_apply_0], ?_⟩
    simp only [sphState_apply_3, abs_zero]
    exact half_pos Real.pi_pos
  · refine ⟨by norm_num [sphState_apply_0], ?_⟩
    rw [sphState_apply_3, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  · refine ⟨by norm_num [sphState_apply_0], ?_⟩
    rw [sphState_apply_3, neg_div, abs_neg, abs_div, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num)]
    have hdiv : Real.pi / 2.3 < Real.pi / 2 := by
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
    exact hdiv

end StrictCLFConstruction

end Papers.arxiv_2609_36212
