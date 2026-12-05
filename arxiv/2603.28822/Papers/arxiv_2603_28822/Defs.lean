module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Sphere.PolePolar
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Planar Central Conics, Circumscribed Triangles, and Associated Triangle Constructions

Core geometric carriers and definitions for `arXiv:2603.28822v1` under standard Lean axioms,
built on `EuclideanSpace ℝ (Fin 2)`, `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, and
`EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

* `Plane`, `pt`: Euclidean 2-space and coordinate constructor.
* `CentralConic`: nondegenerate real central conics $(X - M_0)^\top A (X - M_0) = 1$, with
  `locus` extensionality (`CentralConic.ext_locus`), `invQuadForm`, `alpha`, `beta`, `semiMajor`,
  `semiMinor`, `linearEccentricity`, `eccentricity`, `IsEllipse`, `IsHyperbola`, `conicSign`,
  `IsFocus`, `exteriorRegion`, `IsTangentAt`, `IsTangent`, `pedalCurve`, `polarLine`,
  `standardConic`, `conicAt`, and `mapHomothety`.
* Triangle geometry on `Affine.Triangle ℝ Plane`: `sideline`, `interiorAngle`, `IsRightTriangle`,
  `IsObliqueTriangle`, `IsAcuteTriangle`, `IsObtuseTriangle`, `IsCircumscribed`, `IsInscribedIn`,
  `IsInPonceletFamily`, `ninePointCenter`, `deLongchampsPoint`, `medialTriangle`,
  `anticomplementaryTriangle`, `orthicPoints`, `polarCircleRadius`, `polarCircle`, and
  `tangentialPoints`.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`):
  Section 1, Section 4,
  Section 5.1, Polar Circles, and Section 5.2.

## Formalization Notes

None in definitions; statement repairs for downstream sections are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace
open scoped RealInnerProductSpace

/-- The Euclidean plane $\mathbb{R}^2$ equipped with its standard $L^2$ metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a point $(x, y)$ in the Euclidean plane `Plane`. -/
noncomputable def pt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

theorem pt_def (x y : ℝ) : pt x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by rfl

@[simp]
theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by rfl

@[simp]
theorem ofLp_pt (x y : ℝ) : WithLp.ofLp (pt x y) = ![x, y] := by rfl

theorem pt_eta (p : Plane) : pt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

@[simp]
theorem pt_zero_zero : pt 0 0 = (0 : Plane) := by
  ext i; fin_cases i <;> rfl

theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt (x₁ + x₂) (y₁ + y₂) = pt x₁ y₁ + pt x₂ y₂ := by
  ext i; fin_cases i <;> rfl

theorem pt_sub (x₁ y₁ x₂ y₂ : ℝ) : pt (x₁ - x₂) (y₁ - y₂) = pt x₁ y₁ - pt x₂ y₂ := by
  ext i; fin_cases i <;> rfl

theorem pt_smul (c x y : ℝ) : pt (c * x) (c * y) = c • pt x y := by
  ext i; fin_cases i <;> rfl

theorem inner_plane_eq (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem norm_sq_plane_eq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  ring

theorem dist_sq_plane_eq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_eq]
  rfl

/-- Evaluates the quadratic form $v^\top M v$ on raw `Fin 2 → ℝ` coordinates. -/
def quadEval2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℝ :=
  dotProduct v (M.mulVec v)

theorem quadEval2_def (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    quadEval2 M v = dotProduct v (M.mulVec v) := by rfl

@[simp]
theorem quadEval2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    quadEval2 M v =
      v 0 * (M 0 0 * v 0 + M 0 1 * v 1) + v 1 * (M 1 0 * v 0 + M 1 1 * v 1) := by
  simp [quadEval2, mulVec, dotProduct, Fin.sum_univ_two]

/-- A real nondegenerate central conic $(X - M_0)^\top A (X - M_0) = 1$ in the Euclidean plane,
representing ellipses ($A$ positive definite) and hyperbolas ($\det A < 0$). -/
@[ext]
structure CentralConic where
  /-- Symmetry center $M_0$ of the central conic. -/
  center : Plane
  /-- Symmetric $2 \times 2$ matrix $A$ of the centered quadratic equation. -/
  quadForm : Matrix (Fin 2) (Fin 2) ℝ
  /-- Symmetry of $A$. -/
  isSymm : quadForm.IsSymm
  /-- Nondegeneracy $\det A \ne 0$. -/
  det_ne_zero : quadForm.det ≠ 0
  /-- Real locus non-emptiness: $v^\top A v > 0$ along at least one vector $v$. -/
  exists_pos : ∃ v : Fin 2 → ℝ, 0 < quadEval2 quadForm v

namespace CentralConic

/-- The point locus $\{X \in \mathbb{R}^2 \mid (X - M_0)^\top A (X - M_0) = 1\}$ of a central
conic. -/
def locus (D : CentralConic) : Set Plane :=
  {p | quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) = 1}

theorem locus_def (D : CentralConic) :
    D.locus = {p | quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) = 1} := by rfl

@[simp]
theorem mem_locus_iff (D : CentralConic) (p : Plane) :
    p ∈ D.locus ↔ quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) = 1 := by rfl

theorem quadForm_symm_entry (D : CentralConic) : D.quadForm 1 0 = D.quadForm 0 1 := by
  have h := congr_fun (congr_fun D.isSymm.eq 0) 1
  simpa [transpose_apply] using h

theorem mem_locus_coords (D : CentralConic) (p : Plane) :
    p ∈ D.locus ↔
      D.quadForm 0 0 * (p 0 - D.center 0) ^ 2 +
        2 * D.quadForm 0 1 * (p 0 - D.center 0) * (p 1 - D.center 1) +
        D.quadForm 1 1 * (p 1 - D.center 1) ^ 2 = 1 := by
  rw [mem_locus_iff, quadEval2_apply, D.quadForm_symm_entry]
  change (p 0 - D.center 0) * (D.quadForm 0 0 * (p 0 - D.center 0) +
      D.quadForm 0 1 * (p 1 - D.center 1)) +
    (p 1 - D.center 1) * (D.quadForm 0 1 * (p 0 - D.center 0) +
      D.quadForm 1 1 * (p 1 - D.center 1)) = 1 ↔ _
  constructor <;> intro h <;> linarith

private lemma exists_small_eps {A B C : ℝ} (hA : 0 < A) :
    ∃ t : ℝ, 0 < t ∧ 0 < A + t * B + t ^ 2 * C ∧ 0 < A - t * B + t ^ 2 * C := by
  let M := |B| + |C| + 1
  have hM : 0 < M := by positivity
  let t := min 1 (A / (2 * M))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hA (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ A / (2 * M) := min_le_right _ _
  have hbound : t * (|B| + |C|) ≤ A / 2 := by
    have h1 : |B| + |C| ≤ M := by simp [M]
    have h2 : t * M ≤ A / 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht_le_div hM.le
      calc t * M ≤ (A / (2 * M)) * M := hmul
        _ = A / 2 := by field_simp [hM.ne']
    nlinarith
  have ht2 : t ^ 2 * |C| ≤ t * |C| := by
    nlinarith [mul_le_mul_of_nonneg_right ht_le_one ht_pos.le, abs_nonneg C]
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hC1 : -|C| ≤ C := neg_abs_le C
  refine ⟨t, ht_pos, ?_, ?_⟩ <;> nlinarith

/-- Two central conics are equal if and only if they have the same point locus in `Plane`. -/
theorem ext_locus {D₁ D₂ : CentralConic} (h : D₁.locus = D₂.locus) : D₁ = D₂ := by
  obtain ⟨v, hv⟩ := D₁.exists_pos
  have hv_ne : v ≠ 0 := by
    rintro rfl
    simp [quadEval2] at hv
  have hmem_pair : ∀ u : Fin 2 → ℝ, 0 < quadEval2 D₁.quadForm u →
      let s := (Real.sqrt (quadEval2 D₁.quadForm u))⁻¹
      D₁.center + (WithLp.toLp 2 (s • u)) ∈ D₂.locus ∧
      D₁.center - (WithLp.toLp 2 (s • u)) ∈ D₂.locus := by
    intro u hu s
    have hs2 : s ^ 2 * quadEval2 D₁.quadForm u = 1 := by
      simp only [s, inv_pow, Real.sq_sqrt hu.le]
      exact inv_mul_cancel₀ hu.ne'
    have h1 : D₁.center + WithLp.toLp 2 (s • u) ∈ D₁.locus := by
      rw [mem_locus_iff]
      simp only [add_sub_cancel_left, quadEval2_apply, Pi.smul_apply, smul_eq_mul]
      rw [quadEval2_apply] at hs2
      linarith
    have h2 : D₁.center - WithLp.toLp 2 (s • u) ∈ D₁.locus := by
      rw [mem_locus_iff]
      have hsub : D₁.center - WithLp.toLp 2 (s • u) - D₁.center = -WithLp.toLp 2 (s • u) := by
        abel
      rw [hsub]
      simp only [WithLp.ofLp_neg, quadEval2_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [quadEval2_apply] at hs2
      linarith
    rw [h] at h1 h2
    exact ⟨h1, h2⟩
  let δ : Fin 2 → ℝ := WithLp.ofLp (D₁.center - D₂.center)
  let w : Fin 2 → ℝ := D₂.quadForm.mulVec δ
  have horth : ∀ u : Fin 2 → ℝ, 0 < quadEval2 D₁.quadForm u → u 0 * w 0 + u 1 * w 1 = 0 := by
    intro u hu
    obtain ⟨hp, hm⟩ := hmem_pair u hu
    let s := (Real.sqrt (quadEval2 D₁.quadForm u))⁻¹
    have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hu)
    rw [mem_locus_coords] at hp hm
    have hw0 : w 0 = D₂.quadForm 0 0 * δ 0 + D₂.quadForm 0 1 * δ 1 := by
      simp [w, mulVec, dotProduct, Fin.sum_univ_two]
    have hw1 : w 1 = D₂.quadForm 0 1 * δ 0 + D₂.quadForm 1 1 * δ 1 := by
      simp [w, mulVec, dotProduct, Fin.sum_univ_two, D₂.quadForm_symm_entry]
    have hd0 : δ 0 = D₁.center 0 - D₂.center 0 := rfl
    have hd1 : δ 1 = D₁.center 1 - D₂.center 1 := rfl
    have hp0 : (D₁.center + WithLp.toLp 2 (s • u)) 0 - D₂.center 0 = δ 0 + s * u 0 := by
      change (D₁.center 0 + s * u 0) - D₂.center 0 = (D₁.center 0 - D₂.center 0) + s * u 0; ring
    have hp1 : (D₁.center + WithLp.toLp 2 (s • u)) 1 - D₂.center 1 = δ 1 + s * u 1 := by
      change (D₁.center 1 + s * u 1) - D₂.center 1 = (D₁.center 1 - D₂.center 1) + s * u 1; ring
    have hm0 : (D₁.center - WithLp.toLp 2 (s • u)) 0 - D₂.center 0 = δ 0 - s * u 0 := by
      change (D₁.center 0 - s * u 0) - D₂.center 0 = (D₁.center 0 - D₂.center 0) - s * u 0; ring
    have hm1 : (D₁.center - WithLp.toLp 2 (s • u)) 1 - D₂.center 1 = δ 1 - s * u 1 := by
      change (D₁.center 1 - s * u 1) - D₂.center 1 = (D₁.center 1 - D₂.center 1) - s * u 1; ring
    rw [hp0, hp1] at hp
    rw [hm0, hm1] at hm
    have hdiff : s * (u 0 * w 0 + u 1 * w 1) = 0 := by
      calc s * (u 0 * w 0 + u 1 * w 1)
          = s * (u 0 * (D₂.quadForm 0 0 * δ 0 + D₂.quadForm 0 1 * δ 1) +
              u 1 * (D₂.quadForm 0 1 * δ 0 + D₂.quadForm 1 1 * δ 1)) := by rw [hw0, hw1]
        _ = ((D₂.quadForm 0 0 * (δ 0 + s * u 0) ^ 2 +
              2 * D₂.quadForm 0 1 * (δ 0 + s * u 0) * (δ 1 + s * u 1) +
              D₂.quadForm 1 1 * (δ 1 + s * u 1) ^ 2) -
            (D₂.quadForm 0 0 * (δ 0 - s * u 0) ^ 2 +
              2 * D₂.quadForm 0 1 * (δ 0 - s * u 0) * (δ 1 - s * u 1) +
              D₂.quadForm 1 1 * (δ 1 - s * u 1) ^ 2)) / 4 := by ring
        _ = (1 - 1) / 4 := by rw [hp, hm]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hdiff).resolve_left hs_ne
  let vp : Fin 2 → ℝ := ![-v 1, v 0]
  obtain ⟨t, ht_pos, hvt_pos, _⟩ := exists_small_eps (A := quadEval2 D₁.quadForm v)
    (B := 2 * (v 0 * (D₁.quadForm 0 0 * vp 0 + D₁.quadForm 0 1 * vp 1) +
      v 1 * (D₁.quadForm 0 1 * vp 0 + D₁.quadForm 1 1 * vp 1)))
    (C := quadEval2 D₁.quadForm vp) hv
  have hqv_plus : 0 < quadEval2 D₁.quadForm (v + t • vp) := by
    simp only [quadEval2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D₁.quadForm_symm_entry]
    rw [quadEval2_apply, D₁.quadForm_symm_entry] at hvt_pos
    simp only [quadEval2_apply, D₁.quadForm_symm_entry] at hvt_pos
    linarith
  have hw_v := horth v hv
  have hw_vp := horth (v + t • vp) hqv_plus
  have hvp_orth : vp 0 * w 0 + vp 1 * w 1 = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw_vp
    have hmul : t * (vp 0 * w 0 + vp 1 * w 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ht_pos.ne'
  have hv_norm_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    have h0 : v 0 = 0 := by nlinarith
    have h1 : v 1 = 0 := by nlinarith
    apply hv_ne
    ext i; fin_cases i <;> simp [h0, h1]
  have hw_zero : w = 0 := by
    simp only [vp, Matrix.cons_val_zero, Matrix.cons_val_one] at hvp_orth
    have hw0 : (v 0 ^ 2 + v 1 ^ 2) * w 0 = 0 := by linear_combination v 0 * hw_v - v 1 * hvp_orth
    have hw1 : (v 0 ^ 2 + v 1 ^ 2) * w 1 = 0 := by linear_combination v 1 * hw_v + v 0 * hvp_orth
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hw0).resolve_left hv_norm_pos.ne'
    · exact (mul_eq_zero.mp hw1).resolve_left hv_norm_pos.ne'
  have hδ_zero : δ = 0 := by
    have hmul : D₂.quadForm⁻¹ *ᵥ (D₂.quadForm *ᵥ δ) = 0 := by simp [w, hw_zero]
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr D₂.det_ne_zero), one_mulVec]
      at hmul
    exact hmul
  have hcenter : D₁.center = D₂.center := by
    apply plane_ext
    · have h0 := congr_fun hδ_zero 0; change D₁.center 0 - D₂.center 0 = 0 at h0; linarith
    · have h1 := congr_fun hδ_zero 1; change D₁.center 1 - D₂.center 1 = 0 at h1; linarith
  have hquad_eq : ∀ u : Fin 2 → ℝ, 0 < quadEval2 D₁.quadForm u →
      quadEval2 D₂.quadForm u = quadEval2 D₁.quadForm u := by
    intro u hu
    obtain ⟨hp, _⟩ := hmem_pair u hu
    let s := (Real.sqrt (quadEval2 D₁.quadForm u))⁻¹
    have hs2 : s ^ 2 = (quadEval2 D₁.quadForm u)⁻¹ := by
      simp only [s, inv_pow, Real.sq_sqrt hu.le]
    rw [hcenter, mem_locus_iff, add_sub_cancel_left] at hp
    have hsmul : quadEval2 D₂.quadForm (s • u) = 1 := hp
    have hscale : s ^ 2 * quadEval2 D₂.quadForm u = 1 := by
      rw [quadEval2_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        at hsmul
      rw [quadEval2_def]
      linarith [show s ^ 2 * (u ⬝ᵥ D₂.quadForm *ᵥ u) = s * (s * (u ⬝ᵥ D₂.quadForm *ᵥ u)) by ring]
    rw [hs2, inv_mul_eq_one₀ hu.ne'] at hscale
    exact hscale.symm
  let Δ := D₂.quadForm - D₁.quadForm
  have hΔ_symm : Δ 1 0 = Δ 0 1 := by
    simp [Δ, D₁.quadForm_symm_entry, D₂.quadForm_symm_entry]
  have hΔ_zero_on : ∀ w' : Fin 2 → ℝ, quadEval2 Δ w' = 0 := by
    intro w'
    obtain ⟨ε, hε, hp1, hm1⟩ := exists_small_eps (A := quadEval2 D₁.quadForm v)
      (B := 2 * (v 0 * (D₁.quadForm 0 0 * w' 0 + D₁.quadForm 0 1 * w' 1) +
        v 1 * (D₁.quadForm 0 1 * w' 0 + D₁.quadForm 1 1 * w' 1)))
      (C := quadEval2 D₁.quadForm w') hv
    have hq_p : 0 < quadEval2 D₁.quadForm (v + ε • w') := by
      simp only [quadEval2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D₁.quadForm_symm_entry]
      simp only [quadEval2_apply, D₁.quadForm_symm_entry] at hp1
      linarith
    have hq_m : 0 < quadEval2 D₁.quadForm (v - ε • w') := by
      simp only [quadEval2_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D₁.quadForm_symm_entry]
      simp only [quadEval2_apply, D₁.quadForm_symm_entry] at hm1
      linarith
    have he0 := hquad_eq v hv
    have hep := hquad_eq (v + ε • w') hq_p
    have hem := hquad_eq (v - ε • w') hq_m
    simp only [quadEval2_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at he0 hep hem
    have hsq : 2 * ε ^ 2 * quadEval2 Δ w' = 0 := by
      simp only [Δ, quadEval2_apply, Matrix.sub_apply]
      linarith
    have hε2 : 2 * ε ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsq).resolve_left hε2
  have h00 : Δ 0 0 = 0 := by simpa [quadEval2_apply] using hΔ_zero_on ![1, 0]
  have h11 : Δ 1 1 = 0 := by simpa [quadEval2_apply] using hΔ_zero_on ![0, 1]
  have h01 : Δ 0 1 = 0 := by
    have h12 := hΔ_zero_on ![1, 1]
    simp only [quadEval2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, hΔ_symm] at h12
    linarith
  have h10 : Δ 1 0 = 0 := hΔ_symm.trans h01
  refine CentralConic.ext hcenter ?_
  ext i j; fin_cases i <;> fin_cases j
  · exact (sub_eq_zero.mp h00).symm
  · exact (sub_eq_zero.mp h01).symm
  · exact (sub_eq_zero.mp h10).symm
  · exact (sub_eq_zero.mp h11).symm

/-- The inverse quadratic-form matrix $B = A^{-1}$ of a central conic. -/
noncomputable def invQuadForm (D : CentralConic) : Matrix (Fin 2) (Fin 2) ℝ :=
  D.quadForm⁻¹

theorem invQuadForm_def (D : CentralConic) : D.invQuadForm = D.quadForm⁻¹ := by rfl

theorem invQuadForm_isSymm (D : CentralConic) : D.invQuadForm.IsSymm := by
  rw [invQuadForm_def, Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, D.quadForm_symm_entry]

theorem invQuadForm_symm_entry (D : CentralConic) : D.invQuadForm 1 0 = D.invQuadForm 0 1 := by
  have h := congr_fun (congr_fun D.invQuadForm_isSymm.eq 0) 1
  simpa [transpose_apply] using h

theorem invQuadForm_det_ne_zero (D : CentralConic) : D.invQuadForm.det ≠ 0 := by
  rw [invQuadForm_def, det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero D.det_ne_zero

theorem mul_invQuadForm (D : CentralConic) : D.quadForm * D.invQuadForm = 1 :=
  mul_nonsing_inv D.quadForm (isUnit_iff_ne_zero.mpr D.det_ne_zero)

theorem invQuadForm_mul (D : CentralConic) : D.invQuadForm * D.quadForm = 1 :=
  nonsing_inv_mul D.quadForm (isUnit_iff_ne_zero.mpr D.det_ne_zero)

theorem exists_pos_invQuadForm (D : CentralConic) :
    ∃ w : Fin 2 → ℝ, 0 < quadEval2 D.invQuadForm w := by
  obtain ⟨v, hv⟩ := D.exists_pos
  refine ⟨D.quadForm.mulVec v, ?_⟩
  have hmul : D.invQuadForm.mulVec (D.quadForm.mulVec v) = v := by
    rw [mulVec_mulVec, D.invQuadForm_mul, one_mulVec]
  rw [quadEval2_def, hmul, dotProduct_comm]
  exact hv

/-- The primary eigenvalue parameter $\alpha > 0$ in standard form $x^2/\alpha + y^2/\beta = 1$. -/
noncomputable def alpha (D : CentralConic) : ℝ :=
  (D.invQuadForm 0 0 + D.invQuadForm 1 1 +
    Real.sqrt ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2)) / 2

/-- The secondary eigenvalue parameter $\beta \in \mathbb{R} \setminus \{0\}$ in standard form
$x^2/\alpha + y^2/\beta = 1$. -/
noncomputable def beta (D : CentralConic) : ℝ :=
  (D.invQuadForm 0 0 + D.invQuadForm 1 1 -
    Real.sqrt ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2)) / 2

theorem alpha_def (D : CentralConic) :
    D.alpha = (D.invQuadForm 0 0 + D.invQuadForm 1 1 +
      Real.sqrt ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2)) / 2 :=
  by rfl

theorem beta_def (D : CentralConic) :
    D.beta = (D.invQuadForm 0 0 + D.invQuadForm 1 1 -
      Real.sqrt ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2)) / 2 :=
  by rfl

theorem alpha_add_beta (D : CentralConic) :
    D.alpha + D.beta = D.invQuadForm 0 0 + D.invQuadForm 1 1 := by
  rw [alpha_def, beta_def]; ring

theorem alpha_sub_beta (D : CentralConic) :
    D.alpha - D.beta =
      Real.sqrt ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2) := by
  rw [alpha_def, beta_def]; ring

theorem beta_le_alpha (D : CentralConic) : D.beta ≤ D.alpha := by
  have h := Real.sqrt_nonneg
    ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2)
  linarith [D.alpha_sub_beta]

theorem alpha_mul_beta (D : CentralConic) : D.alpha * D.beta = D.invQuadForm.det := by
  rw [alpha_def, beta_def, det_fin_two, D.invQuadForm_symm_entry]
  have hsq : Real.sqrt ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2) ^ 2
      = (D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

theorem alpha_ne_zero (D : CentralConic) : D.alpha ≠ 0 :=
  fun h ↦ D.invQuadForm_det_ne_zero (by rw [← D.alpha_mul_beta, h, zero_mul])

theorem beta_ne_zero (D : CentralConic) : D.beta ≠ 0 :=
  fun h ↦ D.invQuadForm_det_ne_zero (by rw [← D.alpha_mul_beta, h, mul_zero])

theorem alpha_pos (D : CentralConic) : 0 < D.alpha := by
  by_contra hle
  push Not at hle
  have hlt : D.alpha < 0 := lt_of_le_of_ne hle D.alpha_ne_zero
  have hble : D.beta < 0 := lt_of_le_of_lt D.beta_le_alpha hlt
  have htr : D.invQuadForm 0 0 + D.invQuadForm 1 1 < 0 := by linarith [D.alpha_add_beta]
  have hdet : 0 < D.invQuadForm 0 0 * D.invQuadForm 1 1 - D.invQuadForm 0 1 ^ 2 := by
    have hmul : 0 < D.alpha * D.beta := mul_pos_of_neg_of_neg hlt hble
    rw [D.alpha_mul_beta, det_fin_two, D.invQuadForm_symm_entry] at hmul
    linarith
  have hp_neg : D.invQuadForm 0 0 < 0 := by nlinarith [sq_nonneg (D.invQuadForm 0 1)]
  obtain ⟨w, hw⟩ := D.exists_pos_invQuadForm
  rw [quadEval2_apply, D.invQuadForm_symm_entry] at hw
  have hneg : D.invQuadForm 0 0 *
      (w 0 * (D.invQuadForm 0 0 * w 0 + D.invQuadForm 0 1 * w 1) +
        w 1 * (D.invQuadForm 0 1 * w 0 + D.invQuadForm 1 1 * w 1)) =
      (D.invQuadForm 0 0 * w 0 + D.invQuadForm 0 1 * w 1) ^ 2 +
      (D.invQuadForm 0 0 * D.invQuadForm 1 1 - D.invQuadForm 0 1 ^ 2) * w 1 ^ 2 := by ring
  nlinarith [sq_nonneg (D.invQuadForm 0 0 * w 0 + D.invQuadForm 0 1 * w 1), sq_nonneg (w 1)]

/-- Semi-major (or semi-transverse) axis $a = \sqrt{\alpha} > 0$. -/
noncomputable def semiMajor (D : CentralConic) : ℝ :=
  Real.sqrt D.alpha

/-- Semi-minor (or semi-conjugate) axis $b = \sqrt{\lvert \beta \rvert} > 0$. -/
noncomputable def semiMinor (D : CentralConic) : ℝ :=
  Real.sqrt |D.beta|

/-- Linear eccentricity $c = \sqrt{\alpha - \beta} \ge 0$. -/
noncomputable def linearEccentricity (D : CentralConic) : ℝ :=
  Real.sqrt (D.alpha - D.beta)

/-- Dimensionless eccentricity $e = c / a \ge 0$. -/
noncomputable def eccentricity (D : CentralConic) : ℝ :=
  D.linearEccentricity / D.semiMajor

theorem semiMajor_def (D : CentralConic) : D.semiMajor = Real.sqrt D.alpha := by rfl
theorem semiMinor_def (D : CentralConic) : D.semiMinor = Real.sqrt |D.beta| := by rfl
theorem linearEccentricity_def (D : CentralConic) :
    D.linearEccentricity = Real.sqrt (D.alpha - D.beta) := by rfl
theorem eccentricity_def (D : CentralConic) :
    D.eccentricity = D.linearEccentricity / D.semiMajor := by rfl

theorem semiMajor_pos (D : CentralConic) : 0 < D.semiMajor :=
  Real.sqrt_pos.mpr D.alpha_pos

theorem semiMinor_pos (D : CentralConic) : 0 < D.semiMinor :=
  Real.sqrt_pos.mpr (abs_pos.mpr D.beta_ne_zero)

theorem linearEccentricity_nonneg (D : CentralConic) : 0 ≤ D.linearEccentricity :=
  Real.sqrt_nonneg _

@[simp]
theorem semiMajor_sq (D : CentralConic) : D.semiMajor ^ 2 = D.alpha :=
  Real.sq_sqrt D.alpha_pos.le

@[simp]
theorem semiMinor_sq (D : CentralConic) : D.semiMinor ^ 2 = |D.beta| :=
  Real.sq_sqrt (abs_nonneg _)

@[simp]
theorem linearEccentricity_sq (D : CentralConic) :
    D.linearEccentricity ^ 2 = D.alpha - D.beta :=
  Real.sq_sqrt (sub_nonneg.mpr D.beta_le_alpha)

theorem alpha_eq_beta_add_linearEccentricity_sq (D : CentralConic) :
    D.alpha = D.beta + D.linearEccentricity ^ 2 := by
  linarith [D.linearEccentricity_sq]

/-- Predicate that a central conic is an ellipse ($\beta > 0$, including circles). -/
def IsEllipse (D : CentralConic) : Prop :=
  0 < D.beta

/-- Predicate that a central conic is a hyperbola ($\beta < 0$). -/
def IsHyperbola (D : CentralConic) : Prop :=
  D.beta < 0

@[simp]
theorem isEllipse_iff (D : CentralConic) : D.IsEllipse ↔ 0 < D.beta := by rfl

@[simp]
theorem isHyperbola_iff (D : CentralConic) : D.IsHyperbola ↔ D.beta < 0 := by rfl

theorem isEllipse_or_isHyperbola (D : CentralConic) : D.IsEllipse ∨ D.IsHyperbola :=
  (lt_or_gt_of_ne D.beta_ne_zero).symm

theorem not_isEllipse_and_isHyperbola (D : CentralConic) : ¬ (D.IsEllipse ∧ D.IsHyperbola) :=
  fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2

/-- Type indicator $\varepsilon = 1$ for an ellipse and $\varepsilon = -1$ for a hyperbola. -/
noncomputable def conicSign (D : CentralConic) : ℝ :=
  if 0 < D.beta then 1 else -1

theorem conicSign_def (D : CentralConic) : D.conicSign = if 0 < D.beta then 1 else -1 := by rfl

theorem conicSign_of_isEllipse {D : CentralConic} (h : D.IsEllipse) : D.conicSign = 1 :=
  conicSign_def D ▸ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

theorem conicSign_of_isHyperbola {D : CentralConic} (h : D.IsHyperbola) : D.conicSign = -1 :=
  conicSign_def D ▸ ite_eq_right_iff.mpr fun hpos ↦ False.elim (lt_asymm h hpos)

theorem conicSign_mul_semiMinor_sq (D : CentralConic) :
    D.conicSign * D.semiMinor ^ 2 = D.beta := by
  rw [D.semiMinor_sq]
  rcases D.isEllipse_or_isHyperbola with h | h
  · rw [conicSign_of_isEllipse h, abs_of_pos h, one_mul]
  · rw [conicSign_of_isHyperbola h, abs_of_neg h]; ring

/-- Predicate that $F \in \mathbb{R}^2$ is a focus of the central conic $\mathcal{D}$, defined
by $(F - M_0)_{\mathbb{C}}^2 = (B_{00} - B_{11}) + 2 i B_{01}$ where $B = A^{-1}$. -/
def IsFocus (D : CentralConic) (F : Plane) : Prop :=
  (F 0 - D.center 0) ^ 2 - (F 1 - D.center 1) ^ 2 = D.invQuadForm 0 0 - D.invQuadForm 1 1 ∧
  2 * (F 0 - D.center 0) * (F 1 - D.center 1) = 2 * D.invQuadForm 0 1

theorem isFocus_def (D : CentralConic) (F : Plane) :
    D.IsFocus F =
      ((F 0 - D.center 0) ^ 2 - (F 1 - D.center 1) ^ 2 = D.invQuadForm 0 0 - D.invQuadForm 1 1 ∧
        2 * (F 0 - D.center 0) * (F 1 - D.center 1) = 2 * D.invQuadForm 0 1) := by rfl

@[simp]
theorem isFocus_iff (D : CentralConic) (F : Plane) :
    D.IsFocus F ↔
      (F 0 - D.center 0) ^ 2 - (F 1 - D.center 1) ^ 2 = D.invQuadForm 0 0 - D.invQuadForm 1 1 ∧
        2 * (F 0 - D.center 0) * (F 1 - D.center 1) = 2 * D.invQuadForm 0 1 := by rfl

theorem isFocus_pointReflection_center {D : CentralConic} {F : Plane} (hF : D.IsFocus F) :
    D.IsFocus (Equiv.pointReflection D.center F) := by
  rw [isFocus_iff] at hF ⊢
  have h0 : (Equiv.pointReflection D.center F) 0 - D.center 0 = -(F 0 - D.center 0) := by
    simp [Equiv.pointReflection_apply]
  have h1 : (Equiv.pointReflection D.center F) 1 - D.center 1 = -(F 1 - D.center 1) := by
    simp [Equiv.pointReflection_apply]
  rw [h0, h1]
  exact ⟨by linarith [hF.1], by linarith [hF.2]⟩

theorem dist_focus_center {D : CentralConic} {F : Plane} (hF : D.IsFocus F) :
    dist F D.center = D.linearEccentricity := by
  have hsq : ((F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2) ^ 2 =
      (D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2 := by
    calc ((F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2) ^ 2
        = ((F 0 - D.center 0) ^ 2 - (F 1 - D.center 1) ^ 2) ^ 2 +
            (2 * (F 0 - D.center 0) * (F 1 - D.center 1)) ^ 2 := by ring
      _ = (D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2 := by
            rw [hF.1, hF.2]; ring
  have hnorm : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.alpha - D.beta := by
    rw [D.alpha_sub_beta]
    have h1 := congr_arg Real.sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hd : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by
    rw [dist_sq_plane_eq, hnorm, D.linearEccentricity_sq]
  nlinarith [dist_nonneg (x := F) (y := D.center), D.linearEccentricity_nonneg]

theorem exists_focus (D : CentralConic) : ∃ F : Plane, D.IsFocus F := by
  let u := D.invQuadForm 0 0 - D.invQuadForm 1 1
  let v := 2 * D.invQuadForm 0 1
  let r := Real.sqrt (u ^ 2 + v ^ 2)
  have hr_ge : |u| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])
  let dx := Real.sqrt ((r + u) / 2)
  let dy := (if 0 ≤ v then 1 else -1) * Real.sqrt ((r - u) / 2)
  have hru_pos : 0 ≤ (r + u) / 2 := by linarith [neg_abs_le u]
  have hrmu_pos : 0 ≤ (r - u) / 2 := by linarith [le_abs_self u]
  have hdx2 : dx ^ 2 = (r + u) / 2 := Real.sq_sqrt hru_pos
  have hdy2 : dy ^ 2 = (r - u) / 2 := by
    simp only [dy, mul_pow]
    have hs : (if 0 ≤ v then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [hs, one_mul, Real.sq_sqrt hrmu_pos]
  have hprod : 2 * dx * dy = v := by
    have hmul_sq : (2 * dx * dy) ^ 2 = v ^ 2 := by
      calc (2 * dx * dy) ^ 2 = 4 * dx ^ 2 * dy ^ 2 := by ring
        _ = 4 * ((r + u) / 2) * ((r - u) / 2) := by rw [hdx2, hdy2]
        _ = r ^ 2 - u ^ 2 := by ring
        _ = (u ^ 2 + v ^ 2) - u ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = v ^ 2 := by ring
    have hdx_nn : 0 ≤ dx := Real.sqrt_nonneg _
    have hr_nn : 0 ≤ Real.sqrt ((r - u) / 2) := Real.sqrt_nonneg _
    by_cases hv0 : 0 ≤ v
    · have hdy_nn : 0 ≤ dy := by
        change 0 ≤ (if 0 ≤ v then (1 : ℝ) else -1) * Real.sqrt ((r - u) / 2)
        split_ifs
        exact mul_nonneg (by norm_num) hr_nn
      have h2_nn : 0 ≤ 2 * dx * dy := mul_nonneg (mul_nonneg (by norm_num) hdx_nn) hdy_nn
      nlinarith
    · push Not at hv0
      have hdy_le : dy ≤ 0 := by
        change (if 0 ≤ v then (1 : ℝ) else -1) * Real.sqrt ((r - u) / 2) ≤ 0
        split_ifs with hle
        · exact absurd hle (not_le.mpr hv0)
        · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hr_nn
      have h2_le : 2 * dx * dy ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hdx_nn) hdy_le
      nlinarith
  refine ⟨D.center + pt dx dy, ?_⟩
  rw [isFocus_iff]
  have h0 : (D.center + pt dx dy) 0 - D.center 0 = dx := by simp
  have h1 : (D.center + pt dx dy) 1 - D.center 1 = dy := by simp
  rw [h0, h1]
  exact ⟨by linarith [hdx2, hdy2], hprod⟩

/-- Canonical unordered pair $(F_+, F_-)$ of opposite foci of a central conic (`F_-` is the
reflection of `F_+` across `D.center`). -/
noncomputable def focusPair (D : CentralConic) : Plane × Plane :=
  let F := Classical.choose D.exists_focus
  (F, Equiv.pointReflection D.center F)

theorem focusPair_fst_isFocus (D : CentralConic) : D.IsFocus D.focusPair.1 :=
  Classical.choose_spec D.exists_focus

theorem focusPair_snd_isFocus (D : CentralConic) : D.IsFocus D.focusPair.2 :=
  isFocus_pointReflection_center D.focusPair_fst_isFocus

theorem midpoint_focusPair (D : CentralConic) :
    midpoint ℝ D.focusPair.1 D.focusPair.2 = D.center := by
  change midpoint ℝ D.focusPair.1 (Equiv.pointReflection D.center D.focusPair.1) = D.center
  rw [midpoint_eq_smul_add, Equiv.pointReflection_apply]
  ext i; fin_cases i <;> simp <;> ring

theorem isFocus_iff_eq_or_pointReflection {D : CentralConic} {F₀ F : Plane} (hF₀ : D.IsFocus F₀) :
    D.IsFocus F ↔ F = F₀ ∨ F = Equiv.pointReflection D.center F₀ := by
  refine ⟨fun hF ↦ ?_,
    fun h ↦ h.elim (fun e ↦ e ▸ hF₀) (fun e ↦ e ▸ isFocus_pointReflection_center hF₀)⟩
  rw [isFocus_iff] at hF₀ hF
  let x := F 0 - D.center 0; let y := F 1 - D.center 1
  let x₀ := F₀ 0 - D.center 0; let y₀ := F₀ 1 - D.center 1
  have h1 : x ^ 2 - y ^ 2 = x₀ ^ 2 - y₀ ^ 2 := hF.1.trans hF₀.1.symm
  have h2 : 2 * x * y = 2 * x₀ * y₀ := hF.2.trans hF₀.2.symm
  have hprod0 : ((x - x₀) ^ 2 + (y - y₀) ^ 2) * ((x + x₀) ^ 2 + (y + y₀) ^ 2) = 0 := by
    calc ((x - x₀) ^ 2 + (y - y₀) ^ 2) * ((x + x₀) ^ 2 + (y + y₀) ^ 2)
        = ((x ^ 2 - y ^ 2) - (x₀ ^ 2 - y₀ ^ 2)) ^ 2 + (2 * x * y - 2 * x₀ * y₀) ^ 2 := by ring
      _ = 0 := by rw [h1, sub_self, h2, sub_self]; ring
  rcases mul_eq_zero.mp hprod0 with hminus | hplus
  · left
    obtain ⟨hx2, hy2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hminus
    have hx : x - x₀ = 0 := sq_eq_zero_iff.mp hx2
    have hy : y - y₀ = 0 := sq_eq_zero_iff.mp hy2
    exact plane_ext (by linarith) (by linarith)
  · right
    obtain ⟨hx2, hy2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hplus
    have hx : x + x₀ = 0 := sq_eq_zero_iff.mp hx2
    have hy : y + y₀ = 0 := sq_eq_zero_iff.mp hy2
    apply plane_ext
    · change F 0 = D.center 0 - F₀ 0 + D.center 0; linarith [show x = F 0 - D.center 0 from rfl,
        show x₀ = F₀ 0 - D.center 0 from rfl]
    · change F 1 = D.center 1 - F₀ 1 + D.center 1; linarith [show y = F 1 - D.center 1 from rfl,
        show y₀ = F₀ 1 - D.center 1 from rfl]

theorem invQuadForm_eq_of_focus {D : CentralConic} {F : Plane} (hF : D.IsFocus F) :
    D.invQuadForm =
      Matrix.of ![![D.beta + (F 0 - D.center 0) ^ 2, (F 0 - D.center 0) * (F 1 - D.center 1)],
        ![(F 0 - D.center 0) * (F 1 - D.center 1), D.beta + (F 1 - D.center 1) ^ 2]] := by
  have hc2 : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.alpha - D.beta := by
    have hd := D.dist_focus_center hF
    have hd2 : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [hd]
    rwa [dist_sq_plane_eq, D.linearEccentricity_sq] at hd2
  have htr := D.alpha_add_beta
  rw [isFocus_iff] at hF
  have hf1 : (F 0 - D.center 0) ^ 2 - (F 1 - D.center 1) ^ 2 =
      D.invQuadForm 0 0 - D.invQuadForm 1 1 := hF.1
  have hf2 : (F 0 - D.center 0) * (F 1 - D.center 1) = D.invQuadForm 0 1 := by linarith [hF.2]
  have h00 : D.invQuadForm 0 0 = D.beta + (F 0 - D.center 0) ^ 2 := by linarith
  have h11 : D.invQuadForm 1 1 = D.beta + (F 1 - D.center 1) ^ 2 := by linarith
  have h10 : D.invQuadForm 1 0 = (F 0 - D.center 0) * (F 1 - D.center 1) := by
    rw [D.invQuadForm_symm_entry, hf2]
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact hf2.symm
  · exact h10
  · exact h11

/-- The open two-tangent exterior region of $\mathcal{D}$: points strictly outside an ellipse or
strictly inside the center-containing region between the two branches of a hyperbola. -/
def exteriorRegion (D : CentralConic) : Set Plane :=
  {p | 0 < D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)}

theorem exteriorRegion_def (D : CentralConic) :
    D.exteriorRegion =
      {p | 0 < D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)} := by rfl

@[simp]
theorem mem_exteriorRegion_iff (D : CentralConic) (p : Plane) :
    p ∈ D.exteriorRegion ↔
      0 < D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) := by rfl

/-- An affine subspace $L$ is tangent to $\mathcal{D}$ at $p$ if $p \in \mathcal{D} \cap L$, $L$
is a line, and $L$ is orthogonal to the normal vector $A(p - M_0)$ at $p$. -/
def IsTangentAt (D : CentralConic) (p : Plane) (L : AffineSubspace ℝ Plane) : Prop :=
  p ∈ D.locus ∧ p ∈ L ∧ Module.finrank ℝ L.direction = 1 ∧
  ∀ x ∈ L, dotProduct (WithLp.ofLp (x - p)) (D.quadForm.mulVec (WithLp.ofLp (p - D.center))) = 0

theorem isTangentAt_def (D : CentralConic) (p : Plane) (L : AffineSubspace ℝ Plane) :
    D.IsTangentAt p L =
      (p ∈ D.locus ∧ p ∈ L ∧ Module.finrank ℝ L.direction = 1 ∧
        ∀ x ∈ L, dotProduct (WithLp.ofLp (x - p))
          (D.quadForm.mulVec (WithLp.ofLp (p - D.center))) = 0) := by rfl

/-- An affine subspace $L$ is a tangent line to $\mathcal{D}$ if it is tangent to $\mathcal{D}$
at some finite point $p \in \mathcal{D}$. -/
def IsTangent (D : CentralConic) (L : AffineSubspace ℝ Plane) : Prop :=
  ∃ p : Plane, D.IsTangentAt p L

theorem isTangent_def (D : CentralConic) (L : AffineSubspace ℝ Plane) :
    D.IsTangent L = ∃ p : Plane, D.IsTangentAt p L := by rfl

@[simp]
theorem isTangent_iff (D : CentralConic) (L : AffineSubspace ℝ Plane) :
    D.IsTangent L ↔ ∃ p : Plane, D.IsTangentAt p L := by rfl

/-- The pedal curve of $\mathcal{D}$ with respect to a pedal point $P \in \mathbb{R}^2$: the locus
of orthogonal projections of $P$ onto tangent lines of $\mathcal{D}$. -/
def pedalCurve (D : CentralConic) (P : Plane) : Set Plane :=
  {Q | ∃ L : AffineSubspace ℝ Plane, D.IsTangent L ∧ Q ∈ L ∧ ∀ x ∈ L, ⟪P -ᵥ Q, x -ᵥ Q⟫ = 0}

theorem pedalCurve_def (D : CentralConic) (P : Plane) :
    D.pedalCurve P =
      {Q | ∃ L : AffineSubspace ℝ Plane, D.IsTangent L ∧ Q ∈ L ∧ ∀ x ∈ L, ⟪P -ᵥ Q, x -ᵥ Q⟫ = 0} :=
  by rfl

@[simp]
theorem mem_pedalCurve_iff (D : CentralConic) (P Q : Plane) :
    Q ∈ D.pedalCurve P ↔
      ∃ L : AffineSubspace ℝ Plane, D.IsTangent L ∧ Q ∈ L ∧ ∀ x ∈ L, ⟪P -ᵥ Q, x -ᵥ Q⟫ = 0 :=
  by rfl

/-- The polar affine subspace of a point $p \in \mathbb{R}^2$ with respect to $\mathcal{D}$,
defined by $(X - M_0)^\top A (p - M_0) = 1$. -/
def polarLine (D : CentralConic) (p : Plane) : AffineSubspace ℝ Plane where
  carrier := {x | dotProduct (WithLp.ofLp (x - D.center))
    (D.quadForm.mulVec (WithLp.ofLp (p - D.center))) = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
    have hlin : WithLp.ofLp (c • (p₁ - p₂) + p₃ - D.center) =
        c • (WithLp.ofLp (p₁ - D.center) - WithLp.ofLp (p₂ - D.center)) +
          WithLp.ofLp (p₃ - D.center) := by
      ext i; simp; ring
    rw [hlin, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul, hp₁, hp₂, hp₃]
    ring

@[simp]
theorem mem_polarLine_iff (D : CentralConic) (p x : Plane) :
    x ∈ D.polarLine p ↔
      dotProduct (WithLp.ofLp (x - D.center))
        (D.quadForm.mulVec (WithLp.ofLp (p - D.center))) = 1 := by rfl

/-- Homogeneous $3 \times 3$ symmetric matrix of $\mathcal{D}$ for projective conic bridges. -/
noncomputable def projMatrix (D : CentralConic) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := WithLp.ofLp D.center
  let w := D.quadForm.mulVec c
  Matrix.of ![![D.quadForm 0 0, D.quadForm 0 1, -w 0],
    ![D.quadForm 1 0, D.quadForm 1 1, -w 1],
    ![-w 0, -w 1, dotProduct c w - 1]]

theorem mem_locus_iff_isOnConic (D : CentralConic) (p : Plane) :
    p ∈ D.locus ↔ EuclideanGeometry.IsOnConic D.projMatrix (EuclideanGeometry.affineToProj p) := by
  rw [mem_locus_coords, EuclideanGeometry.isOnConic_iff]
  simp only [projMatrix, EuclideanGeometry.affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, D.quadForm_symm_entry]
  change D.quadForm 0 0 * (p 0 - D.center 0) ^ 2 +
      2 * D.quadForm 0 1 * (p 0 - D.center 0) * (p 1 - D.center 1) +
      D.quadForm 1 1 * (p 1 - D.center 1) ^ 2 = 1 ↔
    p 0 * (D.quadForm 0 0 * p 0 + D.quadForm 0 1 * p 1 +
      -(D.quadForm 0 0 * D.center 0 + D.quadForm 0 1 * D.center 1) * 1) +
    p 1 * (D.quadForm 0 1 * p 0 + D.quadForm 1 1 * p 1 +
      -(D.quadForm 0 1 * D.center 0 + D.quadForm 1 1 * D.center 1) * 1) +
    1 * (-(D.quadForm 0 0 * D.center 0 + D.quadForm 0 1 * D.center 1) * p 0 +
      -(D.quadForm 0 1 * D.center 0 + D.quadForm 1 1 * D.center 1) * p 1 +
      (D.center 0 * (D.quadForm 0 0 * D.center 0 + D.quadForm 0 1 * D.center 1) +
        D.center 1 * (D.quadForm 0 1 * D.center 0 + D.quadForm 1 1 * D.center 1) - 1) * 1) = 0
  constructor <;> intro h <;> linarith

/-- Standard-form central conic $x^2/\alpha + y^2/\beta = 1$ centered at $C_0$ (`eq:1.3` when
$C_0 = 0$). -/
noncomputable def conicAt (C₀ : Plane) (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0) : CentralConic where
  center := C₀
  quadForm := Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  det_ne_zero := by
    rw [det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact mul_ne_zero (inv_ne_zero hα.ne') (inv_ne_zero hβ)
  exists_pos := ⟨![1, 0], by
    rw [quadEval2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, mul_zero, add_zero,
      mul_one, one_mul]
    exact inv_pos.mpr hα⟩

/-- Standard-form central conic $x^2/\alpha + y^2/\beta = 1$ centered at the origin (`eq:1.3`). -/
noncomputable def standardConic (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0) : CentralConic :=
  conicAt 0 α β hα hβ

@[simp]
theorem conicAt_center (C₀ : Plane) (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0) :
    (conicAt C₀ α β hα hβ).center = C₀ := by rfl

@[simp]
theorem standardConic_center (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0) :
    (standardConic α β hα hβ).center = 0 := by rfl

theorem mem_conicAt_locus_iff (C₀ : Plane) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (p : Plane) :
    p ∈ (conicAt C₀ α β hα hβ).locus ↔
      (p 0 - C₀ 0) ^ 2 / α + (p 1 - C₀ 1) ^ 2 / β = 1 := by
  rw [mem_locus_coords]
  have hc0 : (conicAt C₀ α β hα hβ).center = C₀ := conicAt_center C₀ α β hα hβ
  have h00 : (conicAt C₀ α β hα hβ).quadForm 0 0 = α⁻¹ := rfl
  have h01 : (conicAt C₀ α β hα hβ).quadForm 0 1 = 0 := rfl
  have h11 : (conicAt C₀ α β hα hβ).quadForm 1 1 = β⁻¹ := rfl
  rw [hc0, h00, h01, h11]
  simp only [div_eq_inv_mul]
  ring_nf

theorem mem_standardConic_locus_iff {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (p : Plane) :
    p ∈ (standardConic α β hα hβ).locus ↔ p 0 ^ 2 / α + p 1 ^ 2 / β = 1 := by
  simpa [standardConic] using mem_conicAt_locus_iff 0 hα hβ p

theorem conicAt_ellipse_locus_eq_axisEllipseBoundary (C₀ : Plane) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (conicAt C₀ (a ^ 2) (b ^ 2) (sq_pos_of_pos ha) (pow_ne_zero 2 hb.ne')).locus =
      EuclideanGeometry.axisEllipseBoundary C₀ a b := by
  ext p
  rw [mem_conicAt_locus_iff, EuclideanGeometry.mem_axisEllipseBoundary_iff]

theorem conicAt_invQuadForm (C₀ : Plane) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    (conicAt C₀ α β hα hβ).invQuadForm = Matrix.of ![![α, 0], ![0, β]] := by
  rw [invQuadForm_def, Matrix.inv_def, Ring.inverse_eq_inv']
  have h00 : (conicAt C₀ α β hα hβ).quadForm 0 0 = α⁻¹ := rfl
  have h01 : (conicAt C₀ α β hα hβ).quadForm 0 1 = 0 := rfl
  have h10 : (conicAt C₀ α β hα hβ).quadForm 1 0 = 0 := rfl
  have h11 : (conicAt C₀ α β hα hβ).quadForm 1 1 = β⁻¹ := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [det_fin_two, adjugate_fin_two, h00, h01, h10, h11] <;>
    field_simp [hα.ne', hβ]

theorem conicAt_alpha (C₀ : Plane) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (conicAt C₀ α β hα hβ).alpha = α := by
  rw [alpha_def, conicAt_invQuadForm]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : Real.sqrt ((α - β) ^ 2 + 4 * 0 ^ 2) = α - β := by
    rw [show (α - β) ^ 2 + 4 * (0 : ℝ) ^ 2 = (α - β) ^ 2 by ring]
    exact Real.sqrt_sq (sub_nonneg.mpr hβα)
  rw [hsq]
  ring

theorem conicAt_beta (C₀ : Plane) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (conicAt C₀ α β hα hβ).beta = β := by
  rw [beta_def, conicAt_invQuadForm]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : Real.sqrt ((α - β) ^ 2 + 4 * 0 ^ 2) = α - β := by
    rw [show (α - β) ^ 2 + 4 * (0 : ℝ) ^ 2 = (α - β) ^ 2 by ring]
    exact Real.sqrt_sq (sub_nonneg.mpr hβα)
  rw [hsq]
  ring

/-- Image of a central conic $\mathcal{D}$ under the homothety $\mathcal{H}_{P, k}$ ($k \ne 0$). -/
noncomputable def mapHomothety (P : Plane) (k : ℝ) (hk : k ≠ 0) (D : CentralConic) :
    CentralConic where
  center := AffineMap.homothety P k D.center
  quadForm := (k ^ 2)⁻¹ • D.quadForm
  isSymm := D.isSymm.smul _
  det_ne_zero := by
    rw [det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero 2 hk))) D.det_ne_zero
  exists_pos := by
    obtain ⟨v, hv⟩ := D.exists_pos
    refine ⟨v, ?_⟩
    rw [quadEval2_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hk)) hv

@[simp]
theorem mapHomothety_center (P : Plane) (k : ℝ) (hk : k ≠ 0) (D : CentralConic) :
    (D.mapHomothety P k hk).center = AffineMap.homothety P k D.center := by rfl

theorem mapHomothety_locus (P : Plane) (k : ℝ) (hk : k ≠ 0) (D : CentralConic) :
    (D.mapHomothety P k hk).locus = AffineMap.homothety P k '' D.locus := by
  ext q
  simp only [mem_locus_iff, Set.mem_image]
  have hc : (D.mapHomothety P k hk).center = AffineMap.homothety P k D.center := rfl
  have hqA : (D.mapHomothety P k hk).quadForm = (k ^ 2)⁻¹ • D.quadForm := rfl
  rw [hc, hqA]
  constructor
  · intro hq
    refine ⟨AffineMap.homothety P k⁻¹ q, ?_, ?_⟩
    · have hsub : AffineMap.homothety P k⁻¹ q - D.center =
          k⁻¹ • (q - AffineMap.homothety P k D.center) := by
        ext i
        simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
        field_simp [hk]
        ring
      rw [hsub, quadEval2_def, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]
      rw [quadEval2_def, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
      have hsq : k⁻¹ * (k⁻¹ * dotProduct (WithLp.ofLp (q - AffineMap.homothety P k D.center))
          (D.quadForm *ᵥ WithLp.ofLp (q - AffineMap.homothety P k D.center))) =
          (k ^ 2)⁻¹ * dotProduct (WithLp.ofLp (q - AffineMap.homothety P k D.center))
            (D.quadForm *ᵥ WithLp.ofLp (q - AffineMap.homothety P k D.center)) := by ring
      linarith
    · ext i
      simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      field_simp [hk]
      ring
  · rintro ⟨p, hp, rfl⟩
    have hsub : AffineMap.homothety P k p - AffineMap.homothety P k D.center =
        k • (p - D.center) := by
      ext i
      simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      ring
    rw [hsub, quadEval2_def, WithLp.ofLp_smul, smul_mulVec, mulVec_smul, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [quadEval2_def] at hp
    rw [hp]
    field_simp [hk]

end CentralConic

/-! ### Triangle Geometry Definitions -/

/-- The infinite sideline of triangle `T` opposite to vertex `i : Fin 3`. -/
noncomputable def sideline (T : Affine.Triangle ℝ Plane) (i : Fin 3) : AffineSubspace ℝ Plane :=
  affineSpan ℝ (T.points '' ({i}ᶜ : Set (Fin 3)))

theorem sideline_def (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    sideline T i = affineSpan ℝ (T.points '' ({i}ᶜ : Set (Fin 3))) := by rfl

theorem sideline_zero (T : Affine.Triangle ℝ Plane) :
    sideline T 0 = line[ℝ, T.points 1, T.points 2] := by
  rw [sideline_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

theorem sideline_one (T : Affine.Triangle ℝ Plane) :
    sideline T 1 = line[ℝ, T.points 2, T.points 0] := by
  rw [sideline_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact Or.inr rfl
    · exact absurd rfl hj
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩

theorem sideline_two (T : Affine.Triangle ℝ Plane) :
    sideline T 2 = line[ℝ, T.points 0, T.points 1] := by
  rw [sideline_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hj
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

/-- The unoriented interior angle of triangle `T` at vertex `i : Fin 3`. -/
noncomputable def interiorAngle (T : Affine.Triangle ℝ Plane) (i : Fin 3) : ℝ :=
  match i with
  | 0 => ∠ (T.points 1) (T.points 0) (T.points 2)
  | 1 => ∠ (T.points 2) (T.points 1) (T.points 0)
  | 2 => ∠ (T.points 0) (T.points 2) (T.points 1)

@[simp]
theorem interiorAngle_zero (T : Affine.Triangle ℝ Plane) :
    interiorAngle T 0 = ∠ (T.points 1) (T.points 0) (T.points 2) := by rfl

@[simp]
theorem interiorAngle_one (T : Affine.Triangle ℝ Plane) :
    interiorAngle T 1 = ∠ (T.points 2) (T.points 1) (T.points 0) := by rfl

@[simp]
theorem interiorAngle_two (T : Affine.Triangle ℝ Plane) :
    interiorAngle T 2 = ∠ (T.points 0) (T.points 2) (T.points 1) := by rfl

/-- Predicate that a triangle has a right angle ($\pi / 2$). -/
def IsRightTriangle (T : Affine.Triangle ℝ Plane) : Prop :=
  ∃ i : Fin 3, interiorAngle T i = Real.pi / 2

/-- Predicate that a triangle is oblique (has no right angle). -/
def IsObliqueTriangle (T : Affine.Triangle ℝ Plane) : Prop :=
  ∀ i : Fin 3, interiorAngle T i ≠ Real.pi / 2

/-- Predicate that all three interior angles of `T` are strictly acute ($< \pi / 2$). -/
def IsAcuteTriangle (T : Affine.Triangle ℝ Plane) : Prop :=
  ∀ i : Fin 3, interiorAngle T i < Real.pi / 2

/-- Predicate that `T` has an obtuse interior angle ($> \pi / 2$). -/
def IsObtuseTriangle (T : Affine.Triangle ℝ Plane) : Prop :=
  ∃ i : Fin 3, Real.pi / 2 < interiorAngle T i

@[simp]
theorem isRightTriangle_iff (T : Affine.Triangle ℝ Plane) :
    IsRightTriangle T ↔ ∃ i : Fin 3, interiorAngle T i = Real.pi / 2 := by rfl

@[simp]
theorem isObliqueTriangle_iff (T : Affine.Triangle ℝ Plane) :
    IsObliqueTriangle T ↔ ∀ i : Fin 3, interiorAngle T i ≠ Real.pi / 2 := by rfl

@[simp]
theorem isAcuteTriangle_iff (T : Affine.Triangle ℝ Plane) :
    IsAcuteTriangle T ↔ ∀ i : Fin 3, interiorAngle T i < Real.pi / 2 := by rfl

@[simp]
theorem isObtuseTriangle_iff (T : Affine.Triangle ℝ Plane) :
    IsObtuseTriangle T ↔ ∃ i : Fin 3, Real.pi / 2 < interiorAngle T i := by rfl

theorem isObliqueTriangle_iff_not_isRightTriangle (T : Affine.Triangle ℝ Plane) :
    IsObliqueTriangle T ↔ ¬ IsRightTriangle T := by
  simp [IsObliqueTriangle, IsRightTriangle]

/-- Triangle `T` is circumscribed about central conic `D` (equivalently, `D` is inscribed in `T`)
if all three sidelines of `T` are tangent to `D`. -/
def IsCircumscribed (T : Affine.Triangle ℝ Plane) (D : CentralConic) : Prop :=
  ∀ i : Fin 3, D.IsTangent (sideline T i)

theorem isCircumscribed_def (T : Affine.Triangle ℝ Plane) (D : CentralConic) :
    IsCircumscribed T D = ∀ i : Fin 3, D.IsTangent (sideline T i) := by rfl

@[simp]
theorem isCircumscribed_iff (T : Affine.Triangle ℝ Plane) (D : CentralConic) :
    IsCircumscribed T D ↔ ∀ i : Fin 3, D.IsTangent (sideline T i) := by rfl

/-- Triangle `T` is inscribed in central conic `D` (equivalently, `D` is circumscribed about `T`)
if all three vertices of `T` lie on `D.locus`. -/
def IsInscribedIn (T : Affine.Triangle ℝ Plane) (D : CentralConic) : Prop :=
  ∀ i : Fin 3, T.points i ∈ D.locus

@[simp]
theorem isInscribedIn_iff (T : Affine.Triangle ℝ Plane) (D : CentralConic) :
    IsInscribedIn T D ↔ ∀ i : Fin 3, T.points i ∈ D.locus := by rfl

/-- Membership in the Poncelet family $\mathcal{P}(S, \mathcal{D})$ of nondegenerate triangles
having circumcircle $S$ and circumscribed about central conic $\mathcal{D}$. -/
def IsInPonceletFamily (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
    (T : Affine.Triangle ℝ Plane) : Prop :=
  T.circumsphere = S ∧ IsCircumscribed T D

@[simp]
theorem isInPonceletFamily_iff (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
    (T : Affine.Triangle ℝ Plane) :
    IsInPonceletFamily S D T ↔ T.circumsphere = S ∧ IsCircumscribed T D := by rfl

/-- Predicate that a circle $S$ and central conic $\mathcal{D}$ form a real $3$-Poncelet pair. -/
def IsThreePonceletPair (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) : Prop :=
  ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T

@[simp]
theorem isThreePonceletPair_iff (S : EuclideanGeometry.Sphere Plane) (D : CentralConic) :
    IsThreePonceletPair S D ↔ ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T := by rfl

/-- Nine-point center $N$ of triangle `T` (midpoint of its circumcenter and orthocenter). -/
noncomputable def ninePointCenter (T : Affine.Triangle ℝ Plane) : Plane :=
  midpoint ℝ T.circumcenter T.orthocenter

theorem ninePointCenter_def (T : Affine.Triangle ℝ Plane) :
    ninePointCenter T = midpoint ℝ T.circumcenter T.orthocenter := by rfl

/-- De Longchamps point $L$ of triangle `T` (reflection of the orthocenter across the
circumcenter). -/
noncomputable def deLongchampsPoint (T : Affine.Triangle ℝ Plane) : Plane :=
  Equiv.pointReflection T.circumcenter T.orthocenter

theorem deLongchampsPoint_def (T : Affine.Triangle ℝ Plane) :
    deLongchampsPoint T = Equiv.pointReflection T.circumcenter T.orthocenter := by rfl

/-- Medial triangle of `T`, obtained by applying $\mathcal{H}_{G, -1/2}$ to `T` (whose vertices
are the midpoints of the sides opposite $A, B, C$). -/
noncomputable def medialTriangle (T : Affine.Triangle ℝ Plane) : Affine.Triangle ℝ Plane :=
  T.map (AffineMap.homothety T.centroid (-1 / 2 : ℝ))
    (fun _ _ h ↦ (AffineMap.homothety_inj T.centroid (by norm_num : (-1 / 2 : ℝ) ≠ 0)).mp h)

theorem medialTriangle_def (T : Affine.Triangle ℝ Plane) :
    medialTriangle T =
      T.map (AffineMap.homothety T.centroid (-1 / 2 : ℝ))
        (fun _ _ h ↦ (AffineMap.homothety_inj T.centroid (by norm_num : (-1 / 2 : ℝ) ≠ 0)).mp h) :=
  by rfl

@[simp]
theorem medialTriangle_points (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (medialTriangle T).points i =
      AffineMap.homothety T.centroid (-1 / 2 : ℝ) (T.points i) := by rfl

/-- Anticomplementary triangle of `T`, obtained by applying $\mathcal{H}_{G, -2}$ to `T`
(reflecting each vertex across the midpoint of the opposite side). -/
noncomputable def anticomplementaryTriangle (T : Affine.Triangle ℝ Plane) :
    Affine.Triangle ℝ Plane :=
  T.map (AffineMap.homothety T.centroid (-2 : ℝ))
    (fun _ _ h ↦ (AffineMap.homothety_inj T.centroid (by norm_num : (-2 : ℝ) ≠ 0)).mp h)

theorem anticomplementaryTriangle_def (T : Affine.Triangle ℝ Plane) :
    anticomplementaryTriangle T =
      T.map (AffineMap.homothety T.centroid (-2 : ℝ))
        (fun _ _ h ↦ (AffineMap.homothety_inj T.centroid (by norm_num : (-2 : ℝ) ≠ 0)).mp h) :=
  by rfl

@[simp]
theorem anticomplementaryTriangle_points (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (anticomplementaryTriangle T).points i =
      AffineMap.homothety T.centroid (-2 : ℝ) (T.points i) := by rfl

/-- Sequence of iterated anticomplementary triangles $\mathcal{H}_{G, (-2)^n}(\triangle ABC)$. -/
noncomputable def anticomplementarySeq (T : Affine.Triangle ℝ Plane) (n : ℕ) :
    Affine.Triangle ℝ Plane :=
  T.map (AffineMap.homothety T.centroid ((-2 : ℝ) ^ n))
    (fun _ _ h ↦ (AffineMap.homothety_inj T.centroid (pow_ne_zero n (by norm_num))).mp h)

@[simp]
theorem anticomplementarySeq_points (T : Affine.Triangle ℝ Plane) (n : ℕ) (i : Fin 3) :
    (anticomplementarySeq T n).points i =
      AffineMap.homothety T.centroid ((-2 : ℝ) ^ n) (T.points i) := by rfl

/-- Sequence of iterated medial triangles $\mathcal{H}_{G, (-1/2)^n}(\triangle ABC)$. -/
noncomputable def medialSeq (T : Affine.Triangle ℝ Plane) (n : ℕ) : Affine.Triangle ℝ Plane :=
  T.map (AffineMap.homothety T.centroid ((-1 / 2 : ℝ) ^ n))
    (fun _ _ h ↦ (AffineMap.homothety_inj T.centroid (pow_ne_zero n (by norm_num))).mp h)

@[simp]
theorem medialSeq_points (T : Affine.Triangle ℝ Plane) (n : ℕ) (i : Fin 3) :
    (medialSeq T n).points i =
      AffineMap.homothety T.centroid ((-1 / 2 : ℝ) ^ n) (T.points i) := by rfl

/-- The three altitude feet $(H_A, H_B, H_C)$ of triangle `T`. -/
noncomputable def orthicPoints (T : Affine.Triangle ℝ Plane) : Fin 3 → Plane :=
  T.altitudeFoot

@[simp]
theorem orthicPoints_apply (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    orthicPoints T i = T.altitudeFoot i := by rfl

/-- Radius $r_p = \sqrt{\lvert AH \rvert \cdot \lvert H H_A \rvert}$ of the polar circle of an
obtuse triangle. -/
noncomputable def polarCircleRadius (T : Affine.Triangle ℝ Plane) : ℝ :=
  Real.sqrt (dist (T.points 0) T.orthocenter * dist T.orthocenter (T.altitudeFoot 0))

theorem polarCircleRadius_def (T : Affine.Triangle ℝ Plane) :
    polarCircleRadius T =
      Real.sqrt (dist (T.points 0) T.orthocenter * dist T.orthocenter (T.altitudeFoot 0)) :=
  by rfl

/-- The polar circle of an obtuse triangle `T`, centered at its orthocenter $H$ with radius
`polarCircleRadius T`. -/
noncomputable def polarCircle (T : Affine.Triangle ℝ Plane) : EuclideanGeometry.Sphere Plane where
  center := T.orthocenter
  radius := polarCircleRadius T

@[simp]
theorem polarCircle_center (T : Affine.Triangle ℝ Plane) :
    (polarCircle T).center = T.orthocenter := by rfl

@[simp]
theorem polarCircle_radius (T : Affine.Triangle ℝ Plane) :
    (polarCircle T).radius = polarCircleRadius T := by rfl

/-- Explicit vertex $T_i$ of the tangential triangle of `T`, equal to the pole of `sideline T i`
with respect to the circumcircle `T.circumsphere`. -/
noncomputable def tangentialPoints (T : Affine.Triangle ℝ Plane) (i : Fin 3) : Plane :=
  let O := T.circumcenter
  let R := T.circumradius
  let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
  let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
  let u := T.points j - O
  let v := T.points k - O
  let d := u 0 * v 1 - u 1 * v 0
  O + pt (R ^ 2 * (v 1 - u 1) / d) (R ^ 2 * (u 0 - v 0) / d)

theorem tangentialPoints_def (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    tangentialPoints T i =
      let O := T.circumcenter
      let R := T.circumradius
      let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
      let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
      let u := T.points j - O
      let v := T.points k - O
      let d := u 0 * v 1 - u 1 * v 0
      O + pt (R ^ 2 * (v 1 - u 1) / d) (R ^ 2 * (u 0 - v 0) / d) := by rfl

end Papers.arxiv_2603_28822
