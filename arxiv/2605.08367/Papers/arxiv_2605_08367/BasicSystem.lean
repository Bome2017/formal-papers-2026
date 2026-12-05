module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.PrincipalFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Metric Formulas, Compatibility PDEs, and General-Type Equivalence

This module formalizes Section 2 (lines 180–210) and the general-type remark of Section 3
(lines 276–281) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.PrincipalFrame`:

1. Smoothness of $\sqrt{E}$ and $\sqrt{G}$ on a spacelike surface, together with the metric
   derivative identities $(\sqrt{E})_v = -\sqrt{E}\sqrt{G}\gamma_1$,
   $(\sqrt{G})_u = -\sqrt{E}\sqrt{G}\gamma_2$, and the quotient and logarithmic expressions for
   $\gamma_1$ and $\gamma_2$ (equation (2.3)).
2. The flat-ambient commutator identity
   $\nabla'_x(\nabla'_y W) - \nabla'_y(\nabla'_x W) = \gamma_2 \nabla'_y W - \gamma_1 \nabla'_x W$
   for smooth vector fields $W : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^4_1$, and the
   resulting six Gauss–Codazzi–Ricci compatibility PDEs (`SatisfiesBasicSystemOn`,
   equation (2.4)) satisfied by every marginally trapped surface in principal parameters
   (`satisfiesBasicSystemOn_of_isPrincipalParamOn`).
3. Equivalence between the algebraic non-degeneracy condition $4\nu^2 + 4\lambda^2 - 1 \neq 0$,
   the curvature inequality $K^2 + \varkappa^2 \neq \mu^2$, and `IsGeneralTypeOn`.

## Main declarations

- `Papers.arxiv_2605_08367.IsSpacelikeSurfaceOn.contDiffOn_sqrt_firstFundE`,
  `Papers.arxiv_2605_08367.IsSpacelikeSurfaceOn.contDiffOn_sqrt_firstFundG`
- `Papers.arxiv_2605_08367.IsPrincipalParamOn.partialV_sqrt_firstFundE`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.partialU_sqrt_firstFundG`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomGamma1_eq_neg_partialV_sqrt_div`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomGamma1_eq_neg_inv_sqrt_mul_partialV_log_sqrt`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomGamma2_eq_neg_partialU_sqrt_div`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.geomGamma2_eq_neg_inv_sqrt_mul_partialU_log_sqrt`
- `Papers.arxiv_2605_08367.SatisfiesBasicSystemOn`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongX_derivAlongY_sub`,
  `Papers.arxiv_2605_08367.satisfiesBasicSystemOn_of_isPrincipalParamOn`
- `Papers.arxiv_2605_08367.IsPrincipalParamOn.four_mul_sq_add_sq_sub_one_eq_zero_iff`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.four_mul_sq_add_sq_sub_one_ne_zero_iff`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.isGeneralTypeOn_iff_four_mul`

## Source correspondence

- `canpmts.tex`, Section 2 (lines 180–210) and Section 3 Remark 3.1
  (lines 276–281):
  - Metric formulas (2.3) (lines 180–187):
    `IsPrincipalParamOn.geomGamma1_eq_neg_partialV_sqrt_div`,
    `IsPrincipalParamOn.geomGamma1_eq_neg_inv_sqrt_mul_partialV_log_sqrt`,
    `IsPrincipalParamOn.geomGamma2_eq_neg_partialU_sqrt_div`,
    `IsPrincipalParamOn.geomGamma2_eq_neg_inv_sqrt_mul_partialU_log_sqrt`
  - Basic compatibility PDE system (2.4) (lines 190–209):
    `SatisfiesBasicSystemOn`, `satisfiesBasicSystemOn_of_isPrincipalParamOn`
  - General-type remark (lines 276–281):
    `IsPrincipalParamOn.four_mul_sq_add_sq_sub_one_eq_zero_iff`,
    `IsPrincipalParamOn.four_mul_sq_add_sq_sub_one_ne_zero_iff`,
    `IsPrincipalParamOn.isGeneralTypeOn_iff_four_mul`
-/

@[expose] public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section MetricFormulas

/-- Smoothness of `q ↦ Real.sqrt (firstFundE z q)` on `D` for a spacelike surface `z`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_sqrt_firstFundE {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) :
    ContDiffOn ℝ ∞ (fun q ↦ Real.sqrt (firstFundE z q)) D :=
  hz.contDiffOn_firstFundE.sqrt fun _ hp ↦ hz.firstFundE_ne_zero hp

/-- Smoothness of `q ↦ Real.sqrt (firstFundG z q)` on `D` for a spacelike surface `z`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_sqrt_firstFundG {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) :
    ContDiffOn ℝ ∞ (fun q ↦ Real.sqrt (firstFundG z q)) D :=
  hz.contDiffOn_firstFundG.sqrt fun _ hp ↦ hz.firstFundG_ne_zero hp

private lemma partialV_sqrtE_mul_geomX_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.sqrt (firstFundE z q)) p • geomX z p +
      (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) •
        derivAlongY z (geomX z) p =
    partialU (fun q ↦ Real.sqrt (firstFundG z q)) p • geomY z p +
      (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) •
        derivAlongX z (geomY z) p := by
  have hS := hz.isSpacelikeSurfaceOn
  have hD := hS.isOpen
  have hEs : Real.sqrt (firstFundE z p) ≠ 0 := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hGs : Real.sqrt (firstFundG z p) ≠ 0 := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  have heqU : (fun q ↦ Real.sqrt (firstFundE z q) • geomX z q) =ᶠ[𝓝 p] partialU z := by
    filter_upwards [hD.mem_nhds hp] with q hq
    rw [geomX_def, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hS.firstFundE_pos hq)).ne', one_smul]
  have heqV : (fun q ↦ Real.sqrt (firstFundG z q) • geomY z q) =ᶠ[𝓝 p] partialV z := by
    filter_upwards [hD.mem_nhds hp] with q hq
    rw [geomY_def, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hS.firstFundG_pos hq)).ne', one_smul]
  have hVU : partialV (partialU z) p =
      partialV (fun q ↦ Real.sqrt (firstFundE z q)) p • geomX z p +
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) •
          derivAlongY z (geomX z) p := by
    rw [← EventuallyEq.partialV_eq heqU,
      partialV_smul (differentiableAt_sliceV_of_contDiffOn hS.contDiffOn_sqrt_firstFundE hD hp)
        (differentiableAt_sliceV_of_contDiffOn hS.contDiffOn_geomX hD hp),
      derivAlongY_def, smul_smul, mul_assoc, mul_inv_cancel₀ hGs, mul_one]
  have hUV : partialU (partialV z) p =
      partialU (fun q ↦ Real.sqrt (firstFundG z q)) p • geomY z p +
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) •
          derivAlongX z (geomY z) p := by
    rw [← EventuallyEq.partialU_eq heqV,
      partialU_smul (differentiableAt_sliceU_of_contDiffOn hS.contDiffOn_sqrt_firstFundG hD hp)
        (differentiableAt_sliceU_of_contDiffOn hS.contDiffOn_geomY hD hp),
      derivAlongX_def, smul_smul, mul_comm (Real.sqrt (firstFundE z p)),
      mul_assoc, mul_inv_cancel₀ hEs, mul_one]
  rw [← hVU, ← hUV, partialU_partialV_eq_partialV_partialU hS.contDiffOn hD hp]

private lemma frame_inner_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (geomX z p) (geomX z p) = 1 ∧
    minkowski31Inner (geomY z p) (geomX z p) = 0 ∧
    minkowski31Inner (geomN1 z p) (geomX z p) = 0 ∧
    minkowski31Inner (geomN2 z p) (geomX z p) = 0 := by
  have hg := hz.frame_gram hp
  exact ⟨hg.1, by rw [minkowski31Inner_comm, hg.2.2.1],
    by rw [minkowski31Inner_comm, hg.2.2.2.2.2.2.1],
    by rw [minkowski31Inner_comm, hg.2.2.2.2.2.2.2.1]⟩

private lemma frame_inner_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (geomX z p) (geomY z p) = 0 ∧
    minkowski31Inner (geomY z p) (geomY z p) = 1 ∧
    minkowski31Inner (geomN1 z p) (geomY z p) = 0 ∧
    minkowski31Inner (geomN2 z p) (geomY z p) = 0 := by
  have hg := hz.frame_gram hp
  exact ⟨hg.2.2.1, hg.2.1,
    by rw [minkowski31Inner_comm, hg.2.2.2.2.2.2.2.2.1],
    by rw [minkowski31Inner_comm, hg.2.2.2.2.2.2.2.2.2]⟩

private lemma frame_inner_geomN2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (geomX z p) (geomN2 z p) = 0 ∧
    minkowski31Inner (geomY z p) (geomN2 z p) = 0 ∧
    minkowski31Inner (geomN1 z p) (geomN2 z p) = -1 ∧
    minkowski31Inner (geomN2 z p) (geomN2 z p) = 0 := by
  have hg := hz.frame_gram hp
  exact ⟨hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2, hg.2.2.2.2.2.1, hg.2.2.2.2.1⟩

/-- Metric derivative formula $(\sqrt{E})_v = -\sqrt{E}\sqrt{G}\gamma_1$ under principal
parameters. -/
theorem IsPrincipalParamOn.partialV_sqrt_firstFundE {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ Real.sqrt (firstFundE z q)) p =
      -Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomGamma1 z p := by
  have h := congr_arg (minkowski31Inner · (geomX z p)) (partialV_sqrtE_mul_geomX_eq hz hp)
  have hgx := frame_inner_geomX hz hp
  rw [hz.derivAlongY_geomX hp, hz.derivAlongX_geomY hp] at h
  simp only [minkowski31Inner_add_left, minkowski31Inner_smul_left,
    hgx.1, hgx.2.1, hgx.2.2.1, hgx.2.2.2] at h
  linarith

/-- Metric derivative formula $(\sqrt{G})_u = -\sqrt{E}\sqrt{G}\gamma_2$ under principal
parameters. -/
theorem IsPrincipalParamOn.partialU_sqrt_firstFundG {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ Real.sqrt (firstFundG z q)) p =
      -Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomGamma2 z p := by
  have h := congr_arg (minkowski31Inner · (geomY z p)) (partialV_sqrtE_mul_geomX_eq hz hp)
  have hgy := frame_inner_geomY hz hp
  rw [hz.derivAlongY_geomX hp, hz.derivAlongX_geomY hp] at h
  simp only [minkowski31Inner_add_left, minkowski31Inner_smul_left,
    hgy.1, hgy.2.1, hgy.2.2.1, hgy.2.2.2] at h
  linarith

/-- Quotient formula $\gamma_1 = -(\sqrt{E})_v / (\sqrt{E}\sqrt{G})$ under principal
parameters. -/
theorem IsPrincipalParamOn.geomGamma1_eq_neg_partialV_sqrt_div {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    geomGamma1 z p =
      -partialV (fun q ↦ Real.sqrt (firstFundE z q)) p /
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) := by
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  rw [hz.partialV_sqrt_firstFundE hp]
  field_simp [hEs, hGs]

/-- Logarithmic formula $\gamma_1 = -(\sqrt{G})^{-1} (\ln \sqrt{E})_v$ under principal
parameters. -/
theorem IsPrincipalParamOn.geomGamma1_eq_neg_inv_sqrt_mul_partialV_log_sqrt
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    geomGamma1 z p =
      -(Real.sqrt (firstFundG z p))⁻¹ *
        partialV (fun q ↦ Real.log (Real.sqrt (firstFundE z q))) p := by
  have hS := hz.isSpacelikeSurfaceOn
  have hEs := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  rw [hz.geomGamma1_eq_neg_partialV_sqrt_div hp,
    partialV_log (differentiableAt_sliceV_of_contDiffOn hS.contDiffOn_sqrt_firstFundE
      hS.isOpen hp) hEs]
  field_simp [hEs, hGs]

/-- Quotient formula $\gamma_2 = -(\sqrt{G})_u / (\sqrt{E}\sqrt{G})$ under principal
parameters. -/
theorem IsPrincipalParamOn.geomGamma2_eq_neg_partialU_sqrt_div {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    geomGamma2 z p =
      -partialU (fun q ↦ Real.sqrt (firstFundG z q)) p /
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) := by
  have hEs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne'
  rw [hz.partialU_sqrt_firstFundG hp]
  field_simp [hEs, hGs]

/-- Logarithmic formula $\gamma_2 = -(\sqrt{E})^{-1} (\ln \sqrt{G})_u$ under principal
parameters. -/
theorem IsPrincipalParamOn.geomGamma2_eq_neg_inv_sqrt_mul_partialU_log_sqrt
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    geomGamma2 z p =
      -(Real.sqrt (firstFundE z p))⁻¹ *
        partialU (fun q ↦ Real.log (Real.sqrt (firstFundG z q))) p := by
  have hS := hz.isSpacelikeSurfaceOn
  have hEs := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  rw [hz.geomGamma2_eq_neg_partialU_sqrt_div hp,
    partialU_log (differentiableAt_sliceU_of_contDiffOn hS.contDiffOn_sqrt_firstFundG
      hS.isOpen hp) hGs]
  field_simp [hEs, hGs]

end MetricFormulas

section BasicSystem

/-- The six Gauss–Codazzi–Ricci compatibility partial differential equations relating the metric
scales `sE`, `sG` ($\sqrt{E}$, $\sqrt{G}$) and the seven geometric functions
`ν, lam, μ, γ₁, γ₂, β₁, β₂` on a domain `D`. -/
def SatisfiesBasicSystemOn (sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D,
    2 * μ p * γ₂ p + μ p * β₁ p = partialU μ p / sE p ∧
    2 * μ p * γ₁ p + μ p * β₂ p = partialV μ p / sG p ∧
    2 * lam p * μ p =
      partialU γ₂ p / sE p + partialV γ₁ p / sG p - (γ₁ p ^ 2 + γ₂ p ^ 2) ∧
    2 * lam p * γ₂ p - 2 * ν p * γ₁ p - lam p * β₁ p + (1 + ν p) * β₂ p =
      partialU lam p / sE p - partialV ν p / sG p ∧
    2 * lam p * γ₁ p + 2 * ν p * γ₂ p + (1 - ν p) * β₁ p - lam p * β₂ p =
      partialU ν p / sE p + partialV lam p / sG p ∧
    γ₁ p * β₁ p - γ₂ p * β₂ p + 2 * ν p * μ p =
      -partialU β₂ p / sE p + partialV β₁ p / sG p

/-- Definitional unfolding of `SatisfiesBasicSystemOn`. -/
theorem satisfiesBasicSystemOn_def (sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SatisfiesBasicSystemOn sE sG ν lam μ γ₁ γ₂ β₁ β₂ D =
      (∀ p ∈ D,
        2 * μ p * γ₂ p + μ p * β₁ p = partialU μ p / sE p ∧
        2 * μ p * γ₁ p + μ p * β₂ p = partialV μ p / sG p ∧
        2 * lam p * μ p =
          partialU γ₂ p / sE p + partialV γ₁ p / sG p - (γ₁ p ^ 2 + γ₂ p ^ 2) ∧
        2 * lam p * γ₂ p - 2 * ν p * γ₁ p - lam p * β₁ p + (1 + ν p) * β₂ p =
          partialU lam p / sE p - partialV ν p / sG p ∧
        2 * lam p * γ₁ p + 2 * ν p * γ₂ p + (1 - ν p) * β₁ p - lam p * β₂ p =
          partialU ν p / sE p + partialV lam p / sG p ∧
        γ₁ p * β₁ p - γ₂ p * β₂ p + 2 * ν p * μ p =
          -partialU β₂ p / sE p + partialV β₁ p / sG p) := rfl

@[simp, grind =] theorem satisfiesBasicSystemOn_iff
    {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    SatisfiesBasicSystemOn sE sG ν lam μ γ₁ γ₂ β₁ β₂ D ↔
      ∀ p ∈ D,
        2 * μ p * γ₂ p + μ p * β₁ p = partialU μ p / sE p ∧
        2 * μ p * γ₁ p + μ p * β₂ p = partialV μ p / sG p ∧
        2 * lam p * μ p =
          partialU γ₂ p / sE p + partialV γ₁ p / sG p - (γ₁ p ^ 2 + γ₂ p ^ 2) ∧
        2 * lam p * γ₂ p - 2 * ν p * γ₁ p - lam p * β₁ p + (1 + ν p) * β₂ p =
          partialU lam p / sE p - partialV ν p / sG p ∧
        2 * lam p * γ₁ p + 2 * ν p * γ₂ p + (1 - ν p) * β₁ p - lam p * β₂ p =
          partialU ν p / sE p + partialV lam p / sG p ∧
        γ₁ p * β₁ p - γ₂ p * β₂ p + 2 * ν p * μ p =
          -partialU β₂ p / sE p + partialV β₁ p / sG p := Iff.rfl

/-- Domain restriction of `SatisfiesBasicSystemOn` to a subset `D' ⊆ D`. -/
theorem SatisfiesBasicSystemOn.mono {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    {D D' : Set (ℝ × ℝ)} (h : SatisfiesBasicSystemOn sE sG ν lam μ γ₁ γ₂ β₁ β₂ D)
    (hsub : D' ⊆ D) : SatisfiesBasicSystemOn sE sG ν lam μ γ₁ γ₂ β₁ β₂ D' :=
  fun p hp ↦ h p (hsub hp)

private lemma derivAlongX_congr_on {z W₁ W₂ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) {p : ℝ × ℝ} (hp : p ∈ D) (h : ∀ q ∈ D, W₁ q = W₂ q) :
    derivAlongX z W₁ p = derivAlongX z W₂ p := by
  have heq : W₁ =ᶠ[𝓝 p] W₂ := by filter_upwards [hD.mem_nhds hp] with q hq using h q hq
  rw [derivAlongX_def, derivAlongX_def, EventuallyEq.partialU_eq heq]

private lemma derivAlongY_congr_on {z W₁ W₂ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) {p : ℝ × ℝ} (hp : p ∈ D) (h : ∀ q ∈ D, W₁ q = W₂ q) :
    derivAlongY z W₁ p = derivAlongY z W₂ p := by
  have heq : W₁ =ᶠ[𝓝 p] W₂ := by filter_upwards [hD.mem_nhds hp] with q hq using h q hq
  rw [derivAlongY_def, derivAlongY_def, EventuallyEq.partialV_eq heq]

private lemma derivAlongX_add_of_contDiffOn {z W₁ W₂ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (h₁ : ContDiffOn ℝ ∞ W₁ D) (h₂ : ContDiffOn ℝ ∞ W₂ D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (fun q ↦ W₁ q + W₂ q) p = derivAlongX z W₁ p + derivAlongX z W₂ p := by
  rw [derivAlongX_def, derivAlongX_def, derivAlongX_def,
    partialU_add (differentiableAt_sliceU_of_contDiffOn h₁ hD hp)
      (differentiableAt_sliceU_of_contDiffOn h₂ hD hp), smul_add]

private lemma derivAlongY_add_of_contDiffOn {z W₁ W₂ : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (h₁ : ContDiffOn ℝ ∞ W₁ D) (h₂ : ContDiffOn ℝ ∞ W₂ D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongY z (fun q ↦ W₁ q + W₂ q) p = derivAlongY z W₁ p + derivAlongY z W₂ p := by
  rw [derivAlongY_def, derivAlongY_def, derivAlongY_def,
    partialV_add (differentiableAt_sliceV_of_contDiffOn h₁ hD hp)
      (differentiableAt_sliceV_of_contDiffOn h₂ hD hp), smul_add]

private lemma derivAlongX_smul_of_contDiffOn {z : ℝ × ℝ → Minkowski31} {f : ℝ × ℝ → ℝ}
    {W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) (hW : ContDiffOn ℝ ∞ W D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (fun q ↦ f q • W q) p =
      (partialU f p / Real.sqrt (firstFundE z p)) • W p + f p • derivAlongX z W p := by
  rw [derivAlongX_def, derivAlongX_def,
    partialU_smul (differentiableAt_sliceU_of_contDiffOn hf hD hp)
      (differentiableAt_sliceU_of_contDiffOn hW hD hp),
    smul_add, smul_smul, smul_smul, smul_smul,
    div_eq_inv_mul, mul_comm (f p) _]

private lemma derivAlongY_smul_of_contDiffOn {z : ℝ × ℝ → Minkowski31} {f : ℝ × ℝ → ℝ}
    {W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) (hW : ContDiffOn ℝ ∞ W D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongY z (fun q ↦ f q • W q) p =
      (partialV f p / Real.sqrt (firstFundG z p)) • W p + f p • derivAlongY z W p := by
  rw [derivAlongY_def, derivAlongY_def,
    partialV_smul (differentiableAt_sliceV_of_contDiffOn hf hD hp)
      (differentiableAt_sliceV_of_contDiffOn hW hD hp),
    smul_add, smul_smul, smul_smul, smul_smul,
    div_eq_inv_mul, mul_comm (f p) _]

/-- Flat-ambient commutator identity
$\nabla'_x(\nabla'_y W) - \nabla'_y(\nabla'_x W) = \gamma_2 \nabla'_y W - \gamma_1 \nabla'_x W$
for every smooth vector field `W : ℝ × ℝ → Minkowski31` along a marginally trapped surface in
principal parameters. -/
theorem IsPrincipalParamOn.derivAlongX_derivAlongY_sub {z W : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) (hW : ContDiffOn ℝ ∞ W D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (derivAlongY z W) p - derivAlongY z (derivAlongX z W) p =
      geomGamma2 z p • derivAlongY z W p - geomGamma1 z p • derivAlongX z W p := by
  have hS := hz.isSpacelikeSurfaceOn
  have hD := hS.isOpen
  have hEs := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hGs := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  have hinvE : ContDiffOn ℝ ∞ (fun q ↦ (Real.sqrt (firstFundE z q))⁻¹) D :=
    hS.contDiffOn_sqrt_firstFundE.inv fun _ hq ↦ (Real.sqrt_pos.mpr (hS.firstFundE_pos hq)).ne'
  have hinvG : ContDiffOn ℝ ∞ (fun q ↦ (Real.sqrt (firstFundG z q))⁻¹) D :=
    hS.contDiffOn_sqrt_firstFundG.inv fun _ hq ↦ (Real.sqrt_pos.mpr (hS.firstFundG_pos hq)).ne'
  have hXY : derivAlongX z (derivAlongY z W) p =
      geomGamma2 z p • derivAlongY z W p +
        ((Real.sqrt (firstFundE z p))⁻¹ * (Real.sqrt (firstFundG z p))⁻¹) •
          partialU (partialV W) p := by
    change derivAlongX z (fun q ↦ (Real.sqrt (firstFundG z q))⁻¹ • partialV W q) p = _
    rw [derivAlongX_smul_of_contDiffOn hD hinvG (ContDiffOn.partialV hW hD) hp,
      partialU_inv (differentiableAt_sliceU_of_contDiffOn hS.contDiffOn_sqrt_firstFundG hD hp) hGs,
      hz.partialU_sqrt_firstFundG hp, derivAlongY_def, derivAlongX_def, smul_smul, smul_smul]
    have hc : -(-Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomGamma2 z p) /
        Real.sqrt (firstFundG z p) ^ 2 / Real.sqrt (firstFundE z p) =
        geomGamma2 z p * (Real.sqrt (firstFundG z p))⁻¹ := by
      field_simp [hEs, hGs]
    rw [hc, mul_comm (Real.sqrt (firstFundG z p))⁻¹]
  have hYX : derivAlongY z (derivAlongX z W) p =
      geomGamma1 z p • derivAlongX z W p +
        ((Real.sqrt (firstFundE z p))⁻¹ * (Real.sqrt (firstFundG z p))⁻¹) •
          partialV (partialU W) p := by
    change derivAlongY z (fun q ↦ (Real.sqrt (firstFundE z q))⁻¹ • partialU W q) p = _
    rw [derivAlongY_smul_of_contDiffOn hD hinvE (ContDiffOn.partialU hW hD) hp,
      partialV_inv (differentiableAt_sliceV_of_contDiffOn hS.contDiffOn_sqrt_firstFundE hD hp) hEs,
      hz.partialV_sqrt_firstFundE hp, derivAlongX_def, derivAlongY_def, smul_smul, smul_smul]
    have hc : -(-Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomGamma1 z p) /
        Real.sqrt (firstFundE z p) ^ 2 / Real.sqrt (firstFundG z p) =
        geomGamma1 z p * (Real.sqrt (firstFundE z p))⁻¹ := by
      field_simp [hEs, hGs]
    rw [hc, mul_comm (Real.sqrt (firstFundE z p))⁻¹]
  rw [hXY, hYX, partialU_partialV_eq_partialV_partialU hW hD hp]
  abel

private lemma basicSystem_from_geomN1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    (2 * geomMu z p * geomGamma2 z p + geomMu z p * geomBeta1 z p =
      partialU (geomMu z) p / Real.sqrt (firstFundE z p)) ∧
    (2 * geomMu z p * geomGamma1 z p + geomMu z p * geomBeta2 z p =
      partialV (geomMu z) p / Real.sqrt (firstFundG z p)) ∧
    (geomGamma1 z p * geomBeta1 z p - geomGamma2 z p * geomBeta2 z p +
        2 * geomNu z p * geomMu z p =
      -partialU (geomBeta2 z) p / Real.sqrt (firstFundE z p) +
        partialV (geomBeta1 z) p / Real.sqrt (firstFundG z p)) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hM := hz.isMarginallyTrappedOn
  have hD := hS.isOpen
  have hcomm := hz.derivAlongX_derivAlongY_sub hS.contDiffOn_geomN1 hp
  have hCD_mX : ContDiffOn ℝ ∞ (fun q ↦ geomMu z q • geomX z q) D :=
    hM.contDiffOn_geomMu.smul hS.contDiffOn_geomX
  have hCD_b2N1 : ContDiffOn ℝ ∞ (fun q ↦ geomBeta2 z q • geomN1 z q) D :=
    hM.contDiffOn_geomBeta2.smul hS.contDiffOn_geomN1
  have hCD_mY : ContDiffOn ℝ ∞ (fun q ↦ geomMu z q • geomY z q) D :=
    hM.contDiffOn_geomMu.smul hS.contDiffOn_geomY
  have hCD_b1N1 : ContDiffOn ℝ ∞ (fun q ↦ geomBeta1 z q • geomN1 z q) D :=
    hM.contDiffOn_geomBeta1.smul hS.contDiffOn_geomN1
  have hXY : derivAlongX z (derivAlongY z (geomN1 z)) p =
      (partialU (geomMu z) p / Real.sqrt (firstFundE z p)) • geomX z p +
        geomMu z p • derivAlongX z (geomX z) p +
      ((partialU (geomBeta2 z) p / Real.sqrt (firstFundE z p)) • geomN1 z p +
        geomBeta2 z p • derivAlongX z (geomN1 z) p) := by
    rw [derivAlongX_congr_on hD hp (fun q hq ↦ hz.derivAlongY_geomN1 hq),
      derivAlongX_add_of_contDiffOn hD hCD_mX hCD_b2N1 hp,
      derivAlongX_smul_of_contDiffOn hD hM.contDiffOn_geomMu hS.contDiffOn_geomX hp,
      derivAlongX_smul_of_contDiffOn hD hM.contDiffOn_geomBeta2 hS.contDiffOn_geomN1 hp]
  have hYX : derivAlongY z (derivAlongX z (geomN1 z)) p =
      (partialV (geomMu z) p / Real.sqrt (firstFundG z p)) • geomY z p +
        geomMu z p • derivAlongY z (geomY z) p +
      ((partialV (geomBeta1 z) p / Real.sqrt (firstFundG z p)) • geomN1 z p +
        geomBeta1 z p • derivAlongY z (geomN1 z) p) := by
    rw [derivAlongY_congr_on hD hp (fun q hq ↦ hz.derivAlongX_geomN1 hq),
      derivAlongY_add_of_contDiffOn hD hCD_mY hCD_b1N1 hp,
      derivAlongY_smul_of_contDiffOn hD hM.contDiffOn_geomMu hS.contDiffOn_geomY hp,
      derivAlongY_smul_of_contDiffOn hD hM.contDiffOn_geomBeta1 hS.contDiffOn_geomN1 hp]
  rw [hXY, hYX, hz.derivAlongX_geomX hp, hz.derivAlongY_geomY hp,
    hz.derivAlongX_geomN1 hp, hz.derivAlongY_geomN1 hp] at hcomm
  refine ⟨?_, ?_, ?_⟩
  · have hx := congr_arg (minkowski31Inner · (geomX z p)) hcomm
    have hgx := frame_inner_geomX hz hp
    simp only [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hgx.1, hgx.2.1, hgx.2.2.1] at hx
    linear_combination -hx
  · have hy := congr_arg (minkowski31Inner · (geomY z p)) hcomm
    have hgy := frame_inner_geomY hz hp
    simp only [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hgy.1, hgy.2.1, hgy.2.2.1] at hy
    linear_combination hy
  · have hn2 := congr_arg (minkowski31Inner · (geomN2 z p)) hcomm
    have hgn2 := frame_inner_geomN2 hz hp
    simp only [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hgn2.1, hgn2.2.1, hgn2.2.2.1] at hn2
    linear_combination -hn2

private lemma basicSystem_from_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    (2 * geomLambda z p * geomMu z p =
      partialU (geomGamma2 z) p / Real.sqrt (firstFundE z p) +
        partialV (geomGamma1 z) p / Real.sqrt (firstFundG z p) -
        (geomGamma1 z p ^ 2 + geomGamma2 z p ^ 2)) ∧
    (2 * geomLambda z p * geomGamma2 z p - 2 * geomNu z p * geomGamma1 z p -
        geomLambda z p * geomBeta1 z p + (1 + geomNu z p) * geomBeta2 z p =
      partialU (geomLambda z) p / Real.sqrt (firstFundE z p) -
        partialV (geomNu z) p / Real.sqrt (firstFundG z p)) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hM := hz.isMarginallyTrappedOn
  have hD := hS.isOpen
  have hcomm := hz.derivAlongX_derivAlongY_sub hS.contDiffOn_geomX hp
  have h1nu : ContDiffOn ℝ ∞ (fun q ↦ 1 + geomNu z q) D :=
    contDiffOn_const.add hM.contDiffOn_geomNu
  have hV_1nu : partialV (fun q ↦ 1 + geomNu z q) p = partialV (geomNu z) p := by
    rw [partialV_add (differentiableAt_const 1)
      (differentiableAt_sliceV_of_contDiffOn hM.contDiffOn_geomNu hD hp),
      partialV_const, zero_add]
  have hCD_g2Y : ContDiffOn ℝ ∞ (fun q ↦ (-geomGamma2 z q) • geomY z q) D :=
    hM.contDiffOn_geomGamma2.neg.smul hS.contDiffOn_geomY
  have hCD_lN1 : ContDiffOn ℝ ∞ (fun q ↦ geomLambda z q • geomN1 z q) D :=
    hM.contDiffOn_geomLambda.smul hS.contDiffOn_geomN1
  have hCD_mN2 : ContDiffOn ℝ ∞ (fun q ↦ geomMu z q • geomN2 z q) D :=
    hM.contDiffOn_geomMu.smul hM.contDiffOn_geomN2
  have hCD_g1Y : ContDiffOn ℝ ∞ (fun q ↦ geomGamma1 z q • geomY z q) D :=
    hM.contDiffOn_geomGamma1.smul hS.contDiffOn_geomY
  have hCD_1nuN1 : ContDiffOn ℝ ∞ (fun q ↦ (1 + geomNu z q) • geomN1 z q) D :=
    h1nu.smul hS.contDiffOn_geomN1
  have hXY : derivAlongX z (derivAlongY z (geomX z)) p =
      (-partialU (geomGamma2 z) p / Real.sqrt (firstFundE z p)) • geomY z p +
        (-geomGamma2 z p) • derivAlongX z (geomY z) p +
      ((partialU (geomLambda z) p / Real.sqrt (firstFundE z p)) • geomN1 z p +
        geomLambda z p • derivAlongX z (geomN1 z) p) +
      ((partialU (geomMu z) p / Real.sqrt (firstFundE z p)) • geomN2 z p +
        geomMu z p • derivAlongX z (geomN2 z) p) := by
    rw [derivAlongX_congr_on hD hp (fun q hq ↦ hz.derivAlongY_geomX hq),
      derivAlongX_add_of_contDiffOn hD (hCD_g2Y.add hCD_lN1) hCD_mN2 hp,
      derivAlongX_add_of_contDiffOn hD hCD_g2Y hCD_lN1 hp,
      derivAlongX_smul_of_contDiffOn hD hM.contDiffOn_geomGamma2.neg hS.contDiffOn_geomY hp,
      derivAlongX_smul_of_contDiffOn hD hM.contDiffOn_geomLambda hS.contDiffOn_geomN1 hp,
      derivAlongX_smul_of_contDiffOn hD hM.contDiffOn_geomMu hM.contDiffOn_geomN2 hp,
      partialU_neg]
  have hYX : derivAlongY z (derivAlongX z (geomX z)) p =
      (partialV (geomGamma1 z) p / Real.sqrt (firstFundG z p)) • geomY z p +
        geomGamma1 z p • derivAlongY z (geomY z) p +
      ((partialV (geomNu z) p / Real.sqrt (firstFundG z p)) • geomN1 z p +
        (1 + geomNu z p) • derivAlongY z (geomN1 z) p) := by
    rw [derivAlongY_congr_on hD hp (fun q hq ↦ hz.derivAlongX_geomX hq),
      derivAlongY_add_of_contDiffOn hD hCD_g1Y hCD_1nuN1 hp,
      derivAlongY_smul_of_contDiffOn hD hM.contDiffOn_geomGamma1 hS.contDiffOn_geomY hp,
      derivAlongY_smul_of_contDiffOn hD h1nu hS.contDiffOn_geomN1 hp, hV_1nu]
  rw [hXY, hYX, hz.derivAlongX_geomY hp, hz.derivAlongX_geomN1 hp, hz.derivAlongX_geomN2 hp,
    hz.derivAlongY_geomY hp, hz.derivAlongY_geomN1 hp, hz.derivAlongY_geomX hp,
    hz.derivAlongX_geomX hp] at hcomm
  refine ⟨?_, ?_⟩
  · have hy := congr_arg (minkowski31Inner · (geomY z p)) hcomm
    have hgy := frame_inner_geomY hz hp
    simp only [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hgy.1, hgy.2.1, hgy.2.2.1, hgy.2.2.2] at hy
    linear_combination hy
  · have hn2 := congr_arg (minkowski31Inner · (geomN2 z p)) hcomm
    have hgn2 := frame_inner_geomN2 hz hp
    simp only [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hgn2.1, hgn2.2.1, hgn2.2.2.1, hgn2.2.2.2] at hn2
    linear_combination hn2

private lemma basicSystem_from_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * geomLambda z p * geomGamma1 z p + 2 * geomNu z p * geomGamma2 z p +
        (1 - geomNu z p) * geomBeta1 z p - geomLambda z p * geomBeta2 z p =
      partialU (geomNu z) p / Real.sqrt (firstFundE z p) +
        partialV (geomLambda z) p / Real.sqrt (firstFundG z p) := by
  have hS := hz.isSpacelikeSurfaceOn
  have hM := hz.isMarginallyTrappedOn
  have hD := hS.isOpen
  have hcomm := hz.derivAlongX_derivAlongY_sub hS.contDiffOn_geomY hp
  have h1sub : ContDiffOn ℝ ∞ (fun q ↦ 1 - geomNu z q) D :=
    contDiffOn_const.sub hM.contDiffOn_geomNu
  have hU_1sub : partialU (fun q ↦ 1 - geomNu z q) p = -partialU (geomNu z) p := by
    rw [partialU_sub (differentiableAt_const 1)
      (differentiableAt_sliceU_of_contDiffOn hM.contDiffOn_geomNu hD hp),
      partialU_const, zero_sub]
  have hCD_g2X : ContDiffOn ℝ ∞ (fun q ↦ geomGamma2 z q • geomX z q) D :=
    hM.contDiffOn_geomGamma2.smul hS.contDiffOn_geomX
  have hCD_1subN1 : ContDiffOn ℝ ∞ (fun q ↦ (1 - geomNu z q) • geomN1 z q) D :=
    h1sub.smul hS.contDiffOn_geomN1
  have hCD_g1X : ContDiffOn ℝ ∞ (fun q ↦ (-geomGamma1 z q) • geomX z q) D :=
    hM.contDiffOn_geomGamma1.neg.smul hS.contDiffOn_geomX
  have hCD_lN1 : ContDiffOn ℝ ∞ (fun q ↦ geomLambda z q • geomN1 z q) D :=
    hM.contDiffOn_geomLambda.smul hS.contDiffOn_geomN1
  have hCD_mN2 : ContDiffOn ℝ ∞ (fun q ↦ geomMu z q • geomN2 z q) D :=
    hM.contDiffOn_geomMu.smul hM.contDiffOn_geomN2
  have hXY : derivAlongX z (derivAlongY z (geomY z)) p =
      (partialU (geomGamma2 z) p / Real.sqrt (firstFundE z p)) • geomX z p +
        geomGamma2 z p • derivAlongX z (geomX z) p +
      ((-partialU (geomNu z) p / Real.sqrt (firstFundE z p)) • geomN1 z p +
        (1 - geomNu z p) • derivAlongX z (geomN1 z) p) := by
    rw [derivAlongX_congr_on hD hp (fun q hq ↦ hz.derivAlongY_geomY hq),
      derivAlongX_add_of_contDiffOn hD hCD_g2X hCD_1subN1 hp,
      derivAlongX_smul_of_contDiffOn hD hM.contDiffOn_geomGamma2 hS.contDiffOn_geomX hp,
      derivAlongX_smul_of_contDiffOn hD h1sub hS.contDiffOn_geomN1 hp, hU_1sub]
  have hYX : derivAlongY z (derivAlongX z (geomY z)) p =
      (-partialV (geomGamma1 z) p / Real.sqrt (firstFundG z p)) • geomX z p +
        (-geomGamma1 z p) • derivAlongY z (geomX z) p +
      ((partialV (geomLambda z) p / Real.sqrt (firstFundG z p)) • geomN1 z p +
        geomLambda z p • derivAlongY z (geomN1 z) p) +
      ((partialV (geomMu z) p / Real.sqrt (firstFundG z p)) • geomN2 z p +
        geomMu z p • derivAlongY z (geomN2 z) p) := by
    rw [derivAlongY_congr_on hD hp (fun q hq ↦ hz.derivAlongX_geomY hq),
      derivAlongY_add_of_contDiffOn hD (hCD_g1X.add hCD_lN1) hCD_mN2 hp,
      derivAlongY_add_of_contDiffOn hD hCD_g1X hCD_lN1 hp,
      derivAlongY_smul_of_contDiffOn hD hM.contDiffOn_geomGamma1.neg hS.contDiffOn_geomX hp,
      derivAlongY_smul_of_contDiffOn hD hM.contDiffOn_geomLambda hS.contDiffOn_geomN1 hp,
      derivAlongY_smul_of_contDiffOn hD hM.contDiffOn_geomMu hM.contDiffOn_geomN2 hp,
      partialV_neg]
  rw [hXY, hYX, hz.derivAlongX_geomX hp, hz.derivAlongX_geomN1 hp, hz.derivAlongY_geomX hp,
    hz.derivAlongY_geomN1 hp, hz.derivAlongY_geomN2 hp, hz.derivAlongY_geomY hp,
    hz.derivAlongX_geomY hp] at hcomm
  have hn2 := congr_arg (minkowski31Inner · (geomN2 z p)) hcomm
  have hgn2 := frame_inner_geomN2 hz hp
  simp only [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    hgn2.1, hgn2.2.1, hgn2.2.2.1, hgn2.2.2.2] at hn2
  linear_combination -hn2

/-- Every marginally trapped surface `z` parametrized by principal parameters on `D` satisfies the
six Gauss–Codazzi–Ricci compatibility PDEs `SatisfiesBasicSystemOn`. -/
theorem satisfiesBasicSystemOn_of_isPrincipalParamOn {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) :
    SatisfiesBasicSystemOn
      (fun q ↦ Real.sqrt (firstFundE z q))
      (fun q ↦ Real.sqrt (firstFundG z q))
      (geomNu z) (geomLambda z) (geomMu z)
      (geomGamma1 z) (geomGamma2 z) (geomBeta1 z) (geomBeta2 z) D := by
  intro p hp
  have hN1 := basicSystem_from_geomN1 hz hp
  have hX := basicSystem_from_geomX hz hp
  have hY := basicSystem_from_geomY hz hp
  exact ⟨hN1.1, hN1.2.1, hX.1, hX.2, hY, hN1.2.2⟩

end BasicSystem

section GeneralTypeRemark

/-- Algebraic equivalence $4\nu^2 + 4\lambda^2 - 1 = 0 \iff K^2 + \varkappa^2 = \mu^2$
(`shapeMeanSq`) at every point under principal parameters. -/
theorem IsPrincipalParamOn.four_mul_sq_add_sq_sub_one_eq_zero_iff
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1 = 0 ↔
      gaussCurvature z p ^ 2 + normalCurvature z p ^ 2 = shapeMeanSq z p := by
  rw [hz.gaussCurvature_eq hp, hz.normalCurvature_eq hp, hz.shapeMeanSq_eq hp]
  have hmu2 : geomMu z p ^ 2 ≠ 0 := pow_ne_zero 2 (hz.geomMu_ne_zero hp)
  have hfac : (2 * geomLambda z p * geomMu z p) ^ 2 + (-2 * geomMu z p * geomNu z p) ^ 2 -
      geomMu z p ^ 2 =
      geomMu z p ^ 2 * (4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1) := by ring
  constructor
  · intro h
    have h0 : (2 * geomLambda z p * geomMu z p) ^ 2 + (-2 * geomMu z p * geomNu z p) ^ 2 -
        geomMu z p ^ 2 = 0 := by rw [hfac, h, mul_zero]
    linarith
  · intro h
    have h0 : geomMu z p ^ 2 * (4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1) = 0 := by
      rw [← hfac]; linarith
    exact (mul_eq_zero.mp h0).resolve_left hmu2

/-- Algebraic equivalence $4\nu^2 + 4\lambda^2 - 1 \neq 0 \iff K^2 + \varkappa^2 \neq \mu^2$
(`shapeMeanSq`) at every point under principal parameters. -/
theorem IsPrincipalParamOn.four_mul_sq_add_sq_sub_one_ne_zero_iff
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1 ≠ 0 ↔
      gaussCurvature z p ^ 2 + normalCurvature z p ^ 2 ≠ shapeMeanSq z p :=
  (hz.four_mul_sq_add_sq_sub_one_eq_zero_iff hp).not

/-- Characterization of marginally trapped surfaces of general type under principal parameters:
`IsGeneralTypeOn z D` holds iff $4\nu(p)^2 + 4\lambda(p)^2 - 1 \neq 0$ at every `p ∈ D`. -/
theorem IsPrincipalParamOn.isGeneralTypeOn_iff_four_mul
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) :
    IsGeneralTypeOn z D ↔
      ∀ p ∈ D, 4 * geomNu z p ^ 2 + 4 * geomLambda z p ^ 2 - 1 ≠ 0 := by
  rw [isGeneralTypeOn_iff]
  constructor
  · intro h p hp
    exact (hz.four_mul_sq_add_sq_sub_one_ne_zero_iff hp).mpr (h.2 p hp).2
  · intro h
    refine ⟨hz.isMarginallyTrappedOn, fun p hp ↦ ⟨?_, ?_⟩⟩
    · rw [hz.shapeMeanSq_eq hp]
      exact pow_ne_zero 2 (hz.geomMu_ne_zero hp)
    · exact (hz.four_mul_sq_add_sq_sub_one_ne_zero_iff hp).mp (h p hp)

end GeneralTypeRemark

end Papers.arxiv_2605_08367
