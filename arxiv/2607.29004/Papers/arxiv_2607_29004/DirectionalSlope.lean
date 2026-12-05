module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Han, "Global and local error bounds:
   characterizations via directional derivatives and tangent cones", arXiv:2607.29004,
   https://arxiv.org/abs/2607.29004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29004.Preliminaries

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Directional Derivatives, Minimal Tangent-Sphere Slopes, and Global Error Bounds

This module formalizes, under standard Lean axioms, the directional-derivative theory of concave
and convex Lipschitz functions, the nonnegativity of directional derivatives at zero-set points,
the exact comparison between the global descending slope and the unit-sphere minimal directional
derivative on the Bouligand tangent cone, and the directional-derivative characterizations of
global error bounds from Yu Han, *"Global and local error bounds: characterizations via directional
derivatives and tangent cones"* (`arXiv:2607.29004`).

## Main declarations

- **Directional derivatives of general, concave, and convex Lipschitz functions**:
  `abs_dirDeriv_sub_le_of_lipschitz`, `lipschitzWith_dirDeriv_of_lipschitz`,
  `antitoneOn_diffQuotient_of_concave_lipschitz`, `bddAbove_diffQuotient_of_concave_lipschitz`,
  `hasDirDerivAt_sSup_of_concave_lipschitz`, `dirDifferentiableAt_of_concave_lipschitz`,
  `dirDeriv_eq_sSup_of_concave_lipschitz`, `le_dirDeriv_of_concave_lipschitz`,
  `abs_dirDeriv_sub_le_of_concave_lipschitz`, `lipschitzWith_dirDeriv_of_concave_lipschitz`,
  `dirDeriv_add_ge_of_concave_lipschitz`, `dirDeriv_smul_of_concave_lipschitz`,
  `concaveOn_dirDeriv_of_concave_lipschitz`, `concave_lipschitz_dirDeriv_properties`,
  `monotoneOn_diffQuotient_of_convex_lipschitz`, `bddBelow_diffQuotient_of_convex_lipschitz`,
  `hasDirDerivAt_sInf_of_convex_lipschitz`, `dirDifferentiableAt_of_convex_lipschitz`,
  `dirDeriv_eq_sInf_of_convex_lipschitz`, `dirDeriv_le_of_convex_lipschitz`,
  `abs_dirDeriv_sub_le_of_convex_lipschitz`, `lipschitzWith_dirDeriv_of_convex_lipschitz`,
  `dirDeriv_add_le_of_convex_lipschitz`, `dirDeriv_smul_of_convex_lipschitz`,
  `convexOn_dirDeriv_of_convex_lipschitz`, `convex_lipschitz_dirDeriv_properties`.
- **Nonnegativity of directional derivatives and `unitSphereMinDirDeriv` at zero-set points**:
  `dirDeriv_nonneg_of_mem_zeroSet`, `unitSphereMinDirDeriv_nonneg_of_mem_zeroSet`.
- **Comparison between global slope `globalSlope` and `-unitSphereMinDirDeriv`**:
  `globalSlope_le_neg_unitSphereMinDirDeriv_of_convex`,
  `neg_unitSphereMinDirDeriv_le_globalSlope_of_lipschitz`,
  `globalSlope_eq_neg_unitSphereMinDirDeriv_of_convex_lipschitz`.
- **Directional-derivative characterizations of global error bounds**:
  `hasErrorBoundOn_of_iSup_unitSphereMinDirDeriv_lt_zero`,
  `iSup_unitSphereMinDirDeriv_lt_zero_of_hasErrorBoundOn`,
  `hasErrorBoundOn_iff_iSup_unitSphereMinDirDeriv_lt_zero`.

## Source correspondence

Read against `Global_and_local_error_bounds.tex` (Section 4,
lines 743–978):

- Concave Lipschitz directional derivatives (`\label{JBXZDS}`, lines 754–860):
  `abs_dirDeriv_sub_le_of_lipschitz`, `lipschitzWith_dirDeriv_of_lipschitz`,
  `antitoneOn_diffQuotient_of_concave_lipschitz`, `bddAbove_diffQuotient_of_concave_lipschitz`,
  `hasDirDerivAt_sSup_of_concave_lipschitz`, `dirDifferentiableAt_of_concave_lipschitz`,
  `dirDeriv_eq_sSup_of_concave_lipschitz`, `le_dirDeriv_of_concave_lipschitz`,
  `abs_dirDeriv_sub_le_of_concave_lipschitz`, `lipschitzWith_dirDeriv_of_concave_lipschitz`,
  `dirDeriv_add_ge_of_concave_lipschitz`, `dirDeriv_smul_of_concave_lipschitz`,
  `concaveOn_dirDeriv_of_concave_lipschitz`, `concave_lipschitz_dirDeriv_properties`.
- Convex Lipschitz directional derivatives (`\label{JBXCOS}`, lines 863–877):
  `monotoneOn_diffQuotient_of_convex_lipschitz`, `bddBelow_diffQuotient_of_convex_lipschitz`,
  `hasDirDerivAt_sInf_of_convex_lipschitz`, `dirDifferentiableAt_of_convex_lipschitz`,
  `dirDeriv_eq_sInf_of_convex_lipschitz`, `dirDeriv_le_of_convex_lipschitz`,
  `abs_dirDeriv_sub_le_of_convex_lipschitz`, `lipschitzWith_dirDeriv_of_convex_lipschitz`,
  `dirDeriv_add_le_of_convex_lipschitz`, `dirDeriv_smul_of_convex_lipschitz`,
  `convexOn_dirDeriv_of_convex_lipschitz`, `convex_lipschitz_dirDeriv_properties`.
- Nonnegativity at zero-set points (`\label{RqXEQ}`, lines 886–894):
  `dirDeriv_nonneg_of_mem_zeroSet`, `unitSphereMinDirDeriv_nonneg_of_mem_zeroSet`.
- Exact comparison between `globalSlope` and `-unitSphereMinDirDeriv` (`\label{ThyvQ}`,
  lines 902–958): `globalSlope_le_neg_unitSphereMinDirDeriv_of_convex`,
  `neg_unitSphereMinDirDeriv_le_globalSlope_of_lipschitz`,
  `globalSlope_eq_neg_unitSphereMinDirDeriv_of_convex_lipschitz`.
- Global error bound characterizations via `unitSphereMinDirDeriv` (`\label{TVhCJK}`,
  lines 963–978): `hasErrorBoundOn_of_iSup_unitSphereMinDirDeriv_lt_zero`,
  `iSup_unitSphereMinDirDeriv_lt_zero_of_hasErrorBoundOn`,
  `hasErrorBoundOn_iff_iSup_unitSphereMinDirDeriv_lt_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_29004

/-! ### Directional derivatives of general, concave, and convex Lipschitz functions -/

section LipschitzAndConcaveConvexDirDeriv

/-- Pointwise negation preserves `IsLipschitzWith L`. -/
private theorem isLipschitzWith_neg {X : Type*} [SeminormedAddCommGroup X] {L : ℝ}
    {θ : X → EReal} (hLip : IsLipschitzWith L θ) : IsLipschitzWith L (fun z ↦ -θ z) := by
  rw [isLipschitzWith_iff]
  refine ⟨hLip.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact ⟨mt EReal.neg_eq_bot_iff.mp (hLip.ne_top x),
      mt EReal.neg_eq_top_iff.mp (hLip.ne_bot x)⟩
  · rw [EReal.toReal_neg_eq, EReal.toReal_neg_eq]
    have heq : -(θ x).toReal - -(θ y).toReal = -((θ x).toReal - (θ y).toReal) := by ring
    rw [heq, abs_neg]
    exact hLip.abs_toReal_sub_le x y

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise negation maps a finite-valued convex extended-real function on `A` to a concave
extended-real function on `A`. -/
private theorem isConcaveOnEReal_neg_of_lipschitz {A : Set X} {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal A θ) (hLip : IsLipschitzWith L θ) :
    IsConcaveOnEReal A (fun z ↦ -θ z) := by
  have hConvR : ConvexOn ℝ A (fun z ↦ (θ z).toReal) :=
    hConv.convexOn_toReal_of_ne_top (fun z _ ↦ hLip.ne_bot z) (fun z _ ↦ hLip.ne_top z)
  have hConcR : ConcaveOn ℝ A (fun z ↦ -(θ z).toReal) := hConvR.neg
  have heq : (fun z : X ↦ -θ z) = fun z : X ↦ ((-(θ z).toReal : ℝ) : EReal) := by
    ext z
    rw [EReal.coe_neg, ← hLip.coe_toReal z]
  rw [heq, isConcaveOnEReal_coe_iff]
  exact hConcR

/-- Pointwise negation negates `HasDirDerivAt`. -/
private theorem hasDirDerivAt_neg {θ : X → EReal} {d : ℝ} {x v : X}
    (h : HasDirDerivAt θ d x v) : HasDirDerivAt (fun z ↦ -θ z) (-d) x v := by
  rw [hasDirDerivAt_iff] at h ⊢
  rcases h with ⟨hbot, htop, hev, htend⟩
  refine ⟨mt EReal.neg_eq_bot_iff.mp htop, mt EReal.neg_eq_top_iff.mp hbot, ?_, ?_⟩
  · exact hev.mono fun t ht ↦
      ⟨mt EReal.neg_eq_bot_iff.mp ht.2, mt EReal.neg_eq_top_iff.mp ht.1⟩
  · refine htend.neg.congr fun t ↦ ?_
    rw [EReal.toReal_neg_eq, EReal.toReal_neg_eq]
    ring

/-- If `θ` satisfies `IsLipschitzWith L θ` and is directionally differentiable at `x` in
directions `v₁` and `v₂`, then `|dirDeriv θ x v₁ - dirDeriv θ x v₂| ≤ L * ‖v₁ - v₂‖`. -/
theorem abs_dirDeriv_sub_le_of_lipschitz {θ : X → EReal} {L : ℝ} (hLip : IsLipschitzWith L θ)
    {x v₁ v₂ : X} (hv₁ : DirDifferentiableAt θ x v₁) (hv₂ : DirDifferentiableAt θ x v₂) :
    |dirDeriv θ x v₁ - dirDeriv θ x v₂| ≤ L * ‖v₁ - v₂‖ := by
  have hlim :
      Tendsto (fun t : ℝ ↦
        |((θ (x + t • v₁)).toReal - (θ x).toReal) / t -
          ((θ (x + t • v₂)).toReal - (θ x).toReal) / t|)
        (𝓝[>] 0) (𝓝 |dirDeriv θ x v₁ - dirDeriv θ x v₂|) :=
    (hv₁.hasDirDerivAt.tendsto_div.sub hv₂.hasDirDerivAt.tendsto_div).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hrew :
      ((θ (x + t • v₁)).toReal - (θ x).toReal) / t -
          ((θ (x + t • v₂)).toReal - (θ x).toReal) / t =
        ((θ (x + t • v₁)).toReal - (θ (x + t • v₂)).toReal) / t := by
    ring
  rw [hrew, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc
    |(θ (x + t • v₁)).toReal - (θ (x + t • v₂)).toReal|
      ≤ L * ‖(x + t • v₁) - (x + t • v₂)‖ := hLip.abs_toReal_sub_le _ _
    _ = L * ‖v₁ - v₂‖ * t := by
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
        ring

/-- If `θ` satisfies `IsLipschitzWith L θ` and is directionally differentiable at `x` in every
direction, then `dirDeriv θ x` is Lipschitz with constant `L`. -/
theorem lipschitzWith_dirDeriv_of_lipschitz {θ : X → EReal} {L : ℝ} (hLip : IsLipschitzWith L θ)
    {x : X} (hDir : ∀ v : X, DirDifferentiableAt θ x v) :
    LipschitzWith ⟨L, hLip.nonneg⟩ (dirDeriv θ x) :=
  LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_dirDeriv_sub_le_of_lipschitz hLip (hDir v₁) (hDir v₂)

/-- For a concave Lipschitz function `θ` on `X`, the difference quotient
`t ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t` is antitone on `(0, +∞)`. -/
theorem antitoneOn_diffQuotient_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    AntitoneOn (fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) (Set.Ioi 0) := by
  have hConcR : ConcaveOn ℝ Set.univ (fun z ↦ (θ z).toReal) :=
    hConc.concaveOn_toReal_of_ne_top (fun z _ ↦ hLip.ne_bot z) (fun z _ ↦ hLip.ne_top z)
  refine antitoneOn_iff_forall_lt.mpr fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_
  have ht₁_pos : 0 < t₁ := ht₁
  have ht₂_pos : 0 < t₂ := ht₂
  let lam : ℝ := t₁ / t₂
  have hlam0 : 0 ≤ lam := div_nonneg ht₁_pos.le ht₂_pos.le
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one ht₂_pos).mpr hlt.le)
  have hsum : (1 - lam) + lam = 1 := sub_add_cancel 1 lam
  have hcomb : (1 - lam) • x + lam • (x + t₂ • v) = x + t₁ • v := by
    have hmul : lam * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
    calc
      (1 - lam) • x + lam • (x + t₂ • v)
        = ((1 - lam) + lam) • x + (lam * t₂) • v := by
            rw [smul_add, smul_smul, add_smul, add_assoc]
      _ = x + t₁ • v := by rw [hsum, one_smul, hmul]
  have hineq := hConcR.2 (mem_univ x) (mem_univ (x + t₂ • v)) hlam1 hlam0 hsum
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  have hsub :
      lam * ((θ (x + t₂ • v)).toReal - (θ x).toReal) ≤
        (θ (x + t₁ • v)).toReal - (θ x).toReal := by
    linarith
  rw [div_le_div_iff₀ ht₂_pos ht₁_pos]
  have hsub' :
      (t₁ / t₂) * ((θ (x + t₂ • v)).toReal - (θ x).toReal) ≤
        (θ (x + t₁ • v)).toReal - (θ x).toReal := hsub
  have hmul := mul_le_mul_of_nonneg_right hsub' ht₂_pos.le
  have hcancel :
      (t₁ / t₂) * ((θ (x + t₂ • v)).toReal - (θ x).toReal) * t₂ =
        ((θ (x + t₂ • v)).toReal - (θ x).toReal) * t₁ := by
    field_simp [ht₂_pos.ne']
  linarith

/-- For an `L`-Lipschitz function `θ`, the difference quotient
`t ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t` is bounded above on `(0, +∞)` by `L * ‖v‖`. -/
theorem bddAbove_diffQuotient_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hLip : IsLipschitzWith L θ) (x v : X) :
    BddAbove ((fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) '' Set.Ioi 0) := by
  refine ⟨L * ‖v‖, ?_⟩
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  rw [div_le_iff₀ ht]
  calc
    (θ (x + t • v)).toReal - (θ x).toReal
      ≤ |(θ (x + t • v)).toReal - (θ x).toReal| := le_abs_self _
    _ ≤ L * ‖(x + t • v) - x‖ := hLip.abs_toReal_sub_le _ _
    _ = L * ‖v‖ * t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        ring

/-- For a concave Lipschitz function `θ`, the directional derivative at `x` in direction `v`
exists and equals the supremum of difference quotients over `t > 0`. -/
theorem hasDirDerivAt_sSup_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    HasDirDerivAt θ
      (sSup ((fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) '' Set.Ioi 0)) x v := by
  rw [hasDirDerivAt_iff]
  refine ⟨hLip.ne_bot x, hLip.ne_top x,
    Eventually.of_forall fun t ↦ ⟨hLip.ne_bot _, hLip.ne_top _⟩, ?_⟩
  exact (antitoneOn_diffQuotient_of_concave_lipschitz hConc hLip x v).tendsto_nhdsGT
    (bddAbove_diffQuotient_of_concave_lipschitz hLip x v)

/-- Every concave Lipschitz function on `X` is directionally differentiable at every point and in
every direction. -/
theorem dirDifferentiableAt_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    DirDifferentiableAt θ x v :=
  ⟨_, hasDirDerivAt_sSup_of_concave_lipschitz hConc hLip x v⟩

/-- Supremum representation of `dirDeriv θ x v` for a concave Lipschitz function `θ`. -/
theorem dirDeriv_eq_sSup_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    dirDeriv θ x v =
      sSup ((fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) '' Set.Ioi 0) :=
  (hasDirDerivAt_sSup_of_concave_lipschitz hConc hLip x v).dirDeriv_eq

/-- For a concave Lipschitz function `θ` and any `t > 0`, the difference quotient at step `t`
is bounded above by `dirDeriv θ x v`. -/
theorem le_dirDeriv_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) {t : ℝ}
    (ht : 0 < t) :
    ((θ (x + t • v)).toReal - (θ x).toReal) / t ≤ dirDeriv θ x v := by
  rw [dirDeriv_eq_sSup_of_concave_lipschitz hConc hLip x v]
  exact le_csSup (bddAbove_diffQuotient_of_concave_lipschitz hLip x v) ⟨t, ht, rfl⟩

/-- Lipschitz bound on directional derivatives of a concave `L`-Lipschitz function. -/
theorem abs_dirDeriv_sub_le_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v₁ v₂ : X) :
    |dirDeriv θ x v₁ - dirDeriv θ x v₂| ≤ L * ‖v₁ - v₂‖ :=
  abs_dirDeriv_sub_le_of_lipschitz hLip
    (dirDifferentiableAt_of_concave_lipschitz hConc hLip x v₁)
    (dirDifferentiableAt_of_concave_lipschitz hConc hLip x v₂)

/-- `LipschitzWith` continuity of `v ↦ dirDeriv θ x v` for a concave `L`-Lipschitz function `θ`. -/
theorem lipschitzWith_dirDeriv_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X) :
    LipschitzWith ⟨L, hLip.nonneg⟩ (dirDeriv θ x) :=
  lipschitzWith_dirDeriv_of_lipschitz hLip (dirDifferentiableAt_of_concave_lipschitz hConc hLip x)

/-- Positive homogeneity `dirDeriv θ x (α • v) = α * dirDeriv θ x v` (`α ≥ 0`) for a concave
Lipschitz function `θ`. -/
theorem dirDeriv_smul_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X)
    {α : ℝ} (hα : 0 ≤ α) (v : X) :
    dirDeriv θ x (α • v) = α * dirDeriv θ x v :=
  (dirDifferentiableAt_of_concave_lipschitz hConc hLip x v).dirDeriv_smul hα

/-- Superadditivity `dirDeriv θ x v₁ + dirDeriv θ x v₂ ≤ dirDeriv θ x (v₁ + v₂)` of the
directional derivative for a concave Lipschitz function `θ`. -/
theorem dirDeriv_add_ge_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v₁ v₂ : X) :
    dirDeriv θ x v₁ + dirDeriv θ x v₂ ≤ dirDeriv θ x (v₁ + v₂) := by
  have hConcR : ConcaveOn ℝ Set.univ (fun z ↦ (θ z).toReal) :=
    hConc.concaveOn_toReal_of_ne_top (fun z _ ↦ hLip.ne_bot z) (fun z _ ↦ hLip.ne_top z)
  have ht2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos two_pos ht
  have hlim₁ :=
    (dirDifferentiableAt_of_concave_lipschitz hConc hLip x v₁).hasDirDerivAt.tendsto_div.comp ht2
  have hlim₂ :=
    (dirDifferentiableAt_of_concave_lipschitz hConc hLip x v₂).hasDirDerivAt.tendsto_div.comp ht2
  have hlim_sum :=
    (dirDifferentiableAt_of_concave_lipschitz hConc hLip x (v₁ + v₂)).hasDirDerivAt.tendsto_div
  refine le_of_tendsto_of_tendsto (hlim₁.add hlim₂) hlim_sum ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change ((θ (x + (2 * t) • v₁)).toReal - (θ x).toReal) / (2 * t) +
      ((θ (x + (2 * t) • v₂)).toReal - (θ x).toReal) / (2 * t) ≤
    ((θ (x + t • (v₁ + v₂))).toReal - (θ x).toReal) / t
  have hmid :
      (1 / 2 : ℝ) • (x + (2 * t) • v₁) + (1 / 2 : ℝ) • (x + (2 * t) • v₂) =
        x + t • (v₁ + v₂) := by
    calc
      (1 / 2 : ℝ) • (x + (2 * t) • v₁) + (1 / 2 : ℝ) • (x + (2 * t) • v₂)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x +
            ((1 / 2 : ℝ) * (2 * t)) • v₁ + ((1 / 2 : ℝ) * (2 * t)) • v₂ := by
            simp only [smul_add, smul_smul, add_smul]
            abel
      _ = x + t • (v₁ + v₂) := by
          have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
          have h2 : (1 / 2 : ℝ) * (2 * t) = t := by ring
          rw [h1, h2, one_smul, smul_add, add_assoc]
  have hineq := hConcR.2 (mem_univ (x + (2 * t) • v₁)) (mem_univ (x + (2 * t) • v₂))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  simp only [smul_eq_mul] at hineq
  have ht2_pos : 0 < 2 * t := mul_pos two_pos ht
  rw [← add_div, div_le_div_iff₀ ht2_pos ht]
  nlinarith

/-- Concavity of `v ↦ dirDeriv θ x v` on `X` for a concave Lipschitz function `θ`. -/
theorem concaveOn_dirDeriv_of_concave_lipschitz {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X) :
    ConcaveOn ℝ Set.univ (dirDeriv θ x) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← dirDeriv_smul_of_concave_lipschitz hConc hLip x ha v₁,
    ← dirDeriv_smul_of_concave_lipschitz hConc hLip x hb v₂]
  exact dirDeriv_add_ge_of_concave_lipschitz hConc hLip x (a • v₁) (b • v₂)

/-- Combined directional-derivative properties for a concave `L`-Lipschitz function `θ`:
existence in all directions, `L`-Lipschitz continuity, superadditivity, positive homogeneity, and
concavity of `v ↦ dirDeriv θ x v`. -/
theorem concave_lipschitz_dirDeriv_properties {θ : X → EReal} {L : ℝ}
    (hConc : IsConcaveOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X) :
    (∀ v : X, DirDifferentiableAt θ x v) ∧
      LipschitzWith ⟨L, hLip.nonneg⟩ (dirDeriv θ x) ∧
      (∀ v₁ v₂ : X, dirDeriv θ x v₁ + dirDeriv θ x v₂ ≤ dirDeriv θ x (v₁ + v₂)) ∧
      (∀ (α : ℝ), 0 ≤ α → ∀ v : X, dirDeriv θ x (α • v) = α * dirDeriv θ x v) ∧
      ConcaveOn ℝ Set.univ (dirDeriv θ x) :=
  ⟨dirDifferentiableAt_of_concave_lipschitz hConc hLip x,
    lipschitzWith_dirDeriv_of_concave_lipschitz hConc hLip x,
    dirDeriv_add_ge_of_concave_lipschitz hConc hLip x,
    fun _ hα v ↦ dirDeriv_smul_of_concave_lipschitz hConc hLip x hα v,
    concaveOn_dirDeriv_of_concave_lipschitz hConc hLip x⟩

/-- For a convex Lipschitz function `θ` on `X`, the difference quotient
`t ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t` is monotone on `(0, +∞)`. -/
theorem monotoneOn_diffQuotient_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    MonotoneOn (fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) (Set.Ioi 0) := by
  have hanti := antitoneOn_diffQuotient_of_concave_lipschitz
    (isConcaveOnEReal_neg_of_lipschitz hConv hLip) (isLipschitzWith_neg hLip) x v
  intro t₁ ht₁ t₂ ht₂ hle
  have h := hanti ht₁ ht₂ hle
  dsimp only at h
  rw [EReal.toReal_neg_eq, EReal.toReal_neg_eq, EReal.toReal_neg_eq] at h
  have h1 : (-(θ (x + t₂ • v)).toReal - -(θ x).toReal) / t₂ =
      -(((θ (x + t₂ • v)).toReal - (θ x).toReal) / t₂) := by ring
  have h2 : (-(θ (x + t₁ • v)).toReal - -(θ x).toReal) / t₁ =
      -(((θ (x + t₁ • v)).toReal - (θ x).toReal) / t₁) := by ring
  linarith

/-- For an `L`-Lipschitz function `θ`, the difference quotient
`t ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t` is bounded below on `(0, +∞)` by `-L * ‖v‖`. -/
theorem bddBelow_diffQuotient_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hLip : IsLipschitzWith L θ) (x v : X) :
    BddBelow ((fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) '' Set.Ioi 0) := by
  refine ⟨-(L * ‖v‖), ?_⟩
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  rw [le_div_iff₀ ht]
  have habs : |(θ (x + t • v)).toReal - (θ x).toReal| ≤ L * ‖v‖ * t := by
    calc
      |(θ (x + t • v)).toReal - (θ x).toReal|
        ≤ L * ‖(x + t • v) - x‖ := hLip.abs_toReal_sub_le _ _
      _ = L * ‖v‖ * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          ring
  linarith [neg_abs_le ((θ (x + t • v)).toReal - (θ x).toReal)]

/-- For a convex Lipschitz function `θ`, the directional derivative at `x` in direction `v`
exists and equals the infimum of difference quotients over `t > 0`. -/
theorem hasDirDerivAt_sInf_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    HasDirDerivAt θ
      (sInf ((fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) '' Set.Ioi 0)) x v := by
  rw [hasDirDerivAt_iff]
  refine ⟨hLip.ne_bot x, hLip.ne_top x,
    Eventually.of_forall fun t ↦ ⟨hLip.ne_bot _, hLip.ne_top _⟩, ?_⟩
  exact (monotoneOn_diffQuotient_of_convex_lipschitz hConv hLip x v).tendsto_nhdsGT
    (bddBelow_diffQuotient_of_convex_lipschitz hLip x v)

/-- Every convex Lipschitz function on `X` is directionally differentiable at every point and in
every direction. -/
theorem dirDifferentiableAt_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    DirDifferentiableAt θ x v :=
  ⟨_, hasDirDerivAt_sInf_of_convex_lipschitz hConv hLip x v⟩

/-- Infimum representation of `dirDeriv θ x v` for a convex Lipschitz function `θ`. -/
theorem dirDeriv_eq_sInf_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) :
    dirDeriv θ x v =
      sInf ((fun t : ℝ ↦ ((θ (x + t • v)).toReal - (θ x).toReal) / t) '' Set.Ioi 0) :=
  (hasDirDerivAt_sInf_of_convex_lipschitz hConv hLip x v).dirDeriv_eq

/-- For a convex Lipschitz function `θ` and any `t > 0`, `dirDeriv θ x v` is bounded above by the
difference quotient at step `t`. -/
theorem dirDeriv_le_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v : X) {t : ℝ}
    (ht : 0 < t) :
    dirDeriv θ x v ≤ ((θ (x + t • v)).toReal - (θ x).toReal) / t := by
  rw [dirDeriv_eq_sInf_of_convex_lipschitz hConv hLip x v]
  exact csInf_le (bddBelow_diffQuotient_of_convex_lipschitz hLip x v) ⟨t, ht, rfl⟩

/-- Relation `dirDeriv (fun z ↦ -θ z) x v = -dirDeriv θ x v` for directionally differentiable `θ`.
-/
private theorem dirDeriv_neg_eq {θ : X → EReal} {x v : X} (h : DirDifferentiableAt θ x v) :
    dirDeriv (fun z ↦ -θ z) x v = -dirDeriv θ x v :=
  (hasDirDerivAt_neg h.hasDirDerivAt).dirDeriv_eq

/-- Lipschitz bound on directional derivatives of a convex `L`-Lipschitz function. -/
theorem abs_dirDeriv_sub_le_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v₁ v₂ : X) :
    |dirDeriv θ x v₁ - dirDeriv θ x v₂| ≤ L * ‖v₁ - v₂‖ :=
  abs_dirDeriv_sub_le_of_lipschitz hLip
    (dirDifferentiableAt_of_convex_lipschitz hConv hLip x v₁)
    (dirDifferentiableAt_of_convex_lipschitz hConv hLip x v₂)

/-- `LipschitzWith` continuity of `v ↦ dirDeriv θ x v` for a convex `L`-Lipschitz function `θ`. -/
theorem lipschitzWith_dirDeriv_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X) :
    LipschitzWith ⟨L, hLip.nonneg⟩ (dirDeriv θ x) :=
  lipschitzWith_dirDeriv_of_lipschitz hLip (dirDifferentiableAt_of_convex_lipschitz hConv hLip x)

/-- Positive homogeneity `dirDeriv θ x (α • v) = α * dirDeriv θ x v` (`α ≥ 0`) for a convex
Lipschitz function `θ`. -/
theorem dirDeriv_smul_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X)
    {α : ℝ} (hα : 0 ≤ α) (v : X) :
    dirDeriv θ x (α • v) = α * dirDeriv θ x v :=
  (dirDifferentiableAt_of_convex_lipschitz hConv hLip x v).dirDeriv_smul hα

/-- Subadditivity `dirDeriv θ x (v₁ + v₂) ≤ dirDeriv θ x v₁ + dirDeriv θ x v₂` of the directional
derivative for a convex Lipschitz function `θ`. -/
theorem dirDeriv_add_le_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x v₁ v₂ : X) :
    dirDeriv θ x (v₁ + v₂) ≤ dirDeriv θ x v₁ + dirDeriv θ x v₂ := by
  have hsuper := dirDeriv_add_ge_of_concave_lipschitz
    (isConcaveOnEReal_neg_of_lipschitz hConv hLip) (isLipschitzWith_neg hLip) x v₁ v₂
  rw [dirDeriv_neg_eq (dirDifferentiableAt_of_convex_lipschitz hConv hLip x v₁),
    dirDeriv_neg_eq (dirDifferentiableAt_of_convex_lipschitz hConv hLip x v₂),
    dirDeriv_neg_eq (dirDifferentiableAt_of_convex_lipschitz hConv hLip x (v₁ + v₂))] at hsuper
  linarith

/-- Convexity of `v ↦ dirDeriv θ x v` on `X` for a convex Lipschitz function `θ`. -/
theorem convexOn_dirDeriv_of_convex_lipschitz {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X) :
    ConvexOn ℝ Set.univ (dirDeriv θ x) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← dirDeriv_smul_of_convex_lipschitz hConv hLip x ha v₁,
    ← dirDeriv_smul_of_convex_lipschitz hConv hLip x hb v₂]
  exact dirDeriv_add_le_of_convex_lipschitz hConv hLip x (a • v₁) (b • v₂)

/-- Combined directional-derivative properties for a convex `L`-Lipschitz function `θ`:
existence in all directions, `L`-Lipschitz continuity, subadditivity, positive homogeneity, and
convexity of `v ↦ dirDeriv θ x v`. -/
theorem convex_lipschitz_dirDeriv_properties {θ : X → EReal} {L : ℝ}
    (hConv : IsConvexOnEReal Set.univ θ) (hLip : IsLipschitzWith L θ) (x : X) :
    (∀ v : X, DirDifferentiableAt θ x v) ∧
      LipschitzWith ⟨L, hLip.nonneg⟩ (dirDeriv θ x) ∧
      (∀ v₁ v₂ : X, dirDeriv θ x (v₁ + v₂) ≤ dirDeriv θ x v₁ + dirDeriv θ x v₂) ∧
      (∀ (α : ℝ), 0 ≤ α → ∀ v : X, dirDeriv θ x (α • v) = α * dirDeriv θ x v) ∧
      ConvexOn ℝ Set.univ (dirDeriv θ x) :=
  ⟨dirDifferentiableAt_of_convex_lipschitz hConv hLip x,
    lipschitzWith_dirDeriv_of_convex_lipschitz hConv hLip x,
    dirDeriv_add_le_of_convex_lipschitz hConv hLip x,
    fun _ hα v ↦ dirDeriv_smul_of_convex_lipschitz hConv hLip x hα v,
    convexOn_dirDeriv_of_convex_lipschitz hConv hLip x⟩

/-! ### Nonnegativity of directional derivatives at zero-set points -/

/-- At any zero-set point `x₀ ∈ zeroSet θ A` of a nonnegative `L`-Lipschitz function `θ` on `A`,
every tangent direction `v ∈ posTangentConeAt A x₀` along which `θ` is directionally differentiable
satisfies `0 ≤ dirDeriv θ x₀ v`. -/
theorem dirDeriv_nonneg_of_mem_zeroSet {θ : X → EReal} {A : Set X} {L : ℝ}
    (hLip : IsLipschitzWith L θ) (hθ_nonneg : ∀ y ∈ A, 0 ≤ θ y) {x₀ v : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hv : v ∈ posTangentConeAt A x₀)
    (hDir : DirDifferentiableAt θ x₀ v) :
    0 ≤ dirDeriv θ x₀ v := by
  rw [mem_zeroSet_iff] at hx₀
  have hx₀_zero : (θ x₀).toReal = 0 := by
    rw [hx₀.2]
    rfl
  rcases mem_posTangentConeAt_iff_exists_seq.mp hv with ⟨t, w, ht_pos, ht_lim, hw_lim, hmemA⟩
  have ht_Ioi : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩
  have hq_lim :
      Tendsto (fun n : ℕ ↦ ((θ (x₀ + t n • v)).toReal - (θ x₀).toReal) / t n)
        atTop (𝓝 (dirDeriv θ x₀ v)) :=
    hDir.hasDirDerivAt.tendsto_div.comp ht_Ioi
  have herr_lim : Tendsto (fun n : ℕ ↦ L * ‖w n - v‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).const_mul L)
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦
        ((θ (x₀ + t n • v)).toReal - (θ x₀).toReal) / t n + L * ‖w n - v‖)
        atTop (𝓝 (dirDeriv θ x₀ v)) := by
    simpa only [add_zero] using hq_lim.add herr_lim
  refine ge_of_tendsto hrhs_lim (Eventually.of_forall fun n ↦ ?_)
  have htn : 0 < t n := ht_pos n
  have hyn_nonneg : 0 ≤ (θ (x₀ + t n • w n)).toReal :=
    EReal.toReal_nonneg (hθ_nonneg _ (hmemA n))
  have hstep1 : 0 ≤ ((θ (x₀ + t n • w n)).toReal - (θ x₀).toReal) / t n := by
    rw [hx₀_zero, sub_zero]
    exact div_nonneg hyn_nonneg htn.le
  have hdiff :
      (θ (x₀ + t n • w n)).toReal - (θ (x₀ + t n • v)).toReal ≤ L * (t n * ‖w n - v‖) := by
    calc
      (θ (x₀ + t n • w n)).toReal - (θ (x₀ + t n • v)).toReal
        ≤ |(θ (x₀ + t n • w n)).toReal - (θ (x₀ + t n • v)).toReal| := le_abs_self _
      _ ≤ L * ‖(x₀ + t n • w n) - (x₀ + t n • v)‖ := hLip.abs_toReal_sub_le _ _
      _ = L * (t n * ‖w n - v‖) := by
          rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg htn.le]
  have hstep2 :
      ((θ (x₀ + t n • w n)).toReal - (θ x₀).toReal) / t n ≤
        ((θ (x₀ + t n • v)).toReal - (θ x₀).toReal) / t n + L * ‖w n - v‖ := by
    rw [div_add' _ _ _ htn.ne', div_le_div_iff_of_pos_right htn]
    linarith
  exact hstep1.trans hstep2

/-- At any zero-set point `x₀ ∈ zeroSet θ A` of a nonnegative `L`-Lipschitz function `θ` on `A`,
if `θ` is directionally differentiable along `posTangentConeAt A x₀`, then
`0 ≤ unitSphereMinDirDeriv θ A x₀`. -/
theorem unitSphereMinDirDeriv_nonneg_of_mem_zeroSet {θ : X → EReal} {A : Set X} {L : ℝ}
    (hLip : IsLipschitzWith L θ) (hθ_nonneg : ∀ y ∈ A, 0 ≤ θ y) {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v) :
    0 ≤ unitSphereMinDirDeriv θ A x₀ := by
  rw [le_unitSphereMinDirDeriv_iff]
  intro v hv _
  exact EReal.coe_nonneg.mpr (dirDeriv_nonneg_of_mem_zeroSet hLip hθ_nonneg hx₀ hv (hDir v hv))

end Seminormed

/-! ### Exact comparison between global slope and `-unitSphereMinDirDeriv` -/

section SlopeComparison

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Convex chord-to-directional-derivative bound on `A`: if `θ` satisfies `IsConvexOnEReal A θ`,
`x, y ∈ A` with `y ≠ x`, `θ y ≠ ⊥`, `θ y ≠ ⊤`, and `DirDifferentiableAt θ x v` holds for the unit
secant vector `v = ‖y - x‖⁻¹ • (y - x)`, then
`dirDeriv θ x v ≤ ((θ y).toReal - (θ x).toReal) / ‖y - x‖`. -/
private theorem dirDeriv_unit_secant_le_of_convex {θ : X → EReal} {A : Set X}
    (hConv : IsConvexOnEReal A θ) {x y : X} (hxA : x ∈ A) (hyA : y ∈ A) (hyx : y ≠ x)
    (hy_bot : θ y ≠ ⊥) (hy_top : θ y ≠ ⊤)
    (hDir : DirDifferentiableAt θ x (‖y - x‖⁻¹ • (y - x))) :
    dirDeriv θ x (‖y - x‖⁻¹ • (y - x)) ≤ ((θ y).toReal - (θ x).toReal) / ‖y - x‖ := by
  set T : ℝ := ‖y - x‖
  have hT_pos : 0 < T := norm_sub_pos_iff.mpr hyx
  set v : X := T⁻¹ • (y - x)
  have hx_bot : θ x ≠ ⊥ := hDir.hasDirDerivAt.ne_bot
  have hx_top : θ x ≠ ⊤ := hDir.hasDirDerivAt.ne_top
  have hθx_coe : θ x = ((θ x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hθy_coe : θ y = ((θ y).toReal : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
  refine le_of_tendsto hDir.hasDirDerivAt.tendsto_div ?_
  have hmem_Ioo : Set.Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT_pos
  filter_upwards [hmem_Ioo, hDir.hasDirDerivAt.2.2.1] with s ⟨hs0, hsT⟩ ⟨hs_bot, hs_top⟩
  let lam : ℝ := s / T
  have hlam0 : 0 ≤ lam := div_nonneg hs0.le hT_pos.le
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hT_pos).mpr hsT.le)
  have hsum : (1 - lam) + lam = 1 := sub_add_cancel 1 lam
  have hcomb : (1 - lam) • x + lam • y = x + s • v := by
    have hsmul : lam • (y - x) = s • v := by
      dsimp only [lam, v]
      rw [smul_smul, div_eq_mul_inv]
    calc
      (1 - lam) • x + lam • y
        = x + lam • (y - x) := by
            rw [sub_smul, one_smul, smul_sub]
            abel
      _ = x + s • v := by rw [hsmul]
  have hineq := hConv.2 hxA hyA hlam1 hlam0 hsum
  rw [hcomb, ← EReal.coe_toReal hs_top hs_bot, hθx_coe, hθy_coe, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  have hreal : (θ (x + s • v)).toReal - (θ x).toReal ≤
      (s / T) * ((θ y).toReal - (θ x).toReal) := by
    dsimp only [lam] at hineq
    linarith
  rw [div_le_div_iff₀ hs0 hT_pos]
  have hmul := mul_le_mul_of_nonneg_right hreal hT_pos.le
  have hcancel : (s / T) * ((θ y).toReal - (θ x).toReal) * T =
      ((θ y).toReal - (θ x).toReal) * s := by
    field_simp [hT_pos.ne']
  linarith

/-- **Slope upper bound under convexity**: if `A` and `θ` are convex (`IsConvexOnEReal A θ`),
`zeroSet θ A` is nonempty, `θ` is nonnegative on `A`, `x ∈ A \ zeroSet θ A`, and `θ` is
directionally differentiable along `posTangentConeAt A x`, then
`(globalSlope θ A x).toEReal ≤ -unitSphereMinDirDeriv θ A x`. -/
theorem globalSlope_le_neg_unitSphereMinDirDeriv_of_convex {θ : X → EReal} {A : Set X}
    (hConv : IsConvexOnEReal A θ) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ y ∈ A, 0 ≤ θ y) {x : X} (hx : x ∈ A \ zeroSet θ A)
    (hDir : ∀ v ∈ posTangentConeAt A x, DirDifferentiableAt θ x v) :
    (globalSlope θ A x).toEReal ≤ -unitSphereMinDirDeriv θ A x := by
  have hxA : x ∈ A := hx.1
  have hx_not_zero : x ∉ zeroSet θ A := hx.2
  have h0_mem : (0 : X) ∈ posTangentConeAt A x :=
    VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hxA
  have hx_top : θ x ≠ ⊤ := (hDir 0 h0_mem).hasDirDerivAt.ne_top
  have hx_bot : θ x ≠ ⊥ := (hDir 0 h0_mem).hasDirDerivAt.ne_bot
  have hx_pos : 0 < θ x := by
    refine lt_of_le_of_ne (hθ_nonneg x hxA) fun h0 ↦ ?_
    exact hx_not_zero (mem_zeroSet_iff.mpr ⟨hxA, h0.symm⟩)
  -- First show `0 ≤ -unitSphereMinDirDeriv θ A x` using a witness in `zeroSet θ A`.
  have hneg_phi_nonneg : (0 : EReal) ≤ -unitSphereMinDirDeriv θ A x := by
    rcases hS₀ with ⟨s₀, hs₀⟩
    rw [mem_zeroSet_iff] at hs₀
    have hs₀_ne_x : s₀ ≠ x := fun heq ↦ by
      rw [heq] at hs₀
      exact hx_pos.ne' hs₀.2
    let v₀ : X := ‖s₀ - x‖⁻¹ • (s₀ - x)
    have hnorm_pos : 0 < ‖s₀ - x‖ := norm_sub_pos_iff.mpr hs₀_ne_x
    have hv₀_mem : v₀ ∈ posTangentConeAt A x :=
      VariationalAnalysis.smul_mem_posTangentConeAt
        (VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hConv.convex hxA hs₀.1)
        (inv_nonneg.mpr hnorm_pos.le)
    have hv₀_norm : ‖v₀‖ = 1 := by
      dsimp only [v₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hs₀_bot : θ s₀ ≠ ⊥ := by simp [hs₀.2]
    have hs₀_top : θ s₀ ≠ ⊤ := by simp [hs₀.2]
    have hsec := dirDeriv_unit_secant_le_of_convex hConv hxA hs₀.1 hs₀_ne_x hs₀_bot hs₀_top
      (hDir v₀ hv₀_mem)
    have hθs₀_real : (θ s₀).toReal = 0 := by simp [hs₀.2]
    have hθx_real_pos : 0 < (θ x).toReal := EReal.toReal_pos hx_pos hx_top
    have hdir_neg : dirDeriv θ x v₀ ≤ 0 := by
      have hquot_neg : ((θ s₀).toReal - (θ x).toReal) / ‖s₀ - x‖ < 0 := by
        rw [hθs₀_real, zero_sub, neg_div]
        exact neg_lt_zero.mpr (div_pos hθx_real_pos hnorm_pos)
      exact hsec.trans hquot_neg.le
    have hphi_le : unitSphereMinDirDeriv θ A x ≤ 0 :=
      (unitSphereMinDirDeriv_le_of_mem hv₀_mem hv₀_norm).trans (EReal.coe_nonpos.mpr hdir_neg)
    exact EReal.neg_nonneg.mpr hphi_le
  -- Bound every feasible difference quotient in `globalSlope θ A x`.
  have hslope_le :
      globalSlope θ A x ≤ (-unitSphereMinDirDeriv θ A x).toENNReal := by
    rw [globalSlope_def]
    refine iSup₂_le fun y hyA ↦ iSup_le fun hxy ↦ ?_
    have hyx : y ≠ x := fun heq ↦ by
      rw [heq] at hxy
      exact lt_irrefl _ hxy
    have hy_bot : θ y ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hθ_nonneg y hyA)
    have hy_top : θ y ≠ ⊤ := ne_top_of_lt hxy
    rw [toENNReal_sub_div_norm_of_lt hx_top hy_bot hxy]
    let v : X := ‖y - x‖⁻¹ • (y - x)
    have hnorm_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
    have hv_mem : v ∈ posTangentConeAt A x :=
      VariationalAnalysis.smul_mem_posTangentConeAt
        (VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hConv.convex hxA hyA)
        (inv_nonneg.mpr hnorm_pos.le)
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hsec := dirDeriv_unit_secant_le_of_convex hConv hxA hyA hyx hy_bot hy_top (hDir v hv_mem)
    have hquot_le : (((θ x).toReal - (θ y).toReal) / ‖x - y‖ : ℝ) ≤ -dirDeriv θ x v := by
      rw [norm_sub_rev]
      have hneg : -(((θ y).toReal - (θ x).toReal) / ‖y - x‖) ≤ -dirDeriv θ x v :=
        neg_le_neg hsec
      have hrew : -(((θ y).toReal - (θ x).toReal) / ‖y - x‖) =
          ((θ x).toReal - (θ y).toReal) / ‖y - x‖ := by ring
      linarith
    have hle_ereal :
        ((((θ x).toReal - (θ y).toReal) / ‖x - y‖ : ℝ) : EReal) ≤
          -unitSphereMinDirDeriv θ A x := by
      calc
        ((((θ x).toReal - (θ y).toReal) / ‖x - y‖ : ℝ) : EReal)
          ≤ ((-dirDeriv θ x v : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hquot_le
        _ = -(dirDeriv θ x v : EReal) := EReal.coe_neg _
        _ ≤ -unitSphereMinDirDeriv θ A x :=
            EReal.neg_le_neg_iff.mpr (unitSphereMinDirDeriv_le_of_mem hv_mem hv_norm)
    rw [← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal hle_ereal
  calc
    (globalSlope θ A x).toEReal
      ≤ ((-unitSphereMinDirDeriv θ A x).toENNReal).toEReal :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hslope_le
    _ = -unitSphereMinDirDeriv θ A x := EReal.coe_toENNReal hneg_phi_nonneg

/-- **Slope lower bound under Lipschitz continuity**: if `θ` satisfies `IsLipschitzWith L θ` and
is directionally differentiable along `posTangentConeAt A x`, then
`-unitSphereMinDirDeriv θ A x ≤ (globalSlope θ A x).toEReal`. -/
theorem neg_unitSphereMinDirDeriv_le_globalSlope_of_lipschitz {θ : X → EReal} {A : Set X}
    {L : ℝ} (hLip : IsLipschitzWith L θ) {x : X}
    (hDir : ∀ v ∈ posTangentConeAt A x, DirDifferentiableAt θ x v) :
    -unitSphereMinDirDeriv θ A x ≤ (globalSlope θ A x).toEReal := by
  refine EReal.neg_le_of_neg_le ?_
  rw [le_unitSphereMinDirDeriv_iff]
  intro v hv hnorm
  refine EReal.neg_le_of_neg_le ?_
  rcases le_or_gt 0 (dirDeriv θ x v) with hd_nonneg | hd_neg
  · have h1 : -(dirDeriv θ x v : EReal) ≤ 0 :=
      EReal.neg_le_zero.mpr (EReal.coe_nonneg.mpr hd_nonneg)
    exact h1.trans (EReal.coe_ennreal_nonneg (globalSlope θ A x))
  · -- Case `dirDeriv θ x v < 0`: construct tangent sequence `y_n = x + t_n • w_n ∈ A`.
    rcases mem_posTangentConeAt_iff_exists_seq.mp hv with
      ⟨t, w, ht_pos, ht_lim, hw_lim, hmemA⟩
    have ht_Ioi : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩
    have hq_lim :
        Tendsto (fun n : ℕ ↦ ((θ (x + t n • v)).toReal - (θ x).toReal) / t n)
          atTop (𝓝 (dirDeriv θ x v)) :=
      (hDir v hv).hasDirDerivAt.tendsto_div.comp ht_Ioi
    have herr_lim : Tendsto (fun n : ℕ ↦ L * ‖w n - v‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).const_mul L)
    have hupper_lim :
        Tendsto (fun n : ℕ ↦
          ((θ (x + t n • v)).toReal - (θ x).toReal) / t n + L * ‖w n - v‖)
          atTop (𝓝 (dirDeriv θ x v)) := by
      simpa only [add_zero] using hq_lim.add herr_lim
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖w n‖) atTop (𝓝 1) := by
      rw [← hnorm]
      exact hw_lim.norm
    have hratio_lim :
        Tendsto (fun n : ℕ ↦
          (1 / ‖w n‖) * (((θ x).toReal - (θ (x + t n • v)).toReal) / t n - L * ‖w n - v‖))
          atTop (𝓝 (-dirDeriv θ x v)) := by
      have hnum_lim :
          Tendsto (fun n : ℕ ↦
            ((θ x).toReal - (θ (x + t n • v)).toReal) / t n - L * ‖w n - v‖)
            atTop (𝓝 (-dirDeriv θ x v)) := by
        refine hupper_lim.neg.congr fun n ↦ ?_
        ring
      have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ‖w n‖) atTop (𝓝 (1 / 1)) :=
        tendsto_const_nhds.div hnorm_lim one_ne_zero
      simpa using hinv_lim.mul hnum_lim
    rcases eq_or_ne (globalSlope θ A x) ⊤ with htop | hne_top
    · rw [htop]
      exact le_top
    · set M : ℝ := (globalSlope θ A x).toReal
      have hslope_coe : (globalSlope θ A x).toEReal = (M : EReal) :=
        (EReal.coe_ennreal_toReal hne_top).symm
      rw [hslope_coe, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      refine le_of_tendsto hratio_lim ?_
      have hev_neg :
          ∀ᶠ n in atTop,
            ((θ (x + t n • v)).toReal - (θ x).toReal) / t n + L * ‖w n - v‖ < 0 :=
        hupper_lim.eventually (Iio_mem_nhds hd_neg)
      have hev_norm : ∀ᶠ n in atTop, 0 < ‖w n‖ :=
        hnorm_lim.eventually (Ioi_mem_nhds one_pos)
      filter_upwards [hev_neg, hev_norm] with n hn_neg hn_norm
      set y : X := x + t n • w n
      have htn : 0 < t n := ht_pos n
      have hdiff_y :
          ((θ y).toReal - (θ x).toReal) / t n ≤
            ((θ (x + t n • v)).toReal - (θ x).toReal) / t n + L * ‖w n - v‖ := by
        have hlip_y :
            (θ y).toReal - (θ (x + t n • v)).toReal ≤ L * (t n * ‖w n - v‖) := by
          calc
            (θ y).toReal - (θ (x + t n • v)).toReal
              ≤ |(θ y).toReal - (θ (x + t n • v)).toReal| := le_abs_self _
            _ ≤ L * ‖y - (x + t n • v)‖ := hLip.abs_toReal_sub_le _ _
            _ = L * (t n * ‖w n - v‖) := by
                dsimp only [y]
                rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg htn.le]
        rw [div_add' _ _ _ htn.ne', div_le_div_iff_of_pos_right htn]
        linarith
      have hy_lt_real : (θ y).toReal < (θ x).toReal := by
        have hdiv_neg : ((θ y).toReal - (θ x).toReal) / t n < 0 := hdiff_y.trans_lt hn_neg
        have hmul_neg : ((θ y).toReal - (θ x).toReal) / t n * t n < 0 * t n :=
          mul_lt_mul_of_pos_right hdiv_neg htn
        rw [div_mul_cancel₀ _ htn.ne', zero_mul] at hmul_neg
        linarith
      have hy_lt : θ y < θ x := by
        rw [hLip.coe_toReal y, hLip.coe_toReal x, EReal.coe_lt_coe_iff]
        exact hy_lt_real
      have hle_M : ((θ x).toReal - (θ y).toReal) / ‖x - y‖ ≤ M := by
        have hle_enn := le_globalSlope_of_lt (hmemA n) hy_lt
        rw [toENNReal_sub_div_norm_of_lt (hLip.ne_top x) (hLip.ne_bot y) hy_lt] at hle_enn
        exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_enn
      have hnorm_xy : ‖x - y‖ = t n * ‖w n‖ := by
        dsimp only [y]
        rw [norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htn.le]
      have hrev :
          ((θ x).toReal - (θ (x + t n • v)).toReal) / t n - L * ‖w n - v‖ ≤
            ((θ x).toReal - (θ y).toReal) / t n := by
        have h1 : -(((θ (x + t n • v)).toReal - (θ x).toReal) / t n + L * ‖w n - v‖) ≤
            -(((θ y).toReal - (θ x).toReal) / t n) := neg_le_neg hdiff_y
        have h2 : -(((θ (x + t n • v)).toReal - (θ x).toReal) / t n + L * ‖w n - v‖) =
            ((θ x).toReal - (θ (x + t n • v)).toReal) / t n - L * ‖w n - v‖ := by ring
        have h3 : -(((θ y).toReal - (θ x).toReal) / t n) =
            ((θ x).toReal - (θ y).toReal) / t n := by ring
        linarith
      calc
        (1 / ‖w n‖) * (((θ x).toReal - (θ (x + t n • v)).toReal) / t n - L * ‖w n - v‖)
          ≤ (1 / ‖w n‖) * (((θ x).toReal - (θ y).toReal) / t n) :=
            mul_le_mul_of_nonneg_left hrev (by positivity)
        _ = ((θ x).toReal - (θ y).toReal) / (t n * ‖w n‖) := by
            field_simp [htn.ne', hn_norm.ne']
        _ = ((θ x).toReal - (θ y).toReal) / ‖x - y‖ := by rw [hnorm_xy]
        _ ≤ M := hle_M

/-- **Exact equality `(globalSlope θ A x).toEReal = -unitSphereMinDirDeriv θ A x`** for a
nonnegative function `θ` that is convex on `A` and Lipschitz on `X`, at any point
`x ∈ A \ zeroSet θ A` where `θ` is directionally differentiable along `posTangentConeAt A x`. -/
theorem globalSlope_eq_neg_unitSphereMinDirDeriv_of_convex_lipschitz {θ : X → EReal} {A : Set X}
    {L : ℝ} (hConv : IsConvexOnEReal A θ) (hLip : IsLipschitzWith L θ)
    (hS₀ : (zeroSet θ A).Nonempty) (hθ_nonneg : ∀ y ∈ A, 0 ≤ θ y)
    {x : X} (hx : x ∈ A \ zeroSet θ A)
    (hDir : ∀ v ∈ posTangentConeAt A x, DirDifferentiableAt θ x v) :
    (globalSlope θ A x).toEReal = -unitSphereMinDirDeriv θ A x :=
  le_antisymm
    (globalSlope_le_neg_unitSphereMinDirDeriv_of_convex hConv hS₀ hθ_nonneg hx hDir)
    (neg_unitSphereMinDirDeriv_le_globalSlope_of_lipschitz hLip hDir)

end SlopeComparison

/-! ### Directional-derivative characterizations of global error bounds -/

section GlobalErrorBoundCharacterization

/-- Uniform positivity of `globalSlope` on `A \ zeroSet θ A` implies `HasErrorBoundOn θ A` on any
closed subset `A` of a Banach space when `θ` is nonnegative and lower semicontinuous on `A`. -/
private theorem hasErrorBoundOn_of_uniform_globalSlope {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {θ : X → EReal} {A : Set X} (hA_closed : IsClosed A)
    (hS₀ : (zeroSet θ A).Nonempty) (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (hθ_lsc : LowerSemicontinuousOn θ A) {γ : ℝ} (hγ : 0 < γ)
    (hslope : ∀ x ∈ A \ zeroSet θ A, ENNReal.ofReal γ ≤ globalSlope θ A x) :
    HasErrorBoundOn θ A := by
  let c : ℝ := γ / 2
  have hc : 0 < c := half_pos hγ
  -- Step 1: every `x ∈ A \ zeroSet θ A` with `θ x ≠ ⊤` admits a strict descent point `y ∈ A`.
  have hdescent : ∀ z ∈ A \ zeroSet θ A, θ z ≠ ⊤ →
      ∃ y ∈ A, y ≠ z ∧ θ y ≤ θ z - ((c * ‖z - y‖ : ℝ) : EReal) := by
    intro z hz hz_top
    have hlt_slope : ENNReal.ofReal c < globalSlope θ A z := by
      refine lt_of_lt_of_le ?_ (hslope z hz)
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).mpr (half_lt_self hγ)
    rw [globalSlope_def, lt_iSup_iff] at hlt_slope
    rcases hlt_slope with ⟨y, hy⟩
    rw [lt_iSup_iff] at hy
    rcases hy with ⟨hyA, hy⟩
    rw [lt_iSup_iff] at hy
    rcases hy with ⟨hzy, hquot⟩
    have hy_bot : θ y ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hθ_nonneg y hyA)
    have hy_top : θ y ≠ ⊤ := ne_top_of_lt hzy
    have hz_bot : θ z ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hθ_nonneg z hz.1)
    rw [toENNReal_sub_div_norm_of_lt hz_top hy_bot hzy] at hquot
    have hzy_pos : 0 < ((θ z).toReal - (θ y).toReal) / ‖z - y‖ :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc).trans hquot)
    have hreal_lt : c < ((θ z).toReal - (θ y).toReal) / ‖z - y‖ :=
      (ENNReal.ofReal_lt_ofReal_iff hzy_pos).mp hquot
    have hyz_ne : y ≠ z := fun heq ↦ by
      rw [heq] at hzy
      exact lt_irrefl _ hzy
    have hnorm_pos : 0 < ‖z - y‖ := norm_sub_pos_iff.mpr hyz_ne.symm
    have hmul_lt : c * ‖z - y‖ < (θ z).toReal - (θ y).toReal :=
      (lt_div_iff₀ hnorm_pos).mp hreal_lt
    refine ⟨y, hyA, hyz_ne, ?_⟩
    rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hz_top hz_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  -- Step 2: deduce the error bound with constant `τ = 1 / c` via Ekeland's variational principle.
  rw [hasErrorBoundOn_iff]
  refine ⟨1 / c, one_div_pos.mpr hc, fun x₀ hx₀A ↦ ?_⟩
  rcases eq_or_ne (θ x₀) ⊤ with hx₀_top | hx₀_top
  · rw [hx₀_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr (one_div_pos.mpr hc))]
    exact le_top
  · rcases (hθ_nonneg x₀ hx₀A).eq_or_lt with hx₀_zero | hx₀_pos
    · have hx₀_mem : x₀ ∈ zeroSet θ A := mem_zeroSet_iff.mpr ⟨hx₀A, hx₀_zero.symm⟩
      have hdist0 : Metric.infDist x₀ (zeroSet θ A) = 0 :=
        Metric.infDist_zero_of_mem hx₀_mem
      rw [infEDist_zeroSet_toEReal hS₀ x₀, hdist0, ← hx₀_zero, mul_zero, EReal.coe_zero]
    · by_contra! hcontra
      rw [infEDist_zeroSet_toEReal hS₀ x₀] at hcontra
      have hx₀_bot : θ x₀ ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hx₀_pos.le
      have hx₀_coe : θ x₀ = ((θ x₀).toReal : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
      rw [hx₀_coe, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hcontra
      have hCompleteA : CompleteSpace A := hA_closed.isComplete.completeSpace_coe
      let f : A → EReal := A.domRestrict θ
      have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_restrict_iff.mpr hθ_lsc
      have hf_bot : ∀ a : A, f a ≠ ⊥ := fun a ↦
        ne_bot_of_le_ne_bot EReal.zero_ne_bot (hθ_nonneg a.1 a.2)
      have hf_bdd : ∀ a : A, ((0 : ℝ) : EReal) ≤ f a := fun a ↦ hθ_nonneg a.1 a.2
      let a₀ : A := ⟨x₀, hx₀A⟩
      have ha₀_top : f a₀ ≠ ⊤ := hx₀_top
      let ε : ℝ := (θ x₀).toReal
      have hε_pos : 0 < ε := EReal.toReal_pos hx₀_pos hx₀_top
      let lam : ℝ := ε / c
      have hlam_pos : 0 < lam := div_pos hε_pos hc
      have hsInf_zero : (0 : EReal) ≤ sInf (Set.range f) := by
        refine le_sInf ?_
        rintro _ ⟨a, rfl⟩
        exact hθ_nonneg a.1 a.2
      have hmin : f a₀ ≤ sInf (Set.range f) + (ε : EReal) := by
        calc
          f a₀ = (ε : EReal) := hx₀_coe
          _ = 0 + (ε : EReal) := (zero_add _).symm
          _ ≤ sInf (Set.range f) + (ε : EReal) := add_le_add_left hsInf_zero _
      obtain ⟨z, _, hz_top, hz_dist, hz_strict⟩ :=
        ekeland_variational_principle_ereal hf_bot hf_lsc hf_bdd ha₀_top hε_pos hlam_pos hmin
      by_cases hzS₀ : z.1 ∈ zeroSet θ A
      · have hd_le : Metric.infDist x₀ (zeroSet θ A) ≤ lam := by
          calc
            Metric.infDist x₀ (zeroSet θ A) ≤ dist x₀ z.1 := Metric.infDist_le_dist_of_mem hzS₀
            _ = dist a₀ z := rfl
            _ ≤ lam := hz_dist
        have hlam_eq : lam = (1 / c) * (θ x₀).toReal := by
          dsimp only [lam, ε]
          ring
        linarith
      · obtain ⟨y, hyA, hyz_ne, hy_le⟩ := hdescent z.1 ⟨z.2, hzS₀⟩ hz_top
        let ya : A := ⟨y, hyA⟩
        have hya_ne : ya ≠ z := fun heq ↦ hyz_ne (congrArg Subtype.val heq)
        have hstrict := hz_strict ya hya_ne
        have hratio_eq : ε / lam = c := div_div_cancel₀ hε_pos.ne'
        have hdist_eq : dist ya z = ‖z.1 - y‖ := by
          change dist y z.1 = ‖z.1 - y‖
          rw [dist_comm, dist_eq_norm]
        rw [hratio_eq, hdist_eq] at hstrict
        exact not_lt_of_ge hy_le hstrict

/-- A global error bound `HasErrorBoundOn θ A` with constant `τ > 0` implies the uniform slope
lower bound `ENNReal.ofReal (1 / τ) ≤ globalSlope θ A x` for every `x ∈ A \ zeroSet θ A`. -/
private theorem uniform_globalSlope_of_hasErrorBoundOn {X : Type*} [NormedAddCommGroup X]
    {θ : X → EReal} {A : Set X} (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hEB : HasErrorBoundOn θ A) :
    ∃ γ > (0 : ℝ), ∀ x ∈ A \ zeroSet θ A, ENNReal.ofReal γ ≤ globalSlope θ A x := by
  rw [hasErrorBoundOn_iff] at hEB
  rcases hEB with ⟨τ, hτ, hbound⟩
  refine ⟨1 / τ, one_div_pos.mpr hτ, fun x hx ↦ ?_⟩
  have hxA : x ∈ A := hx.1
  have hx_pos : 0 < θ x := by
    refine lt_of_le_of_ne (hθ_nonneg x hxA) fun h0 ↦ ?_
    exact hx.2 (mem_zeroSet_iff.mpr ⟨hxA, h0.symm⟩)
  have hx_bot : θ x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hx_pos.le
  rcases eq_or_ne (θ x) ⊤ with hx_top | hx_top
  · rcases hS₀ with ⟨y, hy⟩
    rw [mem_zeroSet_iff] at hy
    have hyx : y ≠ x := fun heq ↦ by
      rw [heq] at hy
      exact EReal.zero_ne_top (hy.2.symm.trans hx_top)
    have hy_top : θ y < ⊤ := by simp [hy.2]
    rw [globalSlope_eq_top_of_eq_top hx_top hy.1 hy_top hyx]
    exact le_top
  · set d : ℝ := Metric.infDist x (zeroSet θ A)
    have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
    have hθx_real_pos : 0 < (θ x).toReal := EReal.toReal_pos hx_pos hx_top
    have hd_le : d ≤ τ * (θ x).toReal := by
      have hb := hbound x hxA
      rw [infEDist_zeroSet_toEReal hS₀ x, ← EReal.coe_toReal hx_top hx_bot,
        ← EReal.coe_mul, EReal.coe_le_coe_iff] at hb
      exact hb
    rcases hd_nonneg.eq_or_lt with hd_zero | hd_pos
    · -- When `Metric.infDist x (zeroSet θ A) = 0`, choose `y ∈ zeroSet θ A` with
      -- `dist x y < τ * (θ x).toReal`.
      have hrad_pos : 0 < τ * (θ x).toReal := mul_pos hτ hθx_real_pos
      have hinf_lt : Metric.infDist x (zeroSet θ A) < τ * (θ x).toReal := by
        change d < τ * (θ x).toReal
        linarith
      rcases (Metric.infDist_lt_iff hS₀).mp hinf_lt with ⟨y, hyS₀, hydist⟩
      rw [mem_zeroSet_iff] at hyS₀
      have hy_lt : θ y < θ x := hyS₀.2 ▸ hx_pos
      have hyx : x ≠ y := fun heq ↦ by
        rw [← heq] at hyS₀
        exact hx_pos.ne' hyS₀.2
      have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx
      have hnorm_lt : ‖x - y‖ < τ * (θ x).toReal := by rwa [← dist_eq_norm]
      have hle_slope := le_globalSlope_of_lt hyS₀.1 hy_lt
      have hy_bot : θ y ≠ ⊥ := by simp [hyS₀.2]
      rw [toENNReal_sub_div_norm_of_lt hx_top hy_bot hy_lt] at hle_slope
      have hy_real : (θ y).toReal = 0 := by simp [hyS₀.2]
      refine (ENNReal.ofReal_le_ofReal ?_).trans hle_slope
      rw [hy_real, sub_zero, div_le_div_iff₀ hτ hnorm_pos]
      linarith
    · -- When `d > 0`, let `ε → 0⁺` along `(1 / τ) * (d / (d + ε))`.
      rcases eq_or_ne (globalSlope θ A x) ⊤ with hslope_top | hslope_ne_top
      · rw [hslope_top]
        exact le_top
      · rw [ENNReal.ofReal_le_iff_le_toReal hslope_ne_top]
        have hlim :
            Tendsto (fun ε : ℝ ↦ (1 / τ) * (d / (d + ε))) (𝓝[>] 0) (𝓝 (1 / τ)) := by
          have hden : Tendsto (fun ε : ℝ ↦ d + ε) (𝓝[>] 0) (𝓝 (d + 0)) :=
            (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
          have hdiv : Tendsto (fun ε : ℝ ↦ d / (d + ε)) (𝓝[>] 0) (𝓝 (d / (d + 0))) :=
            tendsto_const_nhds.div hden (by linarith)
          have hmul := hdiv.const_mul (1 / τ)
          rwa [add_zero, div_self hd_pos.ne', mul_one] at hmul
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hinf_lt : Metric.infDist x (zeroSet θ A) < d + ε := by
          change d < d + ε
          linarith
        rcases (Metric.infDist_lt_iff hS₀).mp hinf_lt with ⟨y, hyS₀, hydist⟩
        rw [mem_zeroSet_iff] at hyS₀
        have hy_lt : θ y < θ x := hyS₀.2 ▸ hx_pos
        have hyx : x ≠ y := fun heq ↦ by
          rw [← heq] at hyS₀
          exact hx_pos.ne' hyS₀.2
        have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx
        have hnorm_lt : ‖x - y‖ < d + ε := by rwa [← dist_eq_norm]
        have hle_slope := le_globalSlope_of_lt hyS₀.1 hy_lt
        have hy_bot : θ y ≠ ⊥ := by simp [hyS₀.2]
        rw [toENNReal_sub_div_norm_of_lt hx_top hy_bot hy_lt] at hle_slope
        have hle_real : ((θ x).toReal - (θ y).toReal) / ‖x - y‖ ≤ (globalSlope θ A x).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hslope_ne_top).mp hle_slope
        have hy_real : (θ y).toReal = 0 := by simp [hyS₀.2]
        have hde_pos : 0 < d + ε := by linarith
        have hstep1 : (1 / τ) * (d / (d + ε)) ≤ (θ x).toReal / (d + ε) := by
          have hd_div_le : d / τ ≤ (θ x).toReal := (div_le_iff₀ hτ).mpr (by linarith)
          calc
            (1 / τ) * (d / (d + ε))
              = (d / τ) / (d + ε) := by ring
            _ ≤ (θ x).toReal / (d + ε) := div_le_div_of_nonneg_right hd_div_le hde_pos.le
        have hstep2 : (θ x).toReal / (d + ε) ≤ ((θ x).toReal - (θ y).toReal) / ‖x - y‖ := by
          rw [hy_real, sub_zero]
          exact div_le_div_of_nonneg_left hθx_real_pos.le hnorm_pos hnorm_lt.le
        exact (hstep1.trans hstep2).trans hle_real

/-- **Sufficient directional-derivative criterion for global error bounds**: on a closed subset `A`
of a Banach space `X`, if `θ` satisfies `IsLipschitzWith L θ`, `zeroSet θ A` is nonempty, `θ` is
nonnegative on `A`, `θ` is directionally differentiable along `posTangentConeAt A x` for every
`x ∈ A \ zeroSet θ A`, and `(⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) < 0`, then
`HasErrorBoundOn θ A` holds. -/
theorem hasErrorBoundOn_of_iSup_unitSphereMinDirDeriv_lt_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {θ : X → EReal} {A : Set X}
    {L : ℝ} (hA_closed : IsClosed A) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ x ∈ A \ zeroSet θ A, ∀ v ∈ posTangentConeAt A x, DirDifferentiableAt θ x v)
    (hSup : (⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) < 0) :
    HasErrorBoundOn θ A := by
  by_cases hDiffEmpty : (A \ zeroSet θ A).Nonempty
  · set S : EReal := ⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x
    let S' : EReal := max S ((-1 : ℝ) : EReal)
    have hneg1_lt : ((-1 : ℝ) : EReal) < 0 := EReal.coe_neg'.mpr (by norm_num)
    have hS'_lt_zero : S' < 0 := max_lt hSup hneg1_lt
    have hS'_ne_top : S' ≠ ⊤ := ne_top_of_lt hS'_lt_zero
    have hS'_ne_bot : S' ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-1 : ℝ)) (le_max_right _ _)
    let γ : ℝ := -S'.toReal
    have hS'_coe : (S'.toReal : EReal) = S' := EReal.coe_toReal hS'_ne_top hS'_ne_bot
    have hγ_pos : 0 < γ := by
      have hlt : S'.toReal < 0 := by
        rw [← EReal.coe_lt_coe_iff, hS'_coe]
        exact hS'_lt_zero
      dsimp only [γ]
      linarith
    refine hasErrorBoundOn_of_uniform_globalSlope hA_closed hS₀ hθ_nonneg
      (hLip.lowerSemicontinuousOn A) hγ_pos fun x hx ↦ ?_
    have hphi_le_S : unitSphereMinDirDeriv θ A x ≤ S :=
      le_iSup₂ (f := fun z _ ↦ unitSphereMinDirDeriv θ A z) x hx
    have hphi_le_S' : unitSphereMinDirDeriv θ A x ≤ S' := hphi_le_S.trans (le_max_left _ _)
    have hγ_le_neg_phi : (γ : EReal) ≤ -unitSphereMinDirDeriv θ A x := by
      have hγ_coe : (γ : EReal) = -S' := by
        dsimp only [γ]
        rw [EReal.coe_neg, hS'_coe]
      rw [hγ_coe]
      exact EReal.neg_le_neg_iff.mpr hphi_le_S'
    have hle_ereal : (γ : EReal) ≤ (globalSlope θ A x).toEReal :=
      hγ_le_neg_phi.trans (neg_unitSphereMinDirDeriv_le_globalSlope_of_lipschitz hLip (hDir x hx))
    have hle_enn := EReal.toENNReal_le_toENNReal hle_ereal
    rwa [EReal.real_coe_toENNReal, EReal.toENNReal_coe] at hle_enn
  · -- Empty complement `A \ zeroSet θ A = ∅`: every `x ∈ A` lies in `zeroSet θ A`.
    rw [Set.not_nonempty_iff_eq_empty] at hDiffEmpty
    rw [hasErrorBoundOn_iff]
    refine ⟨1, one_pos, fun x hxA ↦ ?_⟩
    have hxS₀ : x ∈ zeroSet θ A := by
      by_contra hx_not
      have hmem : x ∈ A \ zeroSet θ A := ⟨hxA, hx_not⟩
      rw [hDiffEmpty] at hmem
      exact hmem
    have hdist0 : Metric.infDist x (zeroSet θ A) = 0 := Metric.infDist_zero_of_mem hxS₀
    rw [infEDist_zeroSet_toEReal hS₀ x, hdist0, (mem_zeroSet_iff.mp hxS₀).2, mul_zero,
      EReal.coe_zero]

/-- **Necessary directional-derivative criterion for global error bounds under convexity**: if
`A` and `θ` are convex (`IsConvexOnEReal A θ`), `zeroSet θ A` is nonempty, `θ` is nonnegative on
`A`, `θ` is directionally differentiable along `posTangentConeAt A x` for every
`x ∈ A \ zeroSet θ A`, and `HasErrorBoundOn θ A` holds, then
`(⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) < 0`. -/
theorem iSup_unitSphereMinDirDeriv_lt_zero_of_hasErrorBoundOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {θ : X → EReal} {A : Set X}
    (hConv : IsConvexOnEReal A θ) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x)
    (hDir : ∀ x ∈ A \ zeroSet θ A, ∀ v ∈ posTangentConeAt A x, DirDifferentiableAt θ x v)
    (hEB : HasErrorBoundOn θ A) :
    (⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) < 0 := by
  obtain ⟨γ, hγ_pos, hslope⟩ := uniform_globalSlope_of_hasErrorBoundOn hS₀ hθ_nonneg hEB
  have hbound : (⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) ≤ ((-γ : ℝ) : EReal) := by
    refine iSup₂_le fun x hx ↦ ?_
    have hle1 : (γ : EReal) ≤ (globalSlope θ A x).toEReal := by
      have henn := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hslope x hx)
      rwa [EReal.coe_ennreal_ofReal, max_eq_left hγ_pos.le] at henn
    have hle2 : (γ : EReal) ≤ -unitSphereMinDirDeriv θ A x :=
      hle1.trans
        (globalSlope_le_neg_unitSphereMinDirDeriv_of_convex hConv hS₀ hθ_nonneg hx (hDir x hx))
    rw [EReal.coe_neg]
    exact EReal.le_neg_of_le_neg hle2
  exact hbound.trans_lt (EReal.coe_neg'.mpr (neg_neg_of_pos hγ_pos))

/-- Directional differentiability along `posTangentConeAt A x` for a function `θ` that is convex
on `A` (`IsConvexOnEReal A θ`) and `L`-Lipschitz on `X` (`IsLipschitzWith L θ`): for any
`x ∈ A` and `v ∈ posTangentConeAt A x`, `DirDifferentiableAt θ x v` holds. -/
private theorem dirDifferentiableAt_posTangentCone_of_convexOn_lipschitz {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {θ : X → EReal} {A : Set X} {L : ℝ}
    (hConv : IsConvexOnEReal A θ) (hLip : IsLipschitzWith L θ) {x v : X}
    (hxA : x ∈ A) (hv : v ∈ posTangentConeAt A x) :
    DirDifferentiableAt θ x v := by
  have hConvR : ConvexOn ℝ A (fun z ↦ (θ z).toReal) :=
    hConv.convexOn_toReal_of_ne_top (fun z _ ↦ hLip.ne_bot z) (fun z _ ↦ hLip.ne_top z)
  -- Step 1: for any `y ∈ A` and `t > 0`, `t • (y - x)` is a direction of differentiability.
  have hRay : ∀ y ∈ A, ∀ c : ℝ, 0 < c → DirDifferentiableAt θ x (c • (y - x)) := by
    intro y hyA c hc
    suffices h1 : DirDifferentiableAt θ x (y - x) by
      obtain ⟨d, hd⟩ := h1
      exact ⟨c * d, hd.smul_dir hc.le⟩
    let q : ℝ → ℝ := fun t ↦ ((θ (x + t • (y - x))).toReal - (θ x).toReal) / t
    have hmono : MonotoneOn q (Set.Ioo 0 1) := by
      refine monotoneOn_iff_forall_lt.mpr fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_
      have ht₁0 : 0 < t₁ := ht₁.1
      have ht₂0 : 0 < t₂ := ht₂.1
      have ht₂_mem : x + t₂ • (y - x) ∈ A := by
        have hcomb : (1 - t₂) • x + t₂ • y = x + t₂ • (y - x) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [← hcomb]
        exact hConv.convex hxA hyA (sub_nonneg.mpr ht₂.2.le) ht₂0.le (sub_add_cancel 1 t₂)
      let lam : ℝ := t₁ / t₂
      have hlam0 : 0 ≤ lam := div_nonneg ht₁0.le ht₂0.le
      have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one ht₂0).mpr hlt.le)
      have hsum : (1 - lam) + lam = 1 := sub_add_cancel 1 lam
      have hcomb : (1 - lam) • x + lam • (x + t₂ • (y - x)) = x + t₁ • (y - x) := by
        have hmul : lam * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂0.ne'
        calc
          (1 - lam) • x + lam • (x + t₂ • (y - x))
            = ((1 - lam) + lam) • x + (lam * t₂) • (y - x) := by
                rw [smul_add, smul_smul, add_smul, add_assoc]
          _ = x + t₁ • (y - x) := by rw [hsum, one_smul, hmul]
      have hineq := hConvR.2 hxA ht₂_mem hlam1 hlam0 hsum
      rw [hcomb] at hineq
      simp only [smul_eq_mul] at hineq
      have hsub :
          (θ (x + t₁ • (y - x))).toReal - (θ x).toReal ≤
            (t₁ / t₂) * ((θ (x + t₂ • (y - x))).toReal - (θ x).toReal) := by
        dsimp only [lam] at hineq
        linarith
      dsimp only [q]
      rw [div_le_div_iff₀ ht₁0 ht₂0]
      have hmul := mul_le_mul_of_nonneg_right hsub ht₂0.le
      have hcancel :
          (t₁ / t₂) * ((θ (x + t₂ • (y - x))).toReal - (θ x).toReal) * t₂ =
            ((θ (x + t₂ • (y - x))).toReal - (θ x).toReal) * t₁ := by
        field_simp [ht₂0.ne']
      linarith
    have hbdd : BddBelow (q '' Set.Ioo 0 1) := by
      refine ⟨-(L * ‖y - x‖), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [q]
      rw [le_div_iff₀ ht.1]
      have habs : |(θ (x + t • (y - x))).toReal - (θ x).toReal| ≤ L * ‖y - x‖ * t := by
        calc
          |(θ (x + t • (y - x))).toReal - (θ x).toReal|
            ≤ L * ‖(x + t • (y - x)) - x‖ := hLip.abs_toReal_sub_le _ _
          _ = L * ‖y - x‖ * t := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
              ring
      linarith [neg_abs_le ((θ (x + t • (y - x))).toReal - (θ x).toReal)]
    have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
    have hnhds_eq : 𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
      refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds one_pos) ?_
      ext s
      simp only [mem_inter_iff, mem_Ioo, mem_Iio, mem_Ioi]
      tauto
    have htend_Ioi : Tendsto q (𝓝[>] 0) (𝓝 (sInf (q '' Set.Ioo 0 1))) := by
      simpa only [hnhds_eq] using hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
    exact ⟨sInf (q '' Set.Ioo 0 1), hLip.ne_bot x, hLip.ne_top x,
      Eventually.of_forall fun t ↦ ⟨hLip.ne_bot _, hLip.ne_top _⟩, htend_Ioi⟩
  -- Step 2: extend from the radial cone to its closure `posTangentConeAt A x`
  -- by uniform Lipschitz equicontinuity of difference quotients in the complete space `ℝ`.
  rw [posTangentConeAt_eq_closure_iUnion_smul_sub_of_convex hConv.convex hxA] at hv
  let Q : X → ℝ → ℝ := fun u t ↦ ((θ (x + t • u)).toReal - (θ x).toReal) / t
  have hQ_lip : ∀ (u₁ u₂ : X) {t : ℝ}, 0 < t → dist (Q u₁ t) (Q u₂ t) ≤ L * ‖u₁ - u₂‖ := by
    intro u₁ u₂ t ht
    rw [Real.dist_eq]
    have hrew : Q u₁ t - Q u₂ t =
        ((θ (x + t • u₁)).toReal - (θ (x + t • u₂)).toReal) / t := by
      dsimp only [Q]
      ring
    rw [hrew, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc
      |(θ (x + t • u₁)).toReal - (θ (x + t • u₂)).toReal|
        ≤ L * ‖(x + t • u₁) - (x + t • u₂)‖ := hLip.abs_toReal_sub_le _ _
      _ = L * ‖u₁ - u₂‖ * t := by
          rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
          ring
  have hne_bot : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  have hCauchy : Cauchy (map (Q v) (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hL1_pos : 0 < L + 1 := by linarith [hLip.nonneg]
    have hrad_pos : 0 < ε / (4 * (L + 1)) := by positivity
    rcases Metric.mem_closure_iff.mp hv (ε / (4 * (L + 1))) hrad_pos with ⟨u, hu_mem, hvu_dist⟩
    simp only [mem_iUnion, mem_image, exists_prop] at hu_mem
    rcases hu_mem with ⟨c, hc_pos, y, hyA, rfl⟩
    set u : X := c • (y - x)
    obtain ⟨du, hdu⟩ := hRay y hyA c hc_pos
    have hball_mem : Q u ⁻¹' Metric.ball du (ε / 4) ∈ 𝓝[>] (0 : ℝ) :=
      hdu.tendsto_div (Metric.ball_mem_nhds du (by positivity))
    let S : Set ℝ := Set.Ioi (0 : ℝ) ∩ (Q u ⁻¹' Metric.ball du (ε / 4))
    have hS_mem : S ∈ 𝓝[>] (0 : ℝ) := inter_mem self_mem_nhdsWithin hball_mem
    refine ⟨Q v '' S, image_mem_map hS_mem, ?_⟩
    rintro _ ⟨t₁, ⟨ht₁_pos, ht₁_ball⟩, rfl⟩ _ ⟨t₂, ⟨ht₂_pos, ht₂_ball⟩, rfl⟩
    have hvu_norm : L * ‖v - u‖ ≤ ε / 4 := by
      have hlt : ‖v - u‖ < ε / (4 * (L + 1)) := by rwa [← dist_eq_norm]
      have h1 : L * ‖v - u‖ ≤ (L + 1) * ‖v - u‖ := by
        nlinarith [norm_nonneg (v - u)]
      have h2 : (L + 1) * ‖v - u‖ ≤ (L + 1) * (ε / (4 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hlt.le hL1_pos.le
      have h3 : (L + 1) * (ε / (4 * (L + 1))) = ε / 4 := by
        field_simp [hL1_pos.ne']
      linarith
    have hd1 : dist (Q v t₁) (Q u t₁) ≤ ε / 4 := (hQ_lip v u ht₁_pos).trans hvu_norm
    have hd2 : dist (Q u t₂) (Q v t₂) ≤ ε / 4 := by
      rw [dist_comm]
      exact (hQ_lip v u ht₂_pos).trans hvu_norm
    have hd_mid : dist (Q u t₁) (Q u t₂) < ε / 2 := by
      have hb1 : dist (Q u t₁) du < ε / 4 := ht₁_ball
      have hb2 : dist du (Q u t₂) < ε / 4 := by
        rw [dist_comm]
        exact ht₂_ball
      linarith [dist_triangle (Q u t₁) du (Q u t₂)]
    calc
      dist (Q v t₁) (Q v t₂)
        ≤ dist (Q v t₁) (Q u t₁) + dist (Q u t₁) (Q u t₂) + dist (Q u t₂) (Q v t₂) :=
          dist_triangle4 _ _ _ _
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring
  obtain ⟨d, hd_lim⟩ := cauchy_map_iff_exists_tendsto.mp hCauchy
  exact ⟨d, hLip.ne_bot x, hLip.ne_top x,
    Eventually.of_forall fun t ↦ ⟨hLip.ne_bot _, hLip.ne_top _⟩, hd_lim⟩

/-- **Exact directional-derivative characterization of global error bounds** on a closed convex
subset `A` of a Banach space `X` for a nonnegative function `θ` that is convex on `A` and
Lipschitz on `X`: `HasErrorBoundOn θ A` holds if and only if
`(⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) < 0`. -/
theorem hasErrorBoundOn_iff_iSup_unitSphereMinDirDeriv_lt_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {θ : X → EReal} {A : Set X}
    {L : ℝ} (hA_closed : IsClosed A) (hConv : IsConvexOnEReal A θ)
    (hLip : IsLipschitzWith L θ) (hS₀ : (zeroSet θ A).Nonempty)
    (hθ_nonneg : ∀ x ∈ A, 0 ≤ θ x) :
    HasErrorBoundOn θ A ↔ (⨆ x ∈ A \ zeroSet θ A, unitSphereMinDirDeriv θ A x) < 0 := by
  have hDir : ∀ x ∈ A \ zeroSet θ A, ∀ v ∈ posTangentConeAt A x, DirDifferentiableAt θ x v :=
    fun x hx v hv ↦ dirDifferentiableAt_posTangentCone_of_convexOn_lipschitz hConv hLip hx.1 hv
  exact ⟨iSup_unitSphereMinDirDeriv_lt_zero_of_hasErrorBoundOn hConv hS₀ hθ_nonneg hDir,
    hasErrorBoundOn_of_iSup_unitSphereMinDirDeriv_lt_zero hA_closed hS₀ hθ_nonneg hLip hDir⟩

end GlobalErrorBoundCharacterization

end LipschitzAndConcaveConvexDirDeriv

end Papers.arxiv_2607_29004
