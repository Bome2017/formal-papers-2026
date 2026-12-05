module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.Convex.ProjectionBody
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# $L_p$-Zonotopes and $L_p$-Zonoids

This module formalizes Firey $L_p$-zonotopes and $L_p$-zonoids from Section 1.1 of
*Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):

1. **Finite $L_p$-sums of symmetric segments (`lpZonotope`)**: recursive construction via
   `ConvexBody.lpMinkowskiSum`, origin containment `zero_mem_lpZonotope`, and exact support
   function formula `innerSupportFun_lpZonotope`.
2. **$L_p$-zonotopes and $L_p$-zonoids (`IsLpZonotope`, `IsLpZonoid`)**: Hausdorff-closure
   definition, origin symmetry `IsLpZonoid.neg_eq`, closure under `lpMinkowskiSum`, linear images
   (`IsLpZonoid.map`), and arbitrary scalar dilations (`IsLpZonoid.smul`).
3. **Hausdorff stability**: Lipschitz bound `dist_lpMinkowskiSum_le` for `ConvexBody.lpMinkowskiSum`
   and Hausdorff continuity `continuous_projArea_left` for `ConvexBody.projArea`.

## Main declarations

- `Papers.arxiv_2608_24081.lpZonotope`, `Papers.arxiv_2608_24081.innerSupportFun_lpZonotope`
- `Papers.arxiv_2608_24081.IsLpZonotope`, `Papers.arxiv_2608_24081.IsLpZonoid`
- `Papers.arxiv_2608_24081.dist_lpMinkowskiSum_le`,
  `Papers.arxiv_2608_24081.continuous_projArea_left`

## Source correspondence

- Section 1.1 (L159–168): `lpZonotope`, `IsLpZonotope`, `IsLpZonoid`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

section LpZonoids

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The origin belongs to every origin-symmetric segment `[-v, v]`. -/
theorem zero_mem_symmSegment (v : E) : (0 : E) ∈ ConvexBody.symmSegment v :=
  ConvexBody.mem_symmSegment.mpr ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v⟩

/-- Casts `1 ≤ p` into `1 ≤ ENNReal.ofReal p`. -/
theorem one_le_ennrealOfReal {p : ℝ} (hp : 1 ≤ p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp

private def lpZonotopeAux {p : ℝ} (hp : 1 ≤ p) :
    ∀ {N : ℕ}, (Fin N → E) → {K : ConvexBody E // (0 : E) ∈ K}
  | 0, _ => ⟨0, rfl⟩
  | _ + 1, v =>
    let rest := lpZonotopeAux hp (Fin.tail v)
    ⟨(ConvexBody.symmSegment (v 0)).lpMinkowskiSum (one_le_ennrealOfReal hp)
        rest.1 (zero_mem_symmSegment (v 0)) rest.2,
      by
        rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
        exact Convex.zero_mem_lpMinkowskiSum (ConvexBody.symmSegment (v 0)).isCompact.isBounded
          (zero_mem_symmSegment (v 0)) rest.1.isCompact.isBounded rest.2⟩

/-- A finite $L_p$-Minkowski sum $\bigoplus_{i=0}^{N-1} [-v_i, v_i]$ of origin-symmetric line
segments in a finite-dimensional real inner product space `E`, for $p \ge 1$. -/
def lpZonotope {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (v : Fin N → E) : ConvexBody E :=
  (lpZonotopeAux hp v).1

/-- Definitional unfolding of `lpZonotope` at length `0`. -/
theorem lpZonotope_zero {p : ℝ} (hp : 1 ≤ p) (v : Fin 0 → E) :
    lpZonotope hp v = 0 := by rfl

/-- The origin always belongs to `lpZonotope hp v`. -/
theorem zero_mem_lpZonotope {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (v : Fin N → E) :
    (0 : E) ∈ lpZonotope hp v :=
  (lpZonotopeAux hp v).2

/-- Recursive step unfolding of `lpZonotope` at length `N + 1`. -/
theorem lpZonotope_succ {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (v : Fin (N + 1) → E) :
    lpZonotope hp v =
      (ConvexBody.symmSegment (v 0)).lpMinkowskiSum (one_le_ennrealOfReal hp)
        (lpZonotope hp (Fin.tail v)) (zero_mem_symmSegment (v 0))
        (zero_mem_lpZonotope hp (Fin.tail v)) := by rfl

/-- Support function of an $L_p$-zonotope `lpZonotope hp v`:
$h_{\bigoplus_p [-v_i, v_i]}(u) = \left(\sum_{i=0}^{N-1} |\langle v_i, u \rangle|^p\right)^{1/p}$.
-/
@[simp, grind =]
theorem innerSupportFun_lpZonotope {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (v : Fin N → E) (u : E) :
    (lpZonotope hp v).innerSupportFun u = (∑ i : Fin N, |⟪v i, u⟫| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  induction N with
  | zero =>
    rw [lpZonotope_zero, ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.supportFun_zero, Fin.sum_univ_zero,
      Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
  | succ m ih =>
    rw [lpZonotope_succ, ConvexBody.innerSupportFun_lpMinkowskiSum,
      Convex.lpSupportFun_of_ne_top hpt, htoReal, Convex.supportFun_eq_innerSupportFun,
      Convex.supportFun_eq_innerSupportFun, ConvexBody.innerSupportFun_symmSegment,
      ih (Fin.tail v),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Fin.sum_univ_succ]
    rfl

/-- An $L_p$-zonotope for `p ≥ 1`: a finite $L_p$-sum of symmetric segments `[-v_i, v_i]`. -/
def IsLpZonotope (p : ℝ) (K : ConvexBody E) : Prop :=
  ∃ (hp : 1 ≤ p) (N : ℕ) (v : Fin N → E), K = lpZonotope hp v

/-- Definitional unfolding of `IsLpZonotope`. -/
theorem isLpZonotope_def (p : ℝ) (K : ConvexBody E) :
    IsLpZonotope p K =
      ∃ (hp : 1 ≤ p) (N : ℕ) (v : Fin N → E), K = lpZonotope hp v := by rfl

/-- Characterization of `IsLpZonotope`. -/
@[simp, grind =]
theorem isLpZonotope_iff {p : ℝ} {K : ConvexBody E} :
    IsLpZonotope p K ↔ ∃ (hp : 1 ≤ p) (N : ℕ) (v : Fin N → E), K = lpZonotope hp v := Iff.rfl

/-- An $L_p$-zonoid for `p ≥ 1`: a Hausdorff-metric limit of $L_p$-zonotopes. -/
def IsLpZonoid (p : ℝ) (K : ConvexBody E) : Prop :=
  K ∈ closure {P : ConvexBody E | IsLpZonotope p P}

/-- Definitional unfolding of `IsLpZonoid`. -/
theorem isLpZonoid_def (p : ℝ) (K : ConvexBody E) :
    IsLpZonoid p K = (K ∈ closure {P : ConvexBody E | IsLpZonotope p P}) := by rfl

/-- Characterization of `IsLpZonoid`. -/
@[simp, grind =]
theorem isLpZonoid_iff {p : ℝ} {K : ConvexBody E} :
    IsLpZonoid p K ↔ K ∈ closure {P : ConvexBody E | IsLpZonotope p P} := Iff.rfl

/-- Every $L_p$-zonotope is an $L_p$-zonoid. -/
theorem IsLpZonotope.isLpZonoid {p : ℝ} {K : ConvexBody E} (hK : IsLpZonotope p K) :
    IsLpZonoid p K :=
  subset_closure hK

/-- Any constructed `lpZonotope hp v` satisfies `IsLpZonotope`. -/
theorem isLpZonotope_lpZonotope {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (v : Fin N → E) :
    IsLpZonotope p (lpZonotope hp v) :=
  ⟨hp, N, v, rfl⟩

/-- A single origin-symmetric segment `[-v, v]` is an $L_p$-zonotope for every `p ≥ 1`. -/
theorem isLpZonotope_symmSegment {p : ℝ} (hp : 1 ≤ p) (v : E) :
    IsLpZonotope p (ConvexBody.symmSegment v) := by
  refine ⟨hp, 1, fun _ ↦ v, ?_⟩
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ E u :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_symmSegment, innerSupportFun_lpZonotope,
    Fin.sum_univ_one]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- The origin convex body `{0}` is an $L_p$-zonotope for every `p ≥ 1`. -/
theorem isLpZonotope_zero {p : ℝ} (hp : 1 ≤ p) : IsLpZonotope p (0 : ConvexBody E) :=
  ⟨hp, 0, Fin.elim0, rfl⟩

/-- Every $L_p$-zonotope contains the origin. -/
theorem IsLpZonotope.zero_mem {p : ℝ} {K : ConvexBody E} (hK : IsLpZonotope p K) :
    (0 : E) ∈ K := by
  rcases hK with ⟨hp, N, v, rfl⟩
  exact zero_mem_lpZonotope hp v

/-- Every $L_p$-zonoid is associated with `1 ≤ p`. -/
theorem IsLpZonoid.one_le {p : ℝ} {K : ConvexBody E} (hK : IsLpZonoid p K) : 1 ≤ p := by
  by_contra hp
  have hempty : {P : ConvexBody E | IsLpZonotope p P} = ∅ := by
    ext P; simp only [mem_empty_iff_false, iff_false, mem_ofPred_eq, isLpZonotope_iff]
    rintro ⟨hp', _⟩; exact hp hp'
  rw [isLpZonoid_iff, hempty, closure_empty] at hK
  exact hK

/-- For any convex bodies `K, L`, `|K.innerSupportFun u - L.innerSupportFun u| ≤ ‖u‖ * dist K L`.
-/
theorem abs_innerSupportFun_sub_le (K L : ConvexBody E) (u : E) :
    |K.innerSupportFun u - L.innerSupportFun u| ≤ ‖u‖ * dist K L := by
  by_cases hu : u = 0
  · subst hu
    simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero_right]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set u₀ : E := ‖u‖⁻¹ • u
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hu_eq : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hupos.ne']
    conv_lhs =>
      rw [hu_eq, ConvexBody.innerSupportFun_smul_of_nonneg K u₀ hupos.le,
        ConvexBody.innerSupportFun_smul_of_nonneg L u₀ hupos.le, ← mul_sub, abs_mul,
        abs_of_nonneg hupos.le]
    refine mul_le_mul_of_nonneg_left ?_ hupos.le
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
    have hbdd : BddAbove ((fun f : StrongDual ℝ E ↦ |K.supportFun f - L.supportFun f|) ''
        Metric.closedBall 0 1) := by
      refine ⟨sSup ((‖·‖) '' (K : Set E)) + sSup ((‖·‖) '' (L : Set E)), ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact (abs_sub _ _).trans (add_le_add
        (by simpa [Real.norm_eq_abs] using K.norm_supportFun_closedBall_le ⟨f, hf⟩)
        (by simpa [Real.norm_eq_abs] using L.norm_supportFun_closedBall_le ⟨f, hf⟩))
    refine le_csSup hbdd ⟨InnerProductSpace.toDual ℝ E u₀, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, hu₀_norm]

/-- Every $L_p$-zonoid contains the origin. -/
theorem IsLpZonoid.zero_mem {p : ℝ} {K : ConvexBody E} (hK : IsLpZonoid p K) : (0 : E) ∈ K := by
  rw [← SetLike.mem_coe, Convex.mem_iff_forall_inner_le_supportFun K.isClosed K.convex
    K.nonempty K.isCompact.isBounded]
  simp_rw [Convex.supportFun_eq_innerSupportFun]
  intro u
  rw [inner_zero_left]
  rw [isLpZonoid_iff, Metric.mem_closure_iff] at hK
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -K.innerSupportFun u := neg_pos.mpr hlt
  by_cases hu : u = 0
  · subst hu
    rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, map_zero,
      ConvexBody.supportFun_zero_right] at hlt
    exact lt_irrefl 0 hlt
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    obtain ⟨P, hP, hPK⟩ := hK ((-K.innerSupportFun u) / (2 * ‖u‖)) (by positivity)
    have hP0 : 0 ≤ P.innerSupportFun u := by
      have := P.inner_le_innerSupportFun u hP.zero_mem
      simpa using this
    have hdiff := abs_innerSupportFun_sub_le P K u
    rw [dist_comm] at hPK
    have hle : P.innerSupportFun u - K.innerSupportFun u ≤ ‖u‖ * dist P K :=
      (le_abs_self _).trans hdiff
    have hmul : ‖u‖ * dist P K < ‖u‖ * ((-K.innerSupportFun u) / (2 * ‖u‖)) :=
      mul_lt_mul_of_pos_left hPK hupos
    have hsimp : ‖u‖ * ((-K.innerSupportFun u) / (2 * ‖u‖)) = (-K.innerSupportFun u) / 2 := by
      field_simp [hupos.ne']
    linarith

/-- Every $L_p$-zonoid is origin-symmetric: `-K = K`. -/
theorem IsLpZonoid.neg_eq {p : ℝ} {K : ConvexBody E} (hK : IsLpZonoid p K) : -K = K := by
  have hneg_zonotope : ∀ P : ConvexBody E, IsLpZonotope p P → -P = P := by
    rintro P ⟨hp, N, v, rfl⟩
    apply ConvexBody.eq_iff_supportFun_eq.mpr
    ext φ
    set u : E := (InnerProductSpace.toDual ℝ E).symm φ
    have hφ : φ = InnerProductSpace.toDual ℝ E u :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm
    rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← Convex.supportFun_eq_innerSupportFun, ConvexBody.coe_neg, Convex.supportFun_neg,
      Convex.supportFun_eq_innerSupportFun, innerSupportFun_lpZonotope,
      innerSupportFun_lpZonotope]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_neg_right, abs_neg]
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ E u :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    show (-K).innerSupportFun u = K.innerSupportFun (-u) from by
      rw [← Convex.supportFun_eq_innerSupportFun, ConvexBody.coe_neg,
        Convex.supportFun_neg, Convex.supportFun_eq_innerSupportFun]]
  have hlim : ∀ ε > 0, |K.innerSupportFun (-u) - K.innerSupportFun u| < ε := by
    intro ε hε
    rw [isLpZonoid_iff, Metric.mem_closure_iff] at hK
    obtain ⟨P, hP, hKP⟩ := hK (ε / (2 * (‖u‖ + 1))) (by positivity)
    have hPu : P.innerSupportFun (-u) = P.innerSupportFun u := by
      have := congrArg (fun C : ConvexBody E ↦ C.innerSupportFun u) (hneg_zonotope P hP)
      simpa [← Convex.supportFun_eq_innerSupportFun, ConvexBody.coe_neg,
        Convex.supportFun_neg] using this
    have h1 := abs_innerSupportFun_sub_le K P (-u)
    have h2 := abs_innerSupportFun_sub_le P K u
    rw [norm_neg] at h1
    rw [dist_comm P K] at h2
    have htri : |K.innerSupportFun (-u) - K.innerSupportFun u| ≤
        |K.innerSupportFun (-u) - P.innerSupportFun (-u)| +
        |P.innerSupportFun u - K.innerSupportFun u| := by
      rw [hPu]
      exact abs_sub_le _ _ _
    have hbound : 2 * (‖u‖ * dist K P) ≤ 2 * ((‖u‖ + 1) * dist K P) := by
      gcongr; linarith
    have hlt : 2 * ((‖u‖ + 1) * dist K P) < ε := by
      calc 2 * ((‖u‖ + 1) * dist K P)
          < 2 * ((‖u‖ + 1) * (ε / (2 * (‖u‖ + 1)))) := by
            gcongr
        _ = ε := by field_simp [show ‖u‖ + 1 ≠ 0 by positivity]
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ (hlim ε hε).le.trans (by linarith)) (abs_nonneg _)))

/-- Membership negation invariance for $L_p$-zonoids. -/
theorem IsLpZonoid.neg_mem {p : ℝ} {K : ConvexBody E} (hK : IsLpZonoid p K) {x : E}
    (hx : x ∈ K) : -x ∈ K := by
  have hx' : -x ∈ -K := by simpa using hx
  rwa [hK.neg_eq] at hx'

/-- Closedness of the set of $L_p$-zonoids in `ConvexBody E`. -/
theorem isClosed_setOf_isLpZonoid (p : ℝ) : IsClosed {K : ConvexBody E | IsLpZonoid p K} :=
  isClosed_closure

/-- Limit preservation for $L_p$-zonoids. -/
theorem IsLpZonoid.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ}
    {K : ι → ConvexBody E} {Z : ConvexBody E}
    (hK : ∀ᶠ i in l, IsLpZonoid p (K i)) (hlim : Tendsto K l (𝓝 Z)) :
    IsLpZonoid p Z :=
  (isClosed_setOf_isLpZonoid p).mem_of_tendsto hlim hK

/-- Concatenation of two $L_p$-zonotopes is an $L_p$-zonotope. -/
theorem IsLpZonotope.lpMinkowskiSum {p : ℝ} (hp : 1 ≤ p) {K L : ConvexBody E}
    (hK : IsLpZonotope p K) (hL : IsLpZonotope p L)
    (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) :
    IsLpZonotope p (K.lpMinkowskiSum (one_le_ennrealOfReal hp) L h0K h0L) := by
  rcases hK with ⟨_, N₁, v₁, rfl⟩
  rcases hL with ⟨_, N₂, v₂, rfl⟩
  refine ⟨hp, N₁ + N₂, Fin.append v₁ v₂, ?_⟩
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ E u :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_lpMinkowskiSum, Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le, Convex.supportFun_eq_innerSupportFun,
    Convex.supportFun_eq_innerSupportFun, innerSupportFun_lpZonotope,
    innerSupportFun_lpZonotope, innerSupportFun_lpZonotope]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Hausdorff-metric stability of `ConvexBody.lpMinkowskiSum` for finite $p \ge 1$. -/
theorem dist_lpMinkowskiSum_le {p : ℝ} (hp : 1 ≤ p)
    (K₁ K₂ L₁ L₂ : ConvexBody E)
    (h0K₁ : (0 : E) ∈ K₁) (h0K₂ : (0 : E) ∈ K₂)
    (h0L₁ : (0 : E) ∈ L₁) (h0L₂ : (0 : E) ∈ L₂) :
    dist (K₁.lpMinkowskiSum (one_le_ennrealOfReal hp) L₁ h0K₁ h0L₁)
        (K₂.lpMinkowskiSum (one_le_ennrealOfReal hp) L₂ h0K₂ h0L₂) ≤
      dist K₁ K₂ + dist L₁ L₂ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ?_ ?_
  · exact ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    set u : E := (InnerProductSpace.toDual ℝ E).symm φ
    have hu_norm : ‖u‖ ≤ 1 := by
      simpa [u, Metric.mem_closedBall, dist_zero_right] using hφ
    have hφ_eq : φ = InnerProductSpace.toDual ℝ E u :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm
    dsimp only
    rw [hφ_eq, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.innerSupportFun_lpMinkowskiSum, ConvexBody.innerSupportFun_lpMinkowskiSum,
      Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top,
      Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top, htoReal,
      Convex.supportFun_eq_innerSupportFun, Convex.supportFun_eq_innerSupportFun,
      Convex.supportFun_eq_innerSupportFun, Convex.supportFun_eq_innerSupportFun]
    set a₁ := K₁.innerSupportFun u
    set b₁ := L₁.innerSupportFun u
    set a₂ := K₂.innerSupportFun u
    set b₂ := L₂.innerSupportFun u
    have ha₁ : 0 ≤ a₁ := by simpa [a₁] using K₁.inner_le_innerSupportFun u h0K₁
    have hb₁ : 0 ≤ b₁ := by simpa [b₁] using L₁.inner_le_innerSupportFun u h0L₁
    have ha₂ : 0 ≤ a₂ := by simpa [a₂] using K₂.inner_le_innerSupportFun u h0K₂
    have hb₂ : 0 ≤ b₂ := by simpa [b₂] using L₂.inner_le_innerSupportFun u h0L₂
    have htri : |(a₁ ^ p + b₁ ^ p) ^ (1 / p) - (a₂ ^ p + b₂ ^ p) ^ (1 / p)| ≤
        (|a₁ - a₂| ^ p + |b₁ - b₂| ^ p) ^ (1 / p) := by
      have hmink : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ y₁ → 0 ≤ x₂ → 0 ≤ y₂ →
          (x₁ ^ p + y₁ ^ p) ^ (1 / p) ≤ (x₂ ^ p + y₂ ^ p) ^ (1 / p) +
            (|x₁ - x₂| ^ p + |y₁ - y₂| ^ p) ^ (1 / p) := by
        intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
        have hstep := Real.Lp_add_le_of_nonneg (s := Finset.univ)
          (f := ![x₂, y₂]) (g := ![|x₁ - x₂|, |y₁ - y₂|]) hp
          (fun i _ ↦ by fin_cases i <;> assumption)
          (fun i _ ↦ by fin_cases i <;> exact abs_nonneg _)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
        have h1 : x₁ ≤ x₂ + |x₁ - x₂| := by linarith [le_abs_self (x₁ - x₂)]
        have h2 : y₁ ≤ y₂ + |y₁ - y₂| := by linarith [le_abs_self (y₁ - y₂)]
        have hmono : (x₁ ^ p + y₁ ^ p) ^ (1 / p) ≤
            ((x₂ + |x₁ - x₂|) ^ p + (y₂ + |y₁ - y₂|) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity)
            (add_le_add (Real.rpow_le_rpow hx₁ h1 hp_pos.le)
              (Real.rpow_le_rpow hy₁ h2 hp_pos.le)) (by positivity)
        exact hmono.trans hstep
      have hrev := hmink a₂ b₂ a₁ b₁ ha₂ hb₂ ha₁ hb₁
      rw [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁] at hrev
      rw [abs_le]
      exact ⟨by linarith, by linarith [hmink a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂]⟩
    have hlp_le_l1 : (|a₁ - a₂| ^ p + |b₁ - b₂| ^ p) ^ (1 / p) ≤ |a₁ - a₂| + |b₁ - b₂| := by
      have hsum : (|a₁ - a₂| ^ p + |b₁ - b₂| ^ p) ^ (1 / p) ≤
          (|a₁ - a₂| ^ p) ^ (1 / p) + (|b₁ - b₂| ^ p) ^ (1 / p) := by
        simpa [Fin.sum_univ_two, Real.zero_rpow hp_pos.ne'] using
          Real.Lp_add_le_of_nonneg (s := Finset.univ)
            (f := ![|a₁ - a₂|, 0]) (g := ![0, |b₁ - b₂|]) hp
            (fun i _ ↦ by fin_cases i <;> simp) (fun i _ ↦ by fin_cases i <;> simp)
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hsum
      exact hsum
    have hK := (abs_innerSupportFun_sub_le K₁ K₂ u).trans
      (mul_le_of_le_one_left dist_nonneg hu_norm)
    have hL := (abs_innerSupportFun_sub_le L₁ L₂ u).trans
      (mul_le_of_le_one_left dist_nonneg hu_norm)
    linarith

/-- The $L_p$-Minkowski sum of two $L_p$-zonoids is an $L_p$-zonoid. -/
theorem IsLpZonoid.lpMinkowskiSum {p : ℝ} (hp : 1 ≤ p) {K L : ConvexBody E}
    (hK : IsLpZonoid p K) (hL : IsLpZonoid p L) :
    IsLpZonoid p (K.lpMinkowskiSum (one_le_ennrealOfReal hp) L hK.zero_mem hL.zero_mem) := by
  have h0K : (0 : E) ∈ K := hK.zero_mem
  have h0L : (0 : E) ∈ L := hL.zero_mem
  rw [isLpZonoid_iff, Metric.mem_closure_iff] at hK hL ⊢
  intro ε hε
  obtain ⟨P, hP, hPK⟩ := hK (ε / 2) (half_pos hε)
  obtain ⟨Q, hQ, hQL⟩ := hL (ε / 2) (half_pos hε)
  refine ⟨P.lpMinkowskiSum (one_le_ennrealOfReal hp) Q hP.zero_mem hQ.zero_mem,
    hP.lpMinkowskiSum hp hQ hP.zero_mem hQ.zero_mem, ?_⟩
  have hd := dist_lpMinkowskiSum_le hp K P L Q h0K hP.zero_mem h0L hQ.zero_mem
  linarith

/-- Image of an $L_p$-zonotope under a continuous linear map is an $L_p$-zonotope. -/
theorem IsLpZonotope.map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {p : ℝ} {K : ConvexBody E} (hK : IsLpZonotope p K) (T : E →L[ℝ] F) :
    IsLpZonotope p (K.map T) := by
  rcases hK with ⟨hp, N, v, rfl⟩
  refine ⟨hp, N, fun i ↦ T (v i), ?_⟩
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : F := (InnerProductSpace.toDual ℝ F).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ F u :=
    ((InnerProductSpace.toDual ℝ F).apply_symm_apply φ).symm
  have himg : (T '' (lpZonotope hp v : Set E)) = (T.toLinearMap '' (lpZonotope hp v : Set E)) :=
    rfl
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, innerSupportFun_lpZonotope,
    ConvexBody.innerSupportFun_def, ConvexBody.coe_map, himg, ← Convex.supportFun_def,
    Convex.supportFun_image_linearMap, Convex.supportFun_eq_innerSupportFun,
    innerSupportFun_lpZonotope]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.adjoint_inner_right]; rfl

end LpZonoids

section MapContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_map_le_opNorm_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (K L : ConvexBody E) :
    dist (K.map T) (L.map T) ≤ ‖T‖ * dist K L := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := dist K L + ε / (‖T‖ + 1)
  have hlt : dist K L < δ := by
    have : 0 < ε / (‖T‖ + 1) := div_pos hε (by positivity)
    linarith
  have hstep : ∀ (A B : ConvexBody E), dist A B < δ →
      ∀ y ∈ (A.map T : Set F), ∃ z ∈ (B.map T : Set F), dist y z ≤ ‖T‖ * δ := by
    intro A B hAB y hy
    rw [ConvexBody.coe_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hAB
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
        A.isCompact.isBounded B.isCompact.isBounded)
    refine ⟨T w, by rw [ConvexBody.coe_map]; exact ⟨w, hw, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (T.le_opNorm (x - w)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxw.le) (norm_nonneg T))
  have hdist : dist (K.map T) (L.map T) ≤ ‖T‖ * δ :=
    Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg T) (by positivity))
      (hstep K L hlt) (hstep L K (by rwa [dist_comm]))
  calc dist (K.map T) (L.map T) ≤ ‖T‖ * (dist K L + ε / (‖T‖ + 1)) := hdist
    _ = ‖T‖ * dist K L + (‖T‖ / (‖T‖ + 1)) * ε := by ring
    _ ≤ ‖T‖ * dist K L + 1 * ε := by
        gcongr; rw [div_le_one (by positivity)]; linarith
    _ = ‖T‖ * dist K L + ε := by ring

private lemma continuous_map_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : Continuous fun K : ConvexBody E ↦ K.map T := by
  have hlip : LipschitzWith ⟨‖T‖, norm_nonneg T⟩ fun K : ConvexBody E ↦ K.map T :=
    LipschitzWith.of_dist_le_mul (dist_map_le_opNorm_mul T)
  exact hlip.continuous

end MapContinuity

section LpZonoidsCont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Image of an $L_p$-zonoid under a continuous linear map is an $L_p$-zonoid. -/
theorem IsLpZonoid.map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {p : ℝ} {K : ConvexBody E} (hK : IsLpZonoid p K) (T : E →L[ℝ] F) :
    IsLpZonoid p (K.map T) := by
  rw [isLpZonoid_iff, Metric.mem_closure_iff] at hK ⊢
  intro ε hε
  obtain ⟨P, hP, hPK⟩ := hK (ε / (‖T‖ + 1)) (div_pos hε (by positivity))
  refine ⟨P.map T, hP.map T, ?_⟩
  have hdist := dist_map_le_opNorm_mul T K P
  have hpos : (0 : ℝ) < ‖T‖ + 1 := by positivity
  calc dist (K.map T) (P.map T) ≤ ‖T‖ * dist K P := hdist
    _ ≤ ‖T‖ * (ε / (‖T‖ + 1)) := mul_le_mul_of_nonneg_left hPK.le (norm_nonneg T)
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith

/-- Arbitrary scalar dilation of an $L_p$-zonoid is an $L_p$-zonoid. -/
theorem IsLpZonoid.smul {p : ℝ} {K : ConvexBody E} (hK : IsLpZonoid p K) (c : ℝ) :
    IsLpZonoid p (c • K) := by
  have heq : c • K = K.map (c • ContinuousLinearMap.id ℝ E) := by
    ext x; simp [ConvexBody.coe_smul, ConvexBody.coe_map, Set.mem_smul_set]
  rw [heq]; exact hK.map _

/-- Hausdorff continuity of `K ↦ K.projArea u` in a finite-dimensional real inner product space.
-/
@[continuity, fun_prop]
theorem continuous_projArea_left [MeasurableSpace E] [BorelSpace E] (u : E) :
    Continuous fun K : ConvexBody E ↦ K.projArea u := by
  let T : E →L[ℝ] (ℝ ∙ u)ᗮ :=
    (ℝ ∙ u)ᗮ.starProjection.codRestrict (ℝ ∙ u)ᗮ (Submodule.starProjection_apply_mem _)
  have hfn : (fun K : ConvexBody E ↦ K.projArea u) =
      fun K ↦ ‖u‖ * (volume : Measure (ℝ ∙ u)ᗮ).real
        ((K.map T : ConvexBody (ℝ ∙ u)ᗮ) : Set (ℝ ∙ u)ᗮ) := funext fun K ↦ by
    rw [ConvexBody.projArea_def, ConvexBody.coe_map]
    congr 2
    ext y
    dsimp only [T]
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  rw [hfn]
  exact continuous_const.mul (ConvexBody.continuous_volume_real.comp (continuous_map_clm T))

/-- Non-vacuity witness: a symmetric segment in `ℝ^2` is an $L_2$-zonotope and $L_2$-zonoid. -/
theorem isLpZonoid_symmSegment_finTwo_witness :
    IsLpZonoid (2 : ℝ) (ConvexBody.symmSegment (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
  (isLpZonotope_symmSegment (by norm_num : (1 : ℝ) ≤ 2) _).isLpZonoid

end LpZonoidsCont

end Papers.arxiv_2608_24081
