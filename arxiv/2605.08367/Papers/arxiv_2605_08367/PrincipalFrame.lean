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

public import Papers.arxiv_2605_08367.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Principal Moving Frame and Basic Compatibility System on Marginally Trapped Surfaces

This module formalizes Section 2 (lines 153–210) and the general-type condition of Section 3
(lines 276–281) of Miroslav Maksimović and Velichka Milousheva,
*"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.Preliminaries`:

1. Canonical conjugate null normal vector field `conjugateNullNormal` ($n_2 \in N_p M^2$)
   determined on a marginally trapped surface by $\langle n_2, n_2 \rangle = 0$ and
   $\langle H, n_2 \rangle = -1$, with existence, smoothness, and uniqueness in `normalSubspace`.
2. Parameter-independent extrinsic curvature invariants (`gaussCurvature`, `normalCurvature`,
   `shapeMeanSq`) via Gauss and Ricci equations in $\mathbb{R}^4_1$, non-umbilical marginally
   trapped surfaces (`shapeMeanSq z p ≠ 0`, i.e., $A_H \neq 0$, excluding flat-normal-bundle plane
   null curves with $A_H = 0$), and marginally trapped surfaces of general type (`IsGeneralTypeOn`).
3. Principal parameters (`IsPrincipalParamOn`), adapted pseudo-orthonormal frame
   `{geomX, geomY, geomN1, geomN2}`, the seven geometric functions
   (`geomNu`, `geomLambda`, `geomMu`, `geomGamma1`, `geomGamma2`, `geomBeta1`, `geomBeta2`),
   their smoothness, nonvanishing $\mu \neq 0$, and pseudo-orthonormal expansion identity.
4. All eight Frenet-type derivative equations and the curvature identities $K = 2\lambda\mu$,
   $\varkappa = -2\mu\nu$, and $\mathrm{shapeMeanSq} = \mu^2$.

The metric formulas for $\gamma_1, \gamma_2$ and the six compatibility partial differential
equations of Section 2 (lines 180–210) are formalized in `Papers.arxiv_2605_08367.BasicSystem`.

## Main declarations

- `Papers.arxiv_2605_08367.conjugateNullNormal`,
  `Papers.arxiv_2605_08367.IsMarginallyTrappedOn.eq_conjugateNullNormal_of_mem_normalSubspace`
- `Papers.arxiv_2605_08367.gaussCurvature`, `Papers.arxiv_2605_08367.normalCurvature`,
  `Papers.arxiv_2605_08367.shapeMeanSq`, `Papers.arxiv_2605_08367.IsGeneralTypeOn`
- `Papers.arxiv_2605_08367.IsPrincipalParamOn`, `Papers.arxiv_2605_08367.geomX`,
  `Papers.arxiv_2605_08367.geomY`, `Papers.arxiv_2605_08367.geomN1`,
  `Papers.arxiv_2605_08367.geomN2`
- `Papers.arxiv_2605_08367.geomNu`, `Papers.arxiv_2605_08367.geomLambda`,
  `Papers.arxiv_2605_08367.geomMu`, `Papers.arxiv_2605_08367.geomGamma1`,
  `Papers.arxiv_2605_08367.geomGamma2`, `Papers.arxiv_2605_08367.geomBeta1`,
  `Papers.arxiv_2605_08367.geomBeta2`
- `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongX_geomX`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongX_geomY`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongY_geomX`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongY_geomY`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongX_geomN1`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongY_geomN1`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongX_geomN2`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.derivAlongY_geomN2`
- `Papers.arxiv_2605_08367.IsPrincipalParamOn.gaussCurvature_eq`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.normalCurvature_eq`,
  `Papers.arxiv_2605_08367.IsPrincipalParamOn.shapeMeanSq_eq`

## Source correspondence

- `canpmts.tex`, Section 2 (lines 153–179) and Section 3 Remark
  (lines 276–281):
  - Conjugate null normal $n_2$ and principal frame $\{x, y, n_1, n_2\}$ (lines 153–158):
    `conjugateNullNormal`, `IsPrincipalParamOn`, `geomX`, `geomY`, `geomN1`, `geomN2`
  - Frenet-type derivative equations `\label{Eq-5}` (lines 159–175):
    `IsPrincipalParamOn.derivAlongX_geomX` through `IsPrincipalParamOn.derivAlongY_geomN2`
  - Nonvanishing $\mu \neq 0$ and curvature formulas `\label{eq:K_kappa}` (lines 176–179, 276–281):
    `IsPrincipalParamOn.geomMu_ne_zero`, `IsPrincipalParamOn.gaussCurvature_eq`,
    `IsPrincipalParamOn.normalCurvature_eq`, `IsPrincipalParamOn.shapeMeanSq_eq`, `IsGeneralTypeOn`

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2605_08367

section ConjugateNullNormal

/-- Standard timelike unit vector `![0, 0, 0, 1]` in `Minkowski31`. -/
def minkowski31TimeAxis : Minkowski31 := ![0, 0, 0, 1]

/-- Definitional unfolding of `minkowski31TimeAxis`. -/
theorem minkowski31TimeAxis_def : minkowski31TimeAxis = ![0, 0, 0, 1] := rfl

/-- Self inner product `⟨minkowski31TimeAxis, minkowski31TimeAxis⟩ = -1`. -/
theorem minkowski31Inner_timeAxis_self :
    minkowski31Inner minkowski31TimeAxis minkowski31TimeAxis = -1 := by
  simp [minkowski31TimeAxis]

private lemma minkowski31Inner_ne_zero_of_null_orth_timelike {h u : Minkowski31}
    (hu : minkowski31Inner u u < 0) (hh0 : h ≠ 0) (hh_null : minkowski31Inner h h = 0) :
    minkowski31Inner h u ≠ 0 := by
  intro hhu
  have hpos : 0 < -minkowski31Inner u u := neg_pos.mpr hu
  rw [minkowski31Inner_apply] at hu hh_null hhu hpos
  have hlag : (-(u 0 * u 0 + u 1 * u 1 + u 2 * u 2 - u 3 * u 3)) *
      (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) +
      ((h 0 * u 1 - h 1 * u 0) ^ 2 + (h 0 * u 2 - h 2 * u 0) ^ 2 +
        (h 1 * u 2 - h 2 * u 1) ^ 2) = 0 := by
    linear_combination u 3 ^ 2 * hh_null -
      (h 3 * u 3 + h 0 * u 0 + h 1 * u 1 + h 2 * u 2) * hhu
  have hnn2 : 0 ≤ (h 0 * u 1 - h 1 * u 0) ^ 2 + (h 0 * u 2 - h 2 * u 0) ^ 2 +
      (h 1 * u 2 - h 2 * u 1) ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsum_le : h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hm := mul_pos hpos hgt
    linarith
  have h0 := sq_nonneg (h 0); have h1 := sq_nonneg (h 1); have h2 := sq_nonneg (h 2)
  have hh0_0 : h 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hh1_0 : h 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hh2_0 : h 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hh3_0 : h 3 = 0 := by
    have h3sq : h 3 * h 3 = 0 := by rw [hh0_0, hh1_0, hh2_0] at hh_null; linarith
    exact mul_self_eq_zero.mp h3sq
  exact hh0 (by ext i; fin_cases i <;> assumption)

/-- Canonical conjugate null normal vector field $n_2(p) \in N_p M^2$ on a marginally trapped
surface, constructed algebraically from $H(p)$ and the normal projection of `minkowski31TimeAxis`
so that $\langle n_2, n_2 \rangle = 0$ and $\langle H, n_2 \rangle = -1$. -/
noncomputable def conjugateNullNormal (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  let H := meanCurvatureVec z p
  let w := normalProj z p minkowski31TimeAxis
  let c := minkowski31Inner H w
  (-c⁻¹) • w + (minkowski31Inner w w / (2 * c ^ 2)) • H

/-- Definitional unfolding of `conjugateNullNormal`. -/
theorem conjugateNullNormal_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    conjugateNullNormal z p =
      (-(minkowski31Inner (meanCurvatureVec z p) (normalProj z p minkowski31TimeAxis))⁻¹) •
          normalProj z p minkowski31TimeAxis +
        (minkowski31Inner (normalProj z p minkowski31TimeAxis)
            (normalProj z p minkowski31TimeAxis) /
          (2 * minkowski31Inner (meanCurvatureVec z p)
            (normalProj z p minkowski31TimeAxis) ^ 2)) •
          meanCurvatureVec z p := rfl

private lemma normalProj_timeAxis_timelike {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (normalProj z p minkowski31TimeAxis)
      (normalProj z p minkowski31TimeAxis) < 0 := by
  have hΔ := hz.firstFundDisc_ne_zero hp
  have hn := normalProj_mem_normalSubspace hΔ minkowski31TimeAxis
  have ht := tangentProj_mem_tangentSubspace z p minkowski31TimeAxis
  have horth := minkowski31Inner_tangent_normal_eq_zero ht hn
  have ht_nn := hz.minkowski31Inner_nonneg_of_mem_tangentSubspace hp ht
  have hcalc : minkowski31Inner minkowski31TimeAxis minkowski31TimeAxis =
      minkowski31Inner (tangentProj z p minkowski31TimeAxis)
        (tangentProj z p minkowski31TimeAxis) +
      minkowski31Inner (normalProj z p minkowski31TimeAxis)
        (normalProj z p minkowski31TimeAxis) := by
    conv_lhs => rw [← tangentProj_add_normalProj z p minkowski31TimeAxis]
    rw [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_add_right,
      horth, minkowski31Inner_comm (normalProj z p minkowski31TimeAxis) _, horth]; ring
  rw [minkowski31Inner_timeAxis_self] at hcalc
  linarith

private lemma minkowski31Inner_meanCurvatureVec_normalProj_ne_zero
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsMarginallyTrappedOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (meanCurvatureVec z p) (normalProj z p minkowski31TimeAxis) ≠ 0 :=
  minkowski31Inner_ne_zero_of_null_orth_timelike (normalProj_timeAxis_timelike hz.1 hp)
    (hz.2 p hp).1 (hz.2 p hp).2

/-- `conjugateNullNormal z p` belongs to `normalSubspace z p` when `firstFundDisc z p ≠ 0`. -/
theorem conjugateNullNormal_mem_normalSubspace {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) : conjugateNullNormal z p ∈ normalSubspace z p := by
  rw [conjugateNullNormal_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (normalProj_mem_normalSubspace hΔ _))
    (Submodule.smul_mem _ _ (meanCurvatureVec_mem_normalSubspace hΔ))

/-- Null property $\langle n_2(p), n_2(p) \rangle = 0$ on a marginally trapped surface. -/
theorem IsMarginallyTrappedOn.minkowski31Inner_conjugateNullNormal_self
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsMarginallyTrappedOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (conjugateNullNormal z p) (conjugateNullNormal z p) = 0 := by
  have hc := minkowski31Inner_meanCurvatureVec_normalProj_ne_zero hz hp
  have hH := (hz.2 p hp).2
  rw [conjugateNullNormal_def]
  set H := meanCurvatureVec z p
  set w := normalProj z p minkowski31TimeAxis
  set c := minkowski31Inner H w
  rw [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_add_right,
    minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    minkowski31Inner_smul_left, minkowski31Inner_smul_right, hH, minkowski31Inner_comm w H]
  change -c⁻¹ * (-c⁻¹ * minkowski31Inner w w) + -c⁻¹ * (minkowski31Inner w w / (2 * c ^ 2) * c) +
      (minkowski31Inner w w / (2 * c ^ 2) * (-c⁻¹ * c) +
        minkowski31Inner w w / (2 * c ^ 2) * (minkowski31Inner w w / (2 * c ^ 2) * 0)) = 0
  field_simp [hc]; ring

/-- Normalization $\langle H(p), n_2(p) \rangle = -1$ on a marginally trapped surface. -/
theorem IsMarginallyTrappedOn.minkowski31Inner_meanCurvatureVec_conjugateNullNormal
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsMarginallyTrappedOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (meanCurvatureVec z p) (conjugateNullNormal z p) = -1 := by
  have hc := minkowski31Inner_meanCurvatureVec_normalProj_ne_zero hz hp
  have hH := (hz.2 p hp).2
  rw [conjugateNullNormal_def]
  set H := meanCurvatureVec z p
  set w := normalProj z p minkowski31TimeAxis
  set c := minkowski31Inner H w
  rw [minkowski31Inner_add_right, minkowski31Inner_smul_right, minkowski31Inner_smul_right, hH]
  change -c⁻¹ * c + minkowski31Inner w w / (2 * c ^ 2) * 0 = -1
  field_simp [hc]; ring

/-- Smoothness of `conjugateNullNormal z` on `D` for a marginally trapped surface. -/
theorem IsMarginallyTrappedOn.contDiffOn_conjugateNullNormal
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsMarginallyTrappedOn z D) :
    ContDiffOn ℝ ∞ (conjugateNullNormal z) D := by
  have h1 := ContDiffOn.minkowski31Inner (contDiffOn_const (c := minkowski31TimeAxis))
    hz.1.contDiffOn_partialU
  have h2 := ContDiffOn.minkowski31Inner (contDiffOn_const (c := minkowski31TimeAxis))
    hz.1.contDiffOn_partialV
  have hΔ : ∀ p ∈ D, firstFundDisc z p ≠ 0 := fun p hp ↦ hz.1.firstFundDisc_ne_zero hp
  have hc1 := ((hz.1.contDiffOn_firstFundG.mul h1).sub (hz.1.contDiffOn_firstFundF.mul h2)).div
    hz.1.contDiffOn_firstFundDisc hΔ
  have hc2 := ((hz.1.contDiffOn_firstFundF.neg.mul h1).add (hz.1.contDiffOn_firstFundE.mul h2)).div
    hz.1.contDiffOn_firstFundDisc hΔ
  have hw : ContDiffOn ℝ ∞ (fun p ↦ normalProj z p minkowski31TimeAxis) D :=
    ((contDiffOn_const (c := minkowski31TimeAxis)).sub
      ((hc1.smul hz.1.contDiffOn_partialU).add (hc2.smul hz.1.contDiffOn_partialV))).congr
      fun p _ ↦ by simp [normalProj_apply, tangentProj_apply]
  have hH := hz.1.contDiffOn_meanCurvatureVec
  have hc : ContDiffOn ℝ ∞
      (fun p ↦ minkowski31Inner (meanCurvatureVec z p) (normalProj z p minkowski31TimeAxis)) D :=
    ContDiffOn.minkowski31Inner hH hw
  have hc_ne : ∀ p ∈ D,
      minkowski31Inner (meanCurvatureVec z p) (normalProj z p minkowski31TimeAxis) ≠ 0 :=
    fun p hp ↦ minkowski31Inner_meanCurvatureVec_normalProj_ne_zero hz hp
  have hww := ContDiffOn.minkowski31Inner hw hw
  have ha1 := (hc.inv hc_ne).neg.smul hw
  have ha2 := (hww.div ((contDiffOn_const (c := (2 : ℝ))).mul (hc.pow 2))
    (fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hc_ne p hp)))).smul hH
  exact (ha1.add ha2).congr fun _ _ ↦ rfl

/-- Normal basis expansion $w = -\langle w, n_2 \rangle H - \langle w, H \rangle n_2$ for every
normal vector $w \in N_p M^2$ on a marginally trapped surface. -/
theorem IsMarginallyTrappedOn.normalSubspace_eq_span_nullBasis
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsMarginallyTrappedOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) {w : Minkowski31} (hw : w ∈ normalSubspace z p) :
    w = (-minkowski31Inner w (conjugateNullNormal z p)) • meanCurvatureVec z p +
      (-minkowski31Inner w (meanCurvatureVec z p)) • conjugateNullNormal z p := by
  have hΔ := hz.1.firstFundDisc_ne_zero hp
  let n₁ := meanCurvatureVec z p
  let n₂ := conjugateNullNormal z p
  have hn₁_mem : n₁ ∈ normalSubspace z p := meanCurvatureVec_mem_normalSubspace hΔ
  have hn₂_mem : n₂ ∈ normalSubspace z p := conjugateNullNormal_mem_normalSubspace hΔ
  have hn₁₁ : minkowski31Inner n₁ n₁ = 0 := (hz.2 p hp).2
  have hn₂₂ : minkowski31Inner n₂ n₂ = 0 := hz.minkowski31Inner_conjugateNullNormal_self hp
  have hn₁₂ : minkowski31Inner n₁ n₂ = -1 :=
    hz.minkowski31Inner_meanCurvatureVec_conjugateNullNormal hp
  let r := w - ((-minkowski31Inner w n₂) • n₁ + (-minkowski31Inner w n₁) • n₂)
  have hr_mem : r ∈ normalSubspace z p :=
    Submodule.sub_mem _ hw (Submodule.add_mem _ (Submodule.smul_mem _ _ hn₁_mem)
      (Submodule.smul_mem _ _ hn₂_mem))
  have hr_n₁ : minkowski31Inner r n₁ = 0 := by
    dsimp only [r]
    rw [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hn₁₁, minkowski31Inner_comm n₂ n₁, hn₁₂]
    ring
  have hr_n₂ : minkowski31Inner r n₂ = 0 := by
    dsimp only [r]
    rw [minkowski31Inner_sub_left, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hn₁₂, hn₂₂]
    ring
  have hr_zero : r = 0 := by
    apply eq_zero_of_forall_minkowski31Inner
    intro v
    rw [← tangentProj_add_normalProj z p v, minkowski31Inner_add_right,
      minkowski31Inner_comm r (tangentProj z p v),
      minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p v) hr_mem,
      zero_add]
    have hli : LinearIndependent ℝ ![n₁, n₂] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      have h1 := congr_arg (minkowski31Inner · n₂) hc
      have h2 := congr_arg (minkowski31Inner · n₁) hc
      simp only [minkowski31Inner_add_left, minkowski31Inner_smul_left,
        minkowski31Inner_zero_left, Matrix.cons_val_zero, Matrix.cons_val_one, hn₁₁, hn₂₂, hn₁₂,
        minkowski31Inner_comm n₂ n₁] at h1 h2
      intro i; fin_cases i
      · change c 0 = 0; linarith
      · change c 1 = 0; linarith
    let S : Submodule ℝ (normalSubspace z p) :=
      Submodule.span ℝ (Set.range ![(⟨n₁, hn₁_mem⟩ : normalSubspace z p), ⟨n₂, hn₂_mem⟩])
    have hli' : LinearIndependent ℝ ![(⟨n₁, hn₁_mem⟩ : normalSubspace z p), ⟨n₂, hn₂_mem⟩] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' := congr_arg Subtype.val hc
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        ZeroMemClass.coe_zero] at hc'
      exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hc')
    have hrange : Set.range ![(⟨n₁, hn₁_mem⟩ : normalSubspace z p), ⟨n₂, hn₂_mem⟩] =
        {⟨n₁, hn₁_mem⟩, ⟨n₂, hn₂_mem⟩} := by ext x; simp [or_comm]
    have hfinS : Module.finrank ℝ S = 2 :=
      (finrank_span_eq_card hli').trans (Fintype.card_fin 2)
    have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq
      (hfinS.trans (hz.1.finrank_normalSubspace hp).symm)
    have hmem : (⟨normalProj z p v, normalProj_mem_normalSubspace hΔ v⟩ : normalSubspace z p) ∈
        Submodule.span ℝ {⟨n₁, hn₁_mem⟩, ⟨n₂, hn₂_mem⟩} := by
      rw [← hrange]; change _ ∈ S; rw [htop]; exact Submodule.mem_top
    rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
    have hv_eq : normalProj z p v = a • n₁ + b • n₂ := by
      simpa using (congr_arg Subtype.val hab).symm
    rw [hv_eq, minkowski31Inner_add_right, minkowski31Inner_smul_right,
      minkowski31Inner_smul_right, hr_n₁, hr_n₂]; ring
  exact sub_eq_zero.mp hr_zero

/-- Uniqueness of `conjugateNullNormal z p`: any normal vector $w \in N_p M^2$ satisfying
$\langle w, w \rangle = 0$ and $\langle H(p), w \rangle = -1$ equals `conjugateNullNormal z p`. -/
theorem IsMarginallyTrappedOn.eq_conjugateNullNormal_of_mem_normalSubspace
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hz : IsMarginallyTrappedOn z D)
    {p : ℝ × ℝ} (hp : p ∈ D) {w : Minkowski31} (hw : w ∈ normalSubspace z p)
    (hw_null : minkowski31Inner w w = 0)
    (hHw : minkowski31Inner (meanCurvatureVec z p) w = -1) :
    w = conjugateNullNormal z p := by
  have hexp := hz.normalSubspace_eq_span_nullBasis hp hw
  have hwH : minkowski31Inner w (meanCurvatureVec z p) = -1 := by
    rw [minkowski31Inner_comm, hHw]
  rw [hwH, neg_neg, one_smul] at hexp
  have hsq : minkowski31Inner w w = 2 * minkowski31Inner w (conjugateNullNormal z p) := by
    conv_lhs => rw [hexp]
    rw [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_add_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right, (hz.2 p hp).2,
      hz.minkowski31Inner_conjugateNullNormal_self hp,
      hz.minkowski31Inner_meanCurvatureVec_conjugateNullNormal hp,
      minkowski31Inner_comm (conjugateNullNormal z p) (meanCurvatureVec z p),
      hz.minkowski31Inner_meanCurvatureVec_conjugateNullNormal hp]
    ring
  have hwn2 : minkowski31Inner w (conjugateNullNormal z p) = 0 := by linarith
  rw [hwn2, neg_zero, zero_smul, zero_add] at hexp
  exact hexp

end ConjugateNullNormal

section CurvatureInvariants

/-- Parameter-independent Gauss curvature
$K(p) = (\langle \sigma_{11}, \sigma_{22} \rangle - \langle \sigma_{12}, \sigma_{12} \rangle) /
(E G - F^2)$ of a spacelike surface in flat $\mathbb{R}^4_1$. -/
noncomputable def gaussCurvature (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  (minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (secondFundForm z p (0, 1) (0, 1)) -
    minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (secondFundForm z p (1, 0) (0, 1))) /
    firstFundDisc z p

/-- Definitional unfolding of `gaussCurvature`. -/
theorem gaussCurvature_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    gaussCurvature z p =
      (minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (secondFundForm z p (0, 1) (0, 1)) -
        minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (secondFundForm z p (1, 0) (0, 1))) /
        firstFundDisc z p := rfl

/-- Parameter-independent curvature of the normal connection $\varkappa(p)$ on a marginally
trapped surface, defined via the Ricci equation in $\mathbb{R}^4_1$ against the positively
oriented tangent frame $(z_u, z_v) / \sqrt{E G - F^2}$ and null normal basis $(H, n_2)$. -/
noncomputable def normalCurvature (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  let H := meanCurvatureVec z p
  let n₂ := conjugateNullNormal z p
  (minkowski31Inner (shapeOpAt z p H (1, 0)) (shapeOpAt z p n₂ (0, 1)) -
    minkowski31Inner (shapeOpAt z p n₂ (1, 0)) (shapeOpAt z p H (0, 1))) /
    Real.sqrt (firstFundDisc z p)

/-- Definitional unfolding of `normalCurvature`. -/
theorem normalCurvature_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    normalCurvature z p =
      (minkowski31Inner (shapeOpAt z p (meanCurvatureVec z p) (1, 0))
          (shapeOpAt z p (conjugateNullNormal z p) (0, 1)) -
        minkowski31Inner (shapeOpAt z p (conjugateNullNormal z p) (1, 0))
          (shapeOpAt z p (meanCurvatureVec z p) (0, 1))) /
        Real.sqrt (firstFundDisc z p) := rfl

/-- Parameter-independent squared norm $\frac{1}{2} \mathrm{tr}(A_H^2)$ of the traceless shape
operator $A_H$, equal to $\mu^2$ in any principal frame. -/
noncomputable def shapeMeanSq (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  let H := meanCurvatureVec z p
  let h₁₁ := minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) H
  let h₁₂ := minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) H
  let h₂₂ := minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) H
  let E := firstFundE z p
  let F := firstFundF z p
  let G := firstFundG z p
  ((G * h₁₁ - F * h₁₂) ^ 2 + 2 * (G * h₁₂ - F * h₂₂) * (-F * h₁₁ + E * h₁₂) +
    (-F * h₁₂ + E * h₂₂) ^ 2) / (2 * firstFundDisc z p ^ 2)

/-- Definitional unfolding of `shapeMeanSq`. -/
theorem shapeMeanSq_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    shapeMeanSq z p =
      (let H := meanCurvatureVec z p
       let h₁₁ := minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) H
       let h₁₂ := minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) H
       let h₂₂ := minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) H
       ((firstFundG z p * h₁₁ - firstFundF z p * h₁₂) ^ 2 +
         2 * (firstFundG z p * h₁₂ - firstFundF z p * h₂₂) *
           (-firstFundF z p * h₁₁ + firstFundE z p * h₁₂) +
         (-firstFundF z p * h₁₂ + firstFundE z p * h₂₂) ^ 2) /
        (2 * firstFundDisc z p ^ 2)) := rfl

/-- A marginally trapped surface `z` on `D` is of general type if $A_H \neq 0$
(`shapeMeanSq z p ≠ 0`, so principal directions are uniquely determined and $\mu \neq 0$) and
$K(p)^2 + \varkappa(p)^2 \neq \mu(p)^2$ (`shapeMeanSq z p`) at every `p ∈ D`. -/
def IsGeneralTypeOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  IsMarginallyTrappedOn z D ∧
    ∀ p ∈ D, shapeMeanSq z p ≠ 0 ∧
      gaussCurvature z p ^ 2 + normalCurvature z p ^ 2 ≠ shapeMeanSq z p

/-- Definitional unfolding of `IsGeneralTypeOn`. -/
theorem isGeneralTypeOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    IsGeneralTypeOn z D =
      (IsMarginallyTrappedOn z D ∧
        ∀ p ∈ D, shapeMeanSq z p ≠ 0 ∧
          gaussCurvature z p ^ 2 + normalCurvature z p ^ 2 ≠ shapeMeanSq z p) := rfl

@[simp, grind =] theorem isGeneralTypeOn_iff {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} :
    IsGeneralTypeOn z D ↔
      IsMarginallyTrappedOn z D ∧
        ∀ p ∈ D, shapeMeanSq z p ≠ 0 ∧
          gaussCurvature z p ^ 2 + normalCurvature z p ^ 2 ≠ shapeMeanSq z p := Iff.rfl

end CurvatureInvariants

section PrincipalFrame

/-- Normalized first tangent frame vector $x = z_u / \sqrt{E}$. -/
noncomputable def geomX (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  (Real.sqrt (firstFundE z p))⁻¹ • partialU z p
/-- Normalized second tangent frame vector $y = z_v / \sqrt{G}$. -/
noncomputable def geomY (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  (Real.sqrt (firstFundG z p))⁻¹ • partialV z p
/-- First null normal frame vector $n_1 = H$. -/
noncomputable def geomN1 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  meanCurvatureVec z p
/-- Second null normal frame vector $n_2 = \mathrm{conjugateNullNormal}\,z$. -/
noncomputable def geomN2 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  conjugateNullNormal z p

/-- Definitional unfolding of `geomX`. -/
theorem geomX_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomX z p = (Real.sqrt (firstFundE z p))⁻¹ • partialU z p := rfl
/-- Definitional unfolding of `geomY`. -/
theorem geomY_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomY z p = (Real.sqrt (firstFundG z p))⁻¹ • partialV z p := rfl
/-- Definitional unfolding of `geomN1`. -/
theorem geomN1_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomN1 z p = meanCurvatureVec z p := rfl
/-- Definitional unfolding of `geomN2`. -/
theorem geomN2_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomN2 z p = conjugateNullNormal z p := rfl

/-- Directional derivative $\nabla'_x W = \frac{1}{\sqrt{E}} W_u$ along `geomX`. -/
noncomputable def derivAlongX (z W : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  (Real.sqrt (firstFundE z p))⁻¹ • partialU W p
/-- Directional derivative $\nabla'_y W = \frac{1}{\sqrt{G}} W_v$ along `geomY`. -/
noncomputable def derivAlongY (z W : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 :=
  (Real.sqrt (firstFundG z p))⁻¹ • partialV W p

/-- Definitional unfolding of `derivAlongX`. -/
theorem derivAlongX_def (z W : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    derivAlongX z W p = (Real.sqrt (firstFundE z p))⁻¹ • partialU W p := rfl
/-- Definitional unfolding of `derivAlongY`. -/
theorem derivAlongY_def (z W : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    derivAlongY z W p = (Real.sqrt (firstFundG z p))⁻¹ • partialV W p := rfl

/-- Coordinates `(u, v)` on `D` are principal parameters of a marginally trapped surface `z`
(with non-degenerate shape operator $A_H \neq 0$) if `z` is marginally trapped on `D`, the
coordinate lines are orthogonal (`F = 0`), $z_u, z_v$ are null-principal directions of $A_H$
($\langle \sigma_{11}, H \rangle = 0$ and $\langle \sigma_{22}, H \rangle = 0$), and
$\langle \sigma_{12}, H \rangle \neq 0$ ($\mu \neq 0$). -/
def IsPrincipalParamOn (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) : Prop :=
  IsMarginallyTrappedOn z D ∧
    ∀ p ∈ D, firstFundF z p = 0 ∧
      minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) = 0 ∧
      minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p) = 0 ∧
      minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) ≠ 0

/-- Definitional unfolding of `IsPrincipalParamOn`. -/
theorem isPrincipalParamOn_def (z : ℝ × ℝ → Minkowski31) (D : Set (ℝ × ℝ)) :
    IsPrincipalParamOn z D =
      (IsMarginallyTrappedOn z D ∧
        ∀ p ∈ D, firstFundF z p = 0 ∧
          minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) = 0 ∧
          minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p) = 0 ∧
          minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) ≠ 0) := rfl

@[simp, grind =] theorem isPrincipalParamOn_iff {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} :
    IsPrincipalParamOn z D ↔
      IsMarginallyTrappedOn z D ∧
        ∀ p ∈ D, firstFundF z p = 0 ∧
          minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) = 0 ∧
          minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p) = 0 ∧
          minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) ≠ 0 := Iff.rfl

/-- Underlying `IsMarginallyTrappedOn` of `IsPrincipalParamOn`. -/
theorem IsPrincipalParamOn.isMarginallyTrappedOn {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) : IsMarginallyTrappedOn z D := hz.1
/-- Underlying `IsSpacelikeSurfaceOn` of `IsPrincipalParamOn`. -/
theorem IsPrincipalParamOn.isSpacelikeSurfaceOn {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) : IsSpacelikeSurfaceOn z D := hz.1.1
/-- Orthogonality `firstFundF z p = 0` under principal parameters. -/
theorem IsPrincipalParamOn.firstFundF_eq_zero {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : firstFundF z p = 0 :=
  (hz.2 p hp).1
/-- Discriminant formula `firstFundDisc z p = E * G` under principal parameters. -/
theorem IsPrincipalParamOn.firstFundDisc_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    firstFundDisc z p = firstFundE z p * firstFundG z p := by
  rw [firstFundDisc_def, hz.firstFundF_eq_zero hp]; ring
/-- Restriction of `IsPrincipalParamOn` to an open subset `D' ⊆ D`. -/
theorem IsPrincipalParamOn.mono {z : ℝ × ℝ → Minkowski31} {D D' : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsPrincipalParamOn z D' :=
  ⟨⟨hz.1.1.mono hD' hsub, fun p hp ↦ hz.1.2 p (hsub hp)⟩, fun p hp ↦ hz.2 p (hsub hp)⟩

/-- Geometric function $\nu = -1 - \langle \nabla'_x x, n_2 \rangle$. -/
noncomputable def geomNu (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  -1 - minkowski31Inner (derivAlongX z (geomX z) p) (geomN2 z p)
/-- Geometric function $\lambda = -\langle \nabla'_x y, n_2 \rangle$. -/
noncomputable def geomLambda (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  -minkowski31Inner (derivAlongX z (geomY z) p) (geomN2 z p)
/-- Geometric function $\mu = -\langle \nabla'_x y, n_1 \rangle$. -/
noncomputable def geomMu (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  -minkowski31Inner (derivAlongX z (geomY z) p) (geomN1 z p)
/-- Geometric function $\gamma_1 = \langle \nabla'_x x, y \rangle$. -/
noncomputable def geomGamma1 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  minkowski31Inner (derivAlongX z (geomX z) p) (geomY z p)
/-- Geometric function $\gamma_2 = \langle \nabla'_y y, x \rangle$. -/
noncomputable def geomGamma2 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  minkowski31Inner (derivAlongY z (geomY z) p) (geomX z p)
/-- Geometric function $\beta_1 = -\langle \nabla'_x n_1, n_2 \rangle$. -/
noncomputable def geomBeta1 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  -minkowski31Inner (derivAlongX z (geomN1 z) p) (geomN2 z p)
/-- Geometric function $\beta_2 = -\langle \nabla'_y n_1, n_2 \rangle$. -/
noncomputable def geomBeta2 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ :=
  -minkowski31Inner (derivAlongY z (geomN1 z) p) (geomN2 z p)

/-- Definitional unfolding of `geomNu`. -/
theorem geomNu_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomNu z p = -1 - minkowski31Inner (derivAlongX z (geomX z) p) (geomN2 z p) := rfl
/-- Definitional unfolding of `geomLambda`. -/
theorem geomLambda_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomLambda z p = -minkowski31Inner (derivAlongX z (geomY z) p) (geomN2 z p) := rfl
/-- Definitional unfolding of `geomMu`. -/
theorem geomMu_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomMu z p = -minkowski31Inner (derivAlongX z (geomY z) p) (geomN1 z p) := rfl
/-- Definitional unfolding of `geomGamma1`. -/
theorem geomGamma1_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomGamma1 z p = minkowski31Inner (derivAlongX z (geomX z) p) (geomY z p) := rfl
/-- Definitional unfolding of `geomGamma2`. -/
theorem geomGamma2_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomGamma2 z p = minkowski31Inner (derivAlongY z (geomY z) p) (geomX z p) := rfl
/-- Definitional unfolding of `geomBeta1`. -/
theorem geomBeta1_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomBeta1 z p = -minkowski31Inner (derivAlongX z (geomN1 z) p) (geomN2 z p) := rfl
/-- Definitional unfolding of `geomBeta2`. -/
theorem geomBeta2_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    geomBeta2 z p = -minkowski31Inner (derivAlongY z (geomN1 z) p) (geomN2 z p) := rfl

/-- Smoothness of `geomX z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (geomX z) D :=
  ((hz.contDiffOn_firstFundE.sqrt fun _ hp ↦ hz.firstFundE_ne_zero hp).inv
    fun _ hp ↦ (Real.sqrt_pos.mpr (hz.firstFundE_pos hp)).ne').smul hz.contDiffOn_partialU
/-- Smoothness of `geomY z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (geomY z) D :=
  ((hz.contDiffOn_firstFundG.sqrt fun _ hp ↦ hz.firstFundG_ne_zero hp).inv
    fun _ hp ↦ (Real.sqrt_pos.mpr (hz.firstFundG_pos hp)).ne').smul hz.contDiffOn_partialV
/-- Smoothness of `geomN1 z` on `D`. -/
theorem IsSpacelikeSurfaceOn.contDiffOn_geomN1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (geomN1 z) D :=
  hz.contDiffOn_meanCurvatureVec
/-- Smoothness of `geomN2 z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomN2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomN2 z) D :=
  hz.contDiffOn_conjugateNullNormal

private lemma contDiffOn_derivAlongX {z W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hW : ContDiffOn ℝ ∞ W D) :
    ContDiffOn ℝ ∞ (derivAlongX z W) D :=
  ((hz.contDiffOn_firstFundE.sqrt fun _ hp ↦ hz.firstFundE_ne_zero hp).inv
    fun _ hp ↦ (Real.sqrt_pos.mpr (hz.firstFundE_pos hp)).ne').smul
    (ContDiffOn.partialU hW hz.isOpen)

private lemma contDiffOn_derivAlongY {z W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hW : ContDiffOn ℝ ∞ W D) :
    ContDiffOn ℝ ∞ (derivAlongY z W) D :=
  ((hz.contDiffOn_firstFundG.sqrt fun _ hp ↦ hz.firstFundG_ne_zero hp).inv
    fun _ hp ↦ (Real.sqrt_pos.mpr (hz.firstFundG_pos hp)).ne').smul
    (ContDiffOn.partialV hW hz.isOpen)

/-- Smoothness of `geomNu z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomNu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomNu z) D :=
  (contDiffOn_const (c := (-1 : ℝ))).sub
    (ContDiffOn.minkowski31Inner (contDiffOn_derivAlongX hz.1 hz.1.contDiffOn_geomX)
      hz.contDiffOn_geomN2)
/-- Smoothness of `geomLambda z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomLambda {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomLambda z) D :=
  (ContDiffOn.minkowski31Inner (contDiffOn_derivAlongX hz.1 hz.1.contDiffOn_geomY)
    hz.contDiffOn_geomN2).neg
/-- Smoothness of `geomMu z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomMu {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomMu z) D :=
  (ContDiffOn.minkowski31Inner (contDiffOn_derivAlongX hz.1 hz.1.contDiffOn_geomY)
    hz.1.contDiffOn_geomN1).neg
/-- Smoothness of `geomGamma1 z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomGamma1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomGamma1 z) D :=
  ContDiffOn.minkowski31Inner (contDiffOn_derivAlongX hz.1 hz.1.contDiffOn_geomX)
    hz.1.contDiffOn_geomY
/-- Smoothness of `geomGamma2 z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomGamma2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomGamma2 z) D :=
  ContDiffOn.minkowski31Inner (contDiffOn_derivAlongY hz.1 hz.1.contDiffOn_geomY)
    hz.1.contDiffOn_geomX
/-- Smoothness of `geomBeta1 z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomBeta1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomBeta1 z) D :=
  (ContDiffOn.minkowski31Inner (contDiffOn_derivAlongX hz.1 hz.1.contDiffOn_geomN1)
    hz.contDiffOn_geomN2).neg
/-- Smoothness of `geomBeta2 z` on `D`. -/
theorem IsMarginallyTrappedOn.contDiffOn_geomBeta2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) : ContDiffOn ℝ ∞ (geomBeta2 z) D :=
  (ContDiffOn.minkowski31Inner (contDiffOn_derivAlongY hz.1 hz.1.contDiffOn_geomN1)
    hz.contDiffOn_geomN2).neg

/-- Gram table of the pseudo-orthonormal moving frame `{geomX, geomY, geomN1, geomN2}` under
principal parameters. -/
theorem IsPrincipalParamOn.frame_gram {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (geomX z p) (geomX z p) = 1 ∧
    minkowski31Inner (geomY z p) (geomY z p) = 1 ∧
    minkowski31Inner (geomX z p) (geomY z p) = 0 ∧
    minkowski31Inner (geomN1 z p) (geomN1 z p) = 0 ∧
    minkowski31Inner (geomN2 z p) (geomN2 z p) = 0 ∧
    minkowski31Inner (geomN1 z p) (geomN2 z p) = -1 ∧
    minkowski31Inner (geomX z p) (geomN1 z p) = 0 ∧
    minkowski31Inner (geomX z p) (geomN2 z p) = 0 ∧
    minkowski31Inner (geomY z p) (geomN1 z p) = 0 ∧
    minkowski31Inner (geomY z p) (geomN2 z p) = 0 := by
  have hE := hz.isSpacelikeSurfaceOn.firstFundE_pos hp
  have hG := hz.isSpacelikeSurfaceOn.firstFundG_pos hp
  have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
  have hx_mem : geomX z p ∈ tangentSubspace z p := by
    simpa [geomX_def, tangentEmbed_def] using
      tangentEmbed_mem_tangentSubspace z p ((Real.sqrt (firstFundE z p))⁻¹, 0)
  have hy_mem : geomY z p ∈ tangentSubspace z p := by
    simpa [geomY_def, tangentEmbed_def] using
      tangentEmbed_mem_tangentSubspace z p (0, (Real.sqrt (firstFundG z p))⁻¹)
  have hn1_mem : geomN1 z p ∈ normalSubspace z p := meanCurvatureVec_mem_normalSubspace hΔ
  have hn2_mem : geomN2 z p ∈ normalSubspace z p := conjugateNullNormal_mem_normalSubspace hΔ
  refine ⟨?_, ?_, ?_, (hz.1.2 p hp).2, hz.1.minkowski31Inner_conjugateNullNormal_self hp,
    hz.1.minkowski31Inner_meanCurvatureVec_conjugateNullNormal hp,
    minkowski31Inner_tangent_normal_eq_zero hx_mem hn1_mem,
    minkowski31Inner_tangent_normal_eq_zero hx_mem hn2_mem,
    minkowski31Inner_tangent_normal_eq_zero hy_mem hn1_mem,
    minkowski31Inner_tangent_normal_eq_zero hy_mem hn2_mem⟩
  · rw [geomX_def, minkowski31Inner_smul_left, minkowski31Inner_smul_right, ← firstFundE_def,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne']
  · rw [geomY_def, minkowski31Inner_smul_left, minkowski31Inner_smul_right, ← firstFundG_def,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hG.le, inv_mul_cancel₀ hG.ne']
  · rw [geomX_def, geomY_def, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      ← firstFundF_def, hz.firstFundF_eq_zero hp, mul_zero, mul_zero]

private lemma minkowski31Inner_normalProj_geomN1 {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (w : Minkowski31) :
    minkowski31Inner (normalProj z p w) (geomN1 z p) = minkowski31Inner w (geomN1 z p) := by
  rw [normalProj_apply, minkowski31Inner_sub_left, geomN1_def,
    minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p w)
      (meanCurvatureVec_mem_normalSubspace hΔ), sub_zero]

private lemma minkowski31Inner_normalProj_geomN2 {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ}
    (hΔ : firstFundDisc z p ≠ 0) (w : Minkowski31) :
    minkowski31Inner (normalProj z p w) (geomN2 z p) = minkowski31Inner w (geomN2 z p) := by
  rw [normalProj_apply, minkowski31Inner_sub_left, geomN2_def,
    minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p w)
      (conjugateNullNormal_mem_normalSubspace hΔ), sub_zero]

/-- Pseudo-orthonormal expansion of any ambient vector $w \in \mathbb{R}^4_1$ in `{geomX, geomY,
geomN1, geomN2}`. -/
theorem IsPrincipalParamOn.expand_in_frame {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) (w : Minkowski31) :
    w = minkowski31Inner w (geomX z p) • geomX z p +
      minkowski31Inner w (geomY z p) • geomY z p +
      (-minkowski31Inner w (geomN2 z p)) • geomN1 z p +
      (-minkowski31Inner w (geomN1 z p)) • geomN2 z p := by
  have hE := hz.isSpacelikeSurfaceOn.firstFundE_pos hp
  have hG := hz.isSpacelikeSurfaceOn.firstFundG_pos hp
  have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
  have ht : tangentProj z p w =
      minkowski31Inner w (geomX z p) • geomX z p +
        minkowski31Inner w (geomY z p) • geomY z p := by
    rw [tangentProj_apply, hz.firstFundDisc_eq hp, hz.firstFundF_eq_zero hp,
      geomX_def, geomY_def, minkowski31Inner_smul_right, minkowski31Inner_smul_right]
    have hE_sq := Real.mul_self_sqrt hE.le
    have hG_sq := Real.mul_self_sqrt hG.le
    have hEs_ne := (Real.sqrt_pos.mpr hE).ne'
    have hGs_ne := (Real.sqrt_pos.mpr hG).ne'
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc1 : (firstFundG z p * minkowski31Inner w (partialU z p) -
        0 * minkowski31Inner w (partialV z p)) / (firstFundE z p * firstFundG z p) =
        (Real.sqrt (firstFundE z p))⁻¹ * minkowski31Inner w (partialU z p) *
          (Real.sqrt (firstFundE z p))⁻¹ := by
      field_simp [hE.ne', hG.ne', hEs_ne]; rw [sq, hE_sq]; ring
    have hc2 : (-0 * minkowski31Inner w (partialU z p) +
        firstFundE z p * minkowski31Inner w (partialV z p)) /
        (firstFundE z p * firstFundG z p) =
        (Real.sqrt (firstFundG z p))⁻¹ * minkowski31Inner w (partialV z p) *
          (Real.sqrt (firstFundG z p))⁻¹ := by
      field_simp [hE.ne', hG.ne', hGs_ne]; rw [sq, hG_sq]; ring
    rw [hc1, hc2]; ring
  have hn := hz.1.normalSubspace_eq_span_nullBasis hp (normalProj_mem_normalSubspace hΔ w)
  conv_lhs => rw [← tangentProj_add_normalProj z p w]
  rw [ht, hn, ← geomN1_def, ← geomN2_def, minkowski31Inner_normalProj_geomN1 hΔ w,
    minkowski31Inner_normalProj_geomN2 hΔ w]
  abel

private lemma derivAlongX_eq_ambientDeriv (z W : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    derivAlongX z W p = ambientDeriv W p ((Real.sqrt (firstFundE z p))⁻¹, 0) := by
  simp [derivAlongX_def, ambientDeriv_def]

private lemma derivAlongY_eq_ambientDeriv (z W : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    derivAlongY z W p = ambientDeriv W p (0, (Real.sqrt (firstFundG z p))⁻¹) := by
  simp [derivAlongY_def, ambientDeriv_def]

private lemma normalProj_derivAlongX_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalProj z p (derivAlongX z (geomX z) p) =
      (firstFundE z p)⁻¹ • secondFundForm z p (1, 0) (1, 0) := by
  have hE := hz.firstFundE_pos hp
  have hY : ContDiffOn ℝ ∞ (fun q ↦ ((Real.sqrt (firstFundE z q))⁻¹, (0 : ℝ))) D :=
    ((hz.contDiffOn_firstFundE.sqrt fun _ hq ↦ hz.firstFundE_ne_zero hq).inv
      fun _ hq ↦ (Real.sqrt_pos.mpr (hz.firstFundE_pos hq)).ne').prodMk contDiffOn_const
  have h1 := normalProj_ambientDeriv_tangentEmbed hz hY hp ((Real.sqrt (firstFundE z p))⁻¹, 0)
  have hfun : (fun q ↦ tangentEmbed z q ((Real.sqrt (firstFundE z q))⁻¹, 0)) = geomX z := by
    ext q i; simp [tangentEmbed_def, geomX_def]
  rw [hfun, ← derivAlongX_eq_ambientDeriv] at h1
  rw [h1, secondFundForm_expand]
  simp only [mul_zero, zero_mul, add_zero, zero_smul]
  rw [← sq, inv_pow, Real.sq_sqrt hE.le]

private lemma normalProj_derivAlongX_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalProj z p (derivAlongX z (geomY z) p) =
      (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p))⁻¹ •
        secondFundForm z p (1, 0) (0, 1) := by
  have hY : ContDiffOn ℝ ∞ (fun q ↦ ((0 : ℝ), (Real.sqrt (firstFundG z q))⁻¹)) D :=
    contDiffOn_const.prodMk
      ((hz.contDiffOn_firstFundG.sqrt fun _ hq ↦ hz.firstFundG_ne_zero hq).inv
        fun _ hq ↦ (Real.sqrt_pos.mpr (hz.firstFundG_pos hq)).ne')
  have h1 := normalProj_ambientDeriv_tangentEmbed hz hY hp ((Real.sqrt (firstFundE z p))⁻¹, 0)
  have hfun : (fun q ↦ tangentEmbed z q (0, (Real.sqrt (firstFundG z q))⁻¹)) = geomY z := by
    ext q i; simp [tangentEmbed_def, geomY_def]
  rw [hfun, ← derivAlongX_eq_ambientDeriv] at h1
  rw [h1, secondFundForm_expand]
  simp [mul_inv_rev, mul_comm]

private lemma normalProj_derivAlongY_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalProj z p (derivAlongY z (geomX z) p) =
      (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p))⁻¹ •
        secondFundForm z p (1, 0) (0, 1) := by
  have hY : ContDiffOn ℝ ∞ (fun q ↦ ((Real.sqrt (firstFundE z q))⁻¹, (0 : ℝ))) D :=
    ((hz.contDiffOn_firstFundE.sqrt fun _ hq ↦ hz.firstFundE_ne_zero hq).inv
      fun _ hq ↦ (Real.sqrt_pos.mpr (hz.firstFundE_pos hq)).ne').prodMk contDiffOn_const
  have h1 := normalProj_ambientDeriv_tangentEmbed hz hY hp (0, (Real.sqrt (firstFundG z p))⁻¹)
  have hfun : (fun q ↦ tangentEmbed z q ((Real.sqrt (firstFundE z q))⁻¹, 0)) = geomX z := by
    ext q i; simp [tangentEmbed_def, geomX_def]
  rw [hfun, ← derivAlongY_eq_ambientDeriv] at h1
  rw [h1, secondFundForm_expand]
  simp [mul_inv_rev, mul_comm]

private lemma normalProj_derivAlongY_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalProj z p (derivAlongY z (geomY z) p) =
      (firstFundG z p)⁻¹ • secondFundForm z p (0, 1) (0, 1) := by
  have hG := hz.firstFundG_pos hp
  have hY : ContDiffOn ℝ ∞ (fun q ↦ ((0 : ℝ), (Real.sqrt (firstFundG z q))⁻¹)) D :=
    contDiffOn_const.prodMk
      ((hz.contDiffOn_firstFundG.sqrt fun _ hq ↦ hz.firstFundG_ne_zero hq).inv
        fun _ hq ↦ (Real.sqrt_pos.mpr (hz.firstFundG_pos hq)).ne')
  have h1 := normalProj_ambientDeriv_tangentEmbed hz hY hp (0, (Real.sqrt (firstFundG z p))⁻¹)
  have hfun : (fun q ↦ tangentEmbed z q (0, (Real.sqrt (firstFundG z q))⁻¹)) = geomY z := by
    ext q i; simp [tangentEmbed_def, geomY_def]
  rw [hfun, ← derivAlongY_eq_ambientDeriv] at h1
  rw [h1, secondFundForm_expand]
  simp only [mul_zero, zero_mul, zero_add, zero_smul]
  rw [← sq, inv_pow, Real.sq_sqrt hG.le]

private lemma minkowski31Inner_derivAlongX_self_eq_zero {z W : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) (hW : ContDiffOn ℝ ∞ W D)
    {c : ℝ} (hc : ∀ q ∈ D, minkowski31Inner (W q) (W q) = c) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (derivAlongX z W p) (W p) = 0 := by
  have hd := differentiableAt_sliceU_of_contDiffOn hW hz.isOpen hp
  have heq : (fun q ↦ minkowski31Inner (W q) (W q)) =ᶠ[𝓝 p] fun _ ↦ c := by
    filter_upwards [hz.isOpen.mem_nhds hp] with q hq using hc q hq
  have h0 : 2 * minkowski31Inner (partialU W p) (W p) = 0 := by
    have h1 := partialU_minkowski31Inner hd hd
    rw [EventuallyEq.partialU_eq heq, partialU_const, minkowski31Inner_comm (W p) _] at h1
    linarith
  rw [derivAlongX_def, minkowski31Inner_smul_left, (mul_eq_zero.mp h0).resolve_left two_ne_zero,
    mul_zero]

private lemma minkowski31Inner_derivAlongY_self_eq_zero {z W : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) (hW : ContDiffOn ℝ ∞ W D)
    {c : ℝ} (hc : ∀ q ∈ D, minkowski31Inner (W q) (W q) = c) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (derivAlongY z W p) (W p) = 0 := by
  have hd := differentiableAt_sliceV_of_contDiffOn hW hz.isOpen hp
  have heq : (fun q ↦ minkowski31Inner (W q) (W q)) =ᶠ[𝓝 p] fun _ ↦ c := by
    filter_upwards [hz.isOpen.mem_nhds hp] with q hq using hc q hq
  have h0 : 2 * minkowski31Inner (partialV W p) (W p) = 0 := by
    have h1 := partialV_minkowski31Inner hd hd
    rw [EventuallyEq.partialV_eq heq, partialV_const, minkowski31Inner_comm (W p) _] at h1
    linarith
  rw [derivAlongY_def, minkowski31Inner_smul_left, (mul_eq_zero.mp h0).resolve_left two_ne_zero,
    mul_zero]

private lemma minkowski31Inner_derivAlongX_pair_add {z W₁ W₂ : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) (hW₁ : ContDiffOn ℝ ∞ W₁ D)
    (hW₂ : ContDiffOn ℝ ∞ W₂ D) {c : ℝ} (hc : ∀ q ∈ D, minkowski31Inner (W₁ q) (W₂ q) = c)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (derivAlongX z W₁ p) (W₂ p) +
      minkowski31Inner (W₁ p) (derivAlongX z W₂ p) = 0 := by
  have hd₁ := differentiableAt_sliceU_of_contDiffOn hW₁ hz.isOpen hp
  have hd₂ := differentiableAt_sliceU_of_contDiffOn hW₂ hz.isOpen hp
  have heq : (fun q ↦ minkowski31Inner (W₁ q) (W₂ q)) =ᶠ[𝓝 p] fun _ ↦ c := by
    filter_upwards [hz.isOpen.mem_nhds hp] with q hq using hc q hq
  have h0 := partialU_minkowski31Inner hd₁ hd₂
  rw [EventuallyEq.partialU_eq heq, partialU_const] at h0
  rw [derivAlongX_def, derivAlongX_def, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    ← mul_add, ← h0, mul_zero]

private lemma minkowski31Inner_derivAlongY_pair_add {z W₁ W₂ : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D) (hW₁ : ContDiffOn ℝ ∞ W₁ D)
    (hW₂ : ContDiffOn ℝ ∞ W₂ D) {c : ℝ} (hc : ∀ q ∈ D, minkowski31Inner (W₁ q) (W₂ q) = c)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (derivAlongY z W₁ p) (W₂ p) +
      minkowski31Inner (W₁ p) (derivAlongY z W₂ p) = 0 := by
  have hd₁ := differentiableAt_sliceV_of_contDiffOn hW₁ hz.isOpen hp
  have hd₂ := differentiableAt_sliceV_of_contDiffOn hW₂ hz.isOpen hp
  have heq : (fun q ↦ minkowski31Inner (W₁ q) (W₂ q)) =ᶠ[𝓝 p] fun _ ↦ c := by
    filter_upwards [hz.isOpen.mem_nhds hp] with q hq using hc q hq
  have h0 := partialV_minkowski31Inner hd₁ hd₂
  rw [EventuallyEq.partialV_eq heq, partialV_const] at h0
  rw [derivAlongY_def, derivAlongY_def, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    ← mul_add, ← h0, mul_zero]

/-- Formula $\mu = -\frac{\langle \sigma_{12}, H \rangle}{\sqrt{E}\sqrt{G}}$ in principal
parameters. -/
theorem IsPrincipalParamOn.geomMu_eq_secondFundForm_inner {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    geomMu z p =
      -minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) /
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) := by
  have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
  have hn := normalProj_derivAlongX_geomY hz.isSpacelikeSurfaceOn hp
  rw [geomMu_def]
  have h1 : minkowski31Inner (derivAlongX z (geomY z) p) (geomN1 z p) =
      minkowski31Inner (normalProj z p (derivAlongX z (geomY z) p)) (geomN1 z p) :=
    (minkowski31Inner_normalProj_geomN1 hΔ _).symm
  rw [h1, hn, geomN1_def, minkowski31Inner_smul_left]
  ring

/-- Nonvanishing $\mu(p) \neq 0$ at every point under principal parameters. -/
theorem IsPrincipalParamOn.geomMu_ne_zero {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) : geomMu z p ≠ 0 := by
  rw [hz.geomMu_eq_secondFundForm_inner hp]
  exact div_ne_zero (neg_ne_zero.mpr (hz.2 p hp).2.2.2)
    (mul_ne_zero (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundE_pos hp)).ne'
      (Real.sqrt_pos.mpr (hz.isSpacelikeSurfaceOn.firstFundG_pos hp)).ne')

/-- First Frenet equation $\nabla'_x x = \gamma_1 y + (1 + \nu) n_1$. -/
theorem IsPrincipalParamOn.derivAlongX_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (geomX z) p =
      geomGamma1 z p • geomY z p + (1 + geomNu z p) • geomN1 z p := by
  have hxx : minkowski31Inner (derivAlongX z (geomX z) p) (geomX z p) = 0 :=
    minkowski31Inner_derivAlongX_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.isSpacelikeSurfaceOn.contDiffOn_geomX (fun q hq ↦ (hz.frame_gram hq).1) hp
  have hxn1 : minkowski31Inner (derivAlongX z (geomX z) p) (geomN1 z p) = 0 := by
    have hn := normalProj_derivAlongX_geomX hz.isSpacelikeSurfaceOn hp
    have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
    calc minkowski31Inner (derivAlongX z (geomX z) p) (geomN1 z p)
      _ = minkowski31Inner (normalProj z p (derivAlongX z (geomX z) p)) (geomN1 z p) :=
            (minkowski31Inner_normalProj_geomN1 hΔ _).symm
      _ = (firstFundE z p)⁻¹ *
            minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) := by
            rw [hn, geomN1_def, minkowski31Inner_smul_left]
      _ = 0 := by rw [(hz.2 p hp).2.1, mul_zero]
  have hexp := hz.expand_in_frame hp (derivAlongX z (geomX z) p)
  rw [hxx, zero_smul, zero_add, ← geomGamma1_def, hxn1, neg_zero, zero_smul, add_zero] at hexp
  have hnu : -minkowski31Inner (derivAlongX z (geomX z) p) (geomN2 z p) = 1 + geomNu z p := by
    rw [geomNu_def]; ring
  rw [hnu] at hexp
  exact hexp

/-- Second Frenet equation $\nabla'_x y = -\gamma_1 x + \lambda n_1 + \mu n_2$. -/
theorem IsPrincipalParamOn.derivAlongX_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (geomY z) p =
      (-geomGamma1 z p) • geomX z p + geomLambda z p • geomN1 z p + geomMu z p • geomN2 z p := by
  have hyy : minkowski31Inner (derivAlongX z (geomY z) p) (geomY z p) = 0 :=
    minkowski31Inner_derivAlongX_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.isSpacelikeSurfaceOn.contDiffOn_geomY (fun q hq ↦ (hz.frame_gram hq).2.1) hp
  have hxy := minkowski31Inner_derivAlongX_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomX hz.isSpacelikeSurfaceOn.contDiffOn_geomY
    (fun q hq ↦ (hz.frame_gram hq).2.2.1) hp
  have hyx : minkowski31Inner (derivAlongX z (geomY z) p) (geomX z p) = -geomGamma1 z p := by
    rw [minkowski31Inner_comm, geomGamma1_def]; linarith
  have hexp := hz.expand_in_frame hp (derivAlongX z (geomY z) p)
  rw [hyx, hyy, zero_smul, add_zero, ← geomLambda_def, ← geomMu_def] at hexp
  exact hexp

/-- Third Frenet equation $\nabla'_y x = -\gamma_2 y + \lambda n_1 + \mu n_2$. -/
theorem IsPrincipalParamOn.derivAlongY_geomX {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongY z (geomX z) p =
      (-geomGamma2 z p) • geomY z p + geomLambda z p • geomN1 z p + geomMu z p • geomN2 z p := by
  have hxx : minkowski31Inner (derivAlongY z (geomX z) p) (geomX z p) = 0 :=
    minkowski31Inner_derivAlongY_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.isSpacelikeSurfaceOn.contDiffOn_geomX (fun q hq ↦ (hz.frame_gram hq).1) hp
  have hxy := minkowski31Inner_derivAlongY_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomX hz.isSpacelikeSurfaceOn.contDiffOn_geomY
    (fun q hq ↦ (hz.frame_gram hq).2.2.1) hp
  have hxy' : minkowski31Inner (derivAlongY z (geomX z) p) (geomY z p) = -geomGamma2 z p := by
    rw [geomGamma2_def, minkowski31Inner_comm (derivAlongY z (geomY z) p)]; linarith
  have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
  have hnorm : normalProj z p (derivAlongY z (geomX z) p) =
      normalProj z p (derivAlongX z (geomY z) p) := by
    rw [normalProj_derivAlongY_geomX hz.isSpacelikeSurfaceOn hp,
      normalProj_derivAlongX_geomY hz.isSpacelikeSurfaceOn hp]
  have hn1 : -minkowski31Inner (derivAlongY z (geomX z) p) (geomN1 z p) = geomMu z p := by
    rw [geomMu_def]; congr 1
    rw [← minkowski31Inner_normalProj_geomN1 hΔ, hnorm, minkowski31Inner_normalProj_geomN1 hΔ]
  have hn2 : -minkowski31Inner (derivAlongY z (geomX z) p) (geomN2 z p) = geomLambda z p := by
    rw [geomLambda_def]; congr 1
    rw [← minkowski31Inner_normalProj_geomN2 hΔ, hnorm, minkowski31Inner_normalProj_geomN2 hΔ]
  have hexp := hz.expand_in_frame hp (derivAlongY z (geomX z) p)
  rw [hxx, zero_smul, zero_add, hxy', hn2, hn1] at hexp
  exact hexp

/-- Fourth Frenet equation $\nabla'_y y = \gamma_2 x + (1 - \nu) n_1$. -/
theorem IsPrincipalParamOn.derivAlongY_geomY {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongY z (geomY z) p =
      geomGamma2 z p • geomX z p + (1 - geomNu z p) • geomN1 z p := by
  have hyy : minkowski31Inner (derivAlongY z (geomY z) p) (geomY z p) = 0 :=
    minkowski31Inner_derivAlongY_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.isSpacelikeSurfaceOn.contDiffOn_geomY (fun q hq ↦ (hz.frame_gram hq).2.1) hp
  have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
  have hyn1 : minkowski31Inner (derivAlongY z (geomY z) p) (geomN1 z p) = 0 := by
    have hn := normalProj_derivAlongY_geomY hz.isSpacelikeSurfaceOn hp
    calc minkowski31Inner (derivAlongY z (geomY z) p) (geomN1 z p)
      _ = minkowski31Inner (normalProj z p (derivAlongY z (geomY z) p)) (geomN1 z p) :=
            (minkowski31Inner_normalProj_geomN1 hΔ _).symm
      _ = (firstFundG z p)⁻¹ *
            minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p) := by
            rw [hn, geomN1_def, minkowski31Inner_smul_left]
      _ = 0 := by rw [(hz.2 p hp).2.2.1, mul_zero]
  have hgram := hz.frame_gram hp
  have hx_emb : tangentEmbed z p ((Real.sqrt (firstFundE z p))⁻¹, 0) = geomX z p := by
    simp [tangentEmbed_def, geomX_def]
  have hy_emb : tangentEmbed z p (0, (Real.sqrt (firstFundG z p))⁻¹) = geomY z p := by
    simp [tangentEmbed_def, geomY_def]
  have htrace := meanCurvatureVec_eq_of_orthonormal
    (hx_emb.symm ▸ hgram.1) (hy_emb.symm ▸ hgram.2.1) (hx_emb.symm ▸ hy_emb.symm ▸ hgram.2.2.1)
  have hsxx : secondFundForm z p ((Real.sqrt (firstFundE z p))⁻¹, 0)
      ((Real.sqrt (firstFundE z p))⁻¹, 0) = normalProj z p (derivAlongX z (geomX z) p) := by
    rw [normalProj_derivAlongX_geomX hz.isSpacelikeSurfaceOn hp, secondFundForm_expand]
    simp only [mul_zero, zero_mul, add_zero, zero_smul]
    rw [← sq, inv_pow, Real.sq_sqrt (hz.isSpacelikeSurfaceOn.firstFundE_pos hp).le]
  have hsyy : secondFundForm z p (0, (Real.sqrt (firstFundG z p))⁻¹)
      (0, (Real.sqrt (firstFundG z p))⁻¹) = normalProj z p (derivAlongY z (geomY z) p) := by
    rw [normalProj_derivAlongY_geomY hz.isSpacelikeSurfaceOn hp, secondFundForm_expand]
    simp only [mul_zero, zero_mul, zero_add, zero_smul]
    rw [← sq, inv_pow, Real.sq_sqrt (hz.isSpacelikeSurfaceOn.firstFundG_pos hp).le]
  rw [hsxx, hsyy] at htrace
  have hpair := congr_arg (minkowski31Inner · (geomN2 z p)) htrace
  rw [minkowski31Inner_smul_left, minkowski31Inner_add_left, ← geomN1_def,
    hgram.2.2.2.2.2.1, minkowski31Inner_normalProj_geomN2 hΔ,
    minkowski31Inner_normalProj_geomN2 hΔ] at hpair
  have hyn2 : -minkowski31Inner (derivAlongY z (geomY z) p) (geomN2 z p) = 1 - geomNu z p := by
    rw [geomNu_def]; linarith
  have hexp := hz.expand_in_frame hp (derivAlongY z (geomY z) p)
  rw [← geomGamma2_def, hyy, zero_smul, add_zero, hyn2, hyn1, neg_zero, zero_smul, add_zero] at hexp
  exact hexp

/-- Fifth Frenet equation $\nabla'_x n_1 = \mu y + \beta_1 n_1$. -/
theorem IsPrincipalParamOn.derivAlongX_geomN1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (geomN1 z) p = geomMu z p • geomY z p + geomBeta1 z p • geomN1 z p := by
  have hn11 : minkowski31Inner (derivAlongX z (geomN1 z) p) (geomN1 z p) = 0 :=
    minkowski31Inner_derivAlongX_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.isSpacelikeSurfaceOn.contDiffOn_geomN1 (fun q hq ↦ (hz.frame_gram hq).2.2.2.1) hp
  have hxn1 := minkowski31Inner_derivAlongX_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomX hz.isSpacelikeSurfaceOn.contDiffOn_geomN1
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.1) hp
  have hyn1 := minkowski31Inner_derivAlongX_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomY hz.isSpacelikeSurfaceOn.contDiffOn_geomN1
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.2.2.1) hp
  have hgram := hz.frame_gram hp
  have h1 : minkowski31Inner (derivAlongX z (geomN1 z) p) (geomX z p) = 0 := by
    rw [hz.derivAlongX_geomX hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hgram.2.2.2.2.2.2.2.2.1, hgram.2.2.2.1,
      minkowski31Inner_comm (geomX z p)] at hxn1
    linarith
  have h2 : minkowski31Inner (derivAlongX z (geomN1 z) p) (geomY z p) = geomMu z p := by
    rw [minkowski31Inner_comm (geomY z p)] at hyn1
    rw [geomMu_def]; linarith
  have hexp := hz.expand_in_frame hp (derivAlongX z (geomN1 z) p)
  rw [h1, zero_smul, zero_add, h2, ← geomBeta1_def, hn11, neg_zero, zero_smul, add_zero] at hexp
  exact hexp

/-- Sixth Frenet equation $\nabla'_y n_1 = \mu x + \beta_2 n_1$. -/
theorem IsPrincipalParamOn.derivAlongY_geomN1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongY z (geomN1 z) p = geomMu z p • geomX z p + geomBeta2 z p • geomN1 z p := by
  have hn11 : minkowski31Inner (derivAlongY z (geomN1 z) p) (geomN1 z p) = 0 :=
    minkowski31Inner_derivAlongY_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.isSpacelikeSurfaceOn.contDiffOn_geomN1 (fun q hq ↦ (hz.frame_gram hq).2.2.2.1) hp
  have hxn1 := minkowski31Inner_derivAlongY_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomX hz.isSpacelikeSurfaceOn.contDiffOn_geomN1
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.1) hp
  have hyn1 := minkowski31Inner_derivAlongY_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomY hz.isSpacelikeSurfaceOn.contDiffOn_geomN1
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.2.2.1) hp
  have hgram := hz.frame_gram hp
  have h1 : minkowski31Inner (derivAlongY z (geomN1 z) p) (geomX z p) = geomMu z p := by
    rw [hz.derivAlongY_geomX hp, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      hgram.2.2.2.2.2.2.2.2.1, hgram.2.2.2.1, minkowski31Inner_comm (geomN2 z p),
      hgram.2.2.2.2.2.1, minkowski31Inner_comm (geomX z p)] at hxn1
    linarith
  have h2 : minkowski31Inner (derivAlongY z (geomN1 z) p) (geomY z p) = 0 := by
    rw [hz.derivAlongY_geomY hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hgram.2.2.2.2.2.2.1, hgram.2.2.2.1,
      minkowski31Inner_comm (geomY z p)] at hyn1
    linarith
  have hexp := hz.expand_in_frame hp (derivAlongY z (geomN1 z) p)
  rw [h1, h2, zero_smul, add_zero, ← geomBeta2_def, hn11, neg_zero, zero_smul, add_zero] at hexp
  exact hexp

/-- Seventh Frenet equation $\nabla'_x n_2 = (1 + \nu) x + \lambda y - \beta_1 n_2$. -/
theorem IsPrincipalParamOn.derivAlongX_geomN2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongX z (geomN2 z) p =
      (1 + geomNu z p) • geomX z p + geomLambda z p • geomY z p - geomBeta1 z p • geomN2 z p := by
  have hn22 : minkowski31Inner (derivAlongX z (geomN2 z) p) (geomN2 z p) = 0 :=
    minkowski31Inner_derivAlongX_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.1.contDiffOn_geomN2 (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.1) hp
  have hxn2 := minkowski31Inner_derivAlongX_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomX hz.1.contDiffOn_geomN2
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.2.1) hp
  have hyn2 := minkowski31Inner_derivAlongX_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomY hz.1.contDiffOn_geomN2
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.2.2.2) hp
  have hn12 := minkowski31Inner_derivAlongX_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomN1 hz.1.contDiffOn_geomN2
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.1) hp
  have h1 : minkowski31Inner (derivAlongX z (geomN2 z) p) (geomX z p) = 1 + geomNu z p := by
    rw [minkowski31Inner_comm (geomX z p)] at hxn2; rw [geomNu_def]; linarith
  have h2 : minkowski31Inner (derivAlongX z (geomN2 z) p) (geomY z p) = geomLambda z p := by
    rw [minkowski31Inner_comm (geomY z p)] at hyn2; rw [geomLambda_def]; linarith
  have h3 : -minkowski31Inner (derivAlongX z (geomN2 z) p) (geomN1 z p) = -geomBeta1 z p := by
    rw [minkowski31Inner_comm (geomN1 z p)] at hn12; rw [geomBeta1_def]; linarith
  have hexp := hz.expand_in_frame hp (derivAlongX z (geomN2 z) p)
  rw [h1, h2, hn22, neg_zero, zero_smul, add_zero, h3, neg_smul, ← sub_eq_add_neg] at hexp
  exact hexp

/-- Eighth Frenet equation $\nabla'_y n_2 = \lambda x + (1 - \nu) y - \beta_2 n_2$. -/
theorem IsPrincipalParamOn.derivAlongY_geomN2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivAlongY z (geomN2 z) p =
      geomLambda z p • geomX z p + (1 - geomNu z p) • geomY z p - geomBeta2 z p • geomN2 z p := by
  have hn22 : minkowski31Inner (derivAlongY z (geomN2 z) p) (geomN2 z p) = 0 :=
    minkowski31Inner_derivAlongY_self_eq_zero hz.isSpacelikeSurfaceOn
      hz.1.contDiffOn_geomN2 (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.1) hp
  have hxn2 := minkowski31Inner_derivAlongY_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomX hz.1.contDiffOn_geomN2
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.2.1) hp
  have hyn2 := minkowski31Inner_derivAlongY_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomY hz.1.contDiffOn_geomN2
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.2.2.2.2) hp
  have hn12 := minkowski31Inner_derivAlongY_pair_add hz.isSpacelikeSurfaceOn
    hz.isSpacelikeSurfaceOn.contDiffOn_geomN1 hz.1.contDiffOn_geomN2
    (fun q hq ↦ (hz.frame_gram hq).2.2.2.2.2.1) hp
  have hgram := hz.frame_gram hp
  have h1 : minkowski31Inner (derivAlongY z (geomN2 z) p) (geomX z p) = geomLambda z p := by
    rw [hz.derivAlongY_geomX hp, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      hgram.2.2.2.2.2.2.2.2.2, hgram.2.2.2.2.1, hgram.2.2.2.2.2.1,
      minkowski31Inner_comm (geomX z p)] at hxn2
    linarith
  have h2 : minkowski31Inner (derivAlongY z (geomN2 z) p) (geomY z p) = 1 - geomNu z p := by
    rw [hz.derivAlongY_geomY hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hgram.2.2.2.2.2.2.2.1, hgram.2.2.2.2.2.1,
      minkowski31Inner_comm (geomY z p)] at hyn2
    linarith
  have h3 : -minkowski31Inner (derivAlongY z (geomN2 z) p) (geomN1 z p) = -geomBeta2 z p := by
    rw [minkowski31Inner_comm (geomN1 z p)] at hn12; rw [geomBeta2_def]; linarith
  have hexp := hz.expand_in_frame hp (derivAlongY z (geomN2 z) p)
  rw [h1, h2, hn22, neg_zero, zero_smul, add_zero, h3, neg_smul, ← sub_eq_add_neg] at hexp
  exact hexp

/-- Second fundamental form components $\sigma_{11}, \sigma_{12}, \sigma_{22}$ in the principal
frame `{geomN1, geomN2}`. -/
theorem IsPrincipalParamOn.secondFundForm_components {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    secondFundForm z p (1, 0) (1, 0) =
      (firstFundE z p * (1 + geomNu z p)) • geomN1 z p ∧
    secondFundForm z p (1, 0) (0, 1) =
      (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) •
        (geomLambda z p • geomN1 z p + geomMu z p • geomN2 z p) ∧
    secondFundForm z p (0, 1) (0, 1) =
      (firstFundG z p * (1 - geomNu z p)) • geomN1 z p := by
  have hE := hz.isSpacelikeSurfaceOn.firstFundE_pos hp
  have hG := hz.isSpacelikeSurfaceOn.firstFundG_pos hp
  have hΔ := hz.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hp
  have hnx : normalProj z p (geomX z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [geomX_def, tangentEmbed_def] using
      tangentEmbed_mem_tangentSubspace z p ((Real.sqrt (firstFundE z p))⁻¹, 0))
  have hny : normalProj z p (geomY z p) = 0 := normalProj_eq_zero_of_mem_tangentSubspace hΔ
    (by simpa [geomY_def, tangentEmbed_def] using
      tangentEmbed_mem_tangentSubspace z p (0, (Real.sqrt (firstFundG z p))⁻¹))
  have hn1 : normalProj z p (geomN1 z p) = geomN1 z p :=
    normalProj_eq_self_of_mem_normalSubspace (meanCurvatureVec_mem_normalSubspace hΔ)
  have hn2 : normalProj z p (geomN2 z p) = geomN2 z p :=
    normalProj_eq_self_of_mem_normalSubspace (conjugateNullNormal_mem_normalSubspace hΔ)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := normalProj_derivAlongX_geomX hz.isSpacelikeSurfaceOn hp
    rw [hz.derivAlongX_geomX hp, map_add, map_smul, map_smul, hny, hn1, smul_zero, zero_add] at h1
    have h2 := congr_arg (firstFundE z p • ·) h1.symm
    simpa [smul_smul, mul_inv_cancel₀ hE.ne'] using h2
  · have h1 := normalProj_derivAlongX_geomY hz.isSpacelikeSurfaceOn hp
    rw [hz.derivAlongX_geomY hp, map_add, map_add, map_smul, map_smul, map_smul, hnx, hn1, hn2,
      smul_zero, zero_add] at h1
    have hEG_ne : Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr hE).ne' (Real.sqrt_pos.mpr hG).ne'
    have h2 := congr_arg ((Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) • ·) h1.symm
    rw [smul_smul, mul_inv_cancel₀ hEG_ne, one_smul] at h2
    exact h2
  · have h1 := normalProj_derivAlongY_geomY hz.isSpacelikeSurfaceOn hp
    rw [hz.derivAlongY_geomY hp, map_add, map_smul, map_smul, hnx, hn1, smul_zero, zero_add] at h1
    have h2 := congr_arg (firstFundG z p • ·) h1.symm
    simpa [smul_smul, mul_inv_cancel₀ hG.ne'] using h2

/-- Gauss curvature identity $K = 2 \lambda \mu$ under principal parameters. -/
theorem IsPrincipalParamOn.gaussCurvature_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    gaussCurvature z p = 2 * geomLambda z p * geomMu z p := by
  have hE := hz.isSpacelikeSurfaceOn.firstFundE_pos hp
  have hG := hz.isSpacelikeSurfaceOn.firstFundG_pos hp
  have hcomp := hz.secondFundForm_components hp
  have hgram := hz.frame_gram hp
  rw [gaussCurvature_def, hcomp.1, hcomp.2.1, hcomp.2.2, hz.firstFundDisc_eq hp]
  rw [minkowski31Inner_smul_left, minkowski31Inner_smul_right, hgram.2.2.2.1,
    minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_add_right,
    minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    hgram.2.2.2.1, hgram.2.2.2.2.1, hgram.2.2.2.2.2.1,
    minkowski31Inner_comm (geomN2 z p) (geomN1 z p), hgram.2.2.2.2.2.1]
  have hEG_sq : (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) *
      (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) =
      firstFundE z p * firstFundG z p := by
    calc (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p)) *
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p))
      _ = (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundE z p)) *
            (Real.sqrt (firstFundG z p) * Real.sqrt (firstFundG z p)) := by ring
      _ = firstFundE z p * firstFundG z p := by
            rw [Real.mul_self_sqrt hE.le, Real.mul_self_sqrt hG.le]
  have h1 : (firstFundE z p * (1 + geomNu z p) * (firstFundG z p * (1 - geomNu z p) * 0) -
      Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) *
        (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) *
          (geomLambda z p * (geomLambda z p * 0) + geomLambda z p * (geomMu z p * -1) +
            (geomMu z p * (geomLambda z p * -1) + geomMu z p * (geomMu z p * 0))))) =
      2 * geomLambda z p * geomMu z p * (firstFundE z p * firstFundG z p) := by
    linear_combination 2 * geomLambda z p * geomMu z p * hEG_sq
  rw [h1, mul_div_cancel_right₀ _ (mul_ne_zero hE.ne' hG.ne')]

/-- Normal curvature identity $\varkappa = -2 \mu \nu$ under principal parameters. -/
theorem IsPrincipalParamOn.normalCurvature_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalCurvature z p = -2 * geomMu z p * geomNu z p := by
  have hE := hz.isSpacelikeSurfaceOn.firstFundE_pos hp
  have hG := hz.isSpacelikeSurfaceOn.firstFundG_pos hp
  have hcomp := hz.secondFundForm_components hp
  have hgram := hz.frame_gram hp
  have hs01 : secondFundForm z p (0, 1) (1, 0) = secondFundForm z p (1, 0) (0, 1) :=
    secondFundForm_symm z p (0, 1) (1, 0)
  have h11_H : minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) = 0 :=
    (hz.2 p hp).2.1
  have h22_H : minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p) = 0 :=
    (hz.2 p hp).2.2.1
  have h12_H : minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) =
      -Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomMu z p := by
    rw [hcomp.2.1, ← geomN1_def, minkowski31Inner_smul_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, hgram.2.2.2.1,
      minkowski31Inner_comm (geomN2 z p), hgram.2.2.2.2.2.1]
    ring
  have h11_N2 : minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (conjugateNullNormal z p) =
      -firstFundE z p * (1 + geomNu z p) := by
    rw [hcomp.1, ← geomN2_def, minkowski31Inner_smul_left, hgram.2.2.2.2.2.1]; ring
  have h22_N2 : minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (conjugateNullNormal z p) =
      -firstFundG z p * (1 - geomNu z p) := by
    rw [hcomp.2.2, ← geomN2_def, minkowski31Inner_smul_left, hgram.2.2.2.2.2.1]; ring
  have h12_N2 : minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (conjugateNullNormal z p) =
      -Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomLambda z p := by
    rw [hcomp.2.1, ← geomN2_def, minkowski31Inner_smul_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, hgram.2.2.2.2.2.1,
      hgram.2.2.2.2.1]; ring
  have hF0 := hz.firstFundF_eq_zero hp
  have hD_eq := hz.firstFundDisc_eq hp
  have hsqrtD : Real.sqrt (firstFundDisc z p) =
      Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) := by
    rw [hD_eq, Real.sqrt_mul hE.le]
  rw [normalCurvature_def, shapeOpAt_def, shapeOpAt_def, shapeOpAt_def, shapeOpAt_def,
    hs01, h11_H, h22_H, h12_H, h11_N2, h22_N2, h12_N2, hF0, hsqrtD, hD_eq]
  simp only [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, ← firstFundE_def, ← firstFundF_def, ← firstFundG_def,
    firstFundF_symm, hF0]
  have hEs_ne := (Real.sqrt_pos.mpr hE).ne'
  have hGs_ne := (Real.sqrt_pos.mpr hG).ne'
  field_simp [hE.ne', hG.ne', hEs_ne, hGs_ne]
  ring

/-- Shape-operator squared norm identity $\mathrm{shapeMeanSq}\,z\,p = \mu(p)^2$ under principal
parameters. -/
theorem IsPrincipalParamOn.shapeMeanSq_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    shapeMeanSq z p = geomMu z p ^ 2 := by
  have hE := hz.isSpacelikeSurfaceOn.firstFundE_pos hp
  have hG := hz.isSpacelikeSurfaceOn.firstFundG_pos hp
  have hcomp := hz.secondFundForm_components hp
  have hgram := hz.frame_gram hp
  have h12_H : minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) =
      -Real.sqrt (firstFundE z p) * Real.sqrt (firstFundG z p) * geomMu z p := by
    rw [hcomp.2.1, ← geomN1_def, minkowski31Inner_smul_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, hgram.2.2.2.1,
      minkowski31Inner_comm (geomN2 z p), hgram.2.2.2.2.2.1]; ring
  rw [shapeMeanSq_def]
  dsimp only
  rw [(hz.2 p hp).2.1, (hz.2 p hp).2.2.1, h12_H, hz.firstFundF_eq_zero hp, hz.firstFundDisc_eq hp]
  have hE_sq : Real.sqrt (firstFundE z p) ^ 2 = firstFundE z p := Real.sq_sqrt hE.le
  have hG_sq : Real.sqrt (firstFundG z p) ^ 2 = firstFundG z p := Real.sq_sqrt hG.le
  field_simp [hE.ne', hG.ne']
  ring_nf
  rw [hE_sq, hG_sq]
  ring

end PrincipalFrame

end Papers.arxiv_2605_08367
