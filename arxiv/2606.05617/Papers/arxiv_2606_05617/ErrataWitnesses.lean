module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani, "On Parallel and
   Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization",
   arXiv:2606.05617, https://arxiv.org/abs/2606.05617, DOI:
   https://doi.org/10.1016/j.cam.2026.118013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05617.HSequenceAndPacking
public import Papers.arxiv_2606_05617.NormMinimization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Witness Instances for Sign and Support-Point Discrepancies

This module formalizes concrete, non-degenerate convex vector optimization instances in
`EuclideanSpace ℝ (Fin 2)` satisfying all standing and local hypotheses of `arXiv:2606.05617`,
together with explicit computations witnessing two discrepancies in the source text:

1. **Literal outer-normal halfspace sign discrepancy (`errataBall`)**: on the `2`-dimensional
   `Ball` instance (`\label{ex:ball}`, $q = 2$) with slice `errataBallSlice` and circumscribed
   simplex `errataBallP0` (initial Hausdorff error $\sqrt{2} - 1 > 0$), solving the closest-point
   subproblem at the farthest vertex `![0, 0]` gives the inward cut normal
   `![√2 / 2, √2 / 2]`. Feeding this normal literally into the outer supporting halfspace
   $H(w, A) = \{y : \langle w, y \rangle \le \sup_{a \in A} \langle w, a \rangle\}$
   (`ConvexVectorOpt.outerHalfspace`) yields a halfspace containing all of `errataBallP0`, so the
   literal sequence `literalOuterSeq` remains stationary at `errataBallP0`, fails the $H(1, A)$
   step condition, fails to converge to `0`, and fails the $O(k^{2/(1-q)})$ rate. In contrast,
   the inward cut `ConvexVectorOpt.subproblemCut` (`ConvexVectorOpt.seqNormMinSeq`) strictly
   separates `![0, 0]` and achieves positive Hausdorff progress at step `0`.
2. **Support-point repetition in Step 1 of `\label{thm:batch-rate}` (`errataBox`)**: on a box
   CVOP instance (`errataBoxC`, `errataBoxX`, `errataBoxSlice`) satisfying all standing
   assumptions, `ConvexVectorOpt.seqNormMinSeq` selects distinct farthest vertices
   `![0, 1]` at `k = 0` and `![1, 1 / 2]` at `k = 1` whose cuts have distinct normals (`![1, 0]`
   and `![0, 1]`) yet share the exact same support point `![1, 1] ∈ ∂errataBoxSlice`.

## Main declarations

In `namespace ConvexVectorOpt`:

- **Ball instance & literal outer-normal witness**: `errataBallC`, `errataBallX`,
  `errataBallGamma`, `errataBallSlice`, `errataBallP0`, `standingAssumptions_errataBall`,
  `isUpperImageSlice_errataBall`, `isPolytope_errataBallP0`, `errataBallSlice_subset_P0`,
  `hausdorffDist_errataBallP0_slice_eq`, `argMaxVertex_errataBallP0`,
  `subproblemSol_errataBall_zero`, `subproblemNormal_errataBall_zero`,
  `errataBallP0_subset_literalOuterHalfspace`, `literalOuterSeq`, `literalOuterSeq_eq_P0`,
  `hausdorffDist_literalOuterSeq_zero_one_ne`, `not_isHSequence_literalOuterSeq`,
  `not_tendsto_literalOuterSeq`, `not_isBigO_literalOuterSeq`,
  `zero_notMem_subproblemCut_errataBall`, `hausdorffDist_errataBallP0_seqNormMinSeq_one_pos`.
- **Box instance & support-point repetition witness**: `errataBoxC`, `errataBoxX`,
  `errataBoxSlice`, `errataBoxP0`, `standingAssumptions_errataBox`,
  `isUpperImageSlice_errataBox`, `isPolytope_errataBoxP0`, `errataBoxSlice_subset_P0`,
  `argMaxVertex_errataBox_zero`, `argMaxVertex_errataBox_one`, `errataBox_support_point_repeats`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- Lines 114–116, 145, 163–165, `\label{prop:h-sequence}`, `\label{thm:rate}`,
  `\label{alg:parallel}`, `\label{prop:parallel-convergence}`, `\label{alg:batch}`,
  `\label{thm:batch-rate}`, `\label{ex:ball}`: `errataBallC`, `errataBallX`, `errataBallGamma`,
  `errataBallSlice`, `errataBallP0`, `standingAssumptions_errataBall`,
  `isUpperImageSlice_errataBall`, `isPolytope_errataBallP0`, `errataBallSlice_subset_P0`,
  `hausdorffDist_errataBallP0_slice_eq`, `argMaxVertex_errataBallP0`,
  `subproblemSol_errataBall_zero`, `subproblemNormal_errataBall_zero`,
  `errataBallP0_subset_literalOuterHalfspace`, `literalOuterSeq`, `literalOuterSeq_eq_P0`,
  `hausdorffDist_literalOuterSeq_zero_one_ne`, `not_isHSequence_literalOuterSeq`,
  `not_tendsto_literalOuterSeq`, `not_isBigO_literalOuterSeq`,
  `zero_notMem_subproblemCut_errataBall`, `hausdorffDist_errataBallP0_seqNormMinSeq_one_pos`.
- Line 302 (Step 1 of the proof of `\label{thm:batch-rate}`): `errataBoxC`, `errataBoxX`,
  `errataBoxSlice`, `errataBoxP0`, `standingAssumptions_errataBox`,
  `isUpperImageSlice_errataBox`, `isPolytope_errataBoxP0`, `errataBoxSlice_subset_P0`,
  `argMaxVertex_errataBox_zero`, `argMaxVertex_errataBox_one`, `errataBox_support_point_repeats`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### 1. Private Plane Geometry Helpers -/

section Helpers

private lemma toLp0 (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 0 = a := rfl
private lemma toLp1 (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 1 = b := rfl

private lemma eq_toLp {p : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (h0 : p 0 = a) (h1 : p 1 = b) :
    p = WithLp.toLp 2 ![a, b] := by
  ext i; fin_cases i <;> assumption

private lemma toLp_sub (a₁ b₁ a₂ b₂ : ℝ) :
    WithLp.toLp 2 ![a₁, b₁] - WithLp.toLp 2 ![a₂, b₂] = WithLp.toLp 2 ![a₁ - a₂, b₁ - b₂] :=
  eq_toLp rfl rfl

private lemma toLp_smul (c a b : ℝ) :
    c • WithLp.toLp 2 ![a, b] = WithLp.toLp 2 ![c * a, c * b] :=
  eq_toLp rfl rfl

private lemma toLp_zero : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : EuclideanSpace ℝ (Fin 2)) :=
  (eq_toLp (p := (0 : EuclideanSpace ℝ (Fin 2))) rfl rfl).symm

private lemma inner_toLp (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (WithLp.toLp 2 ![a, b]) y = a * y 0 + b * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma dist_sq_pair (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]

private lemma norm_sq_pair (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_toLp_eq {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖WithLp.toLp 2 ![a, b]‖ = c :=
  (sq_eq_sq₀ (norm_nonneg _) hc).mp (by rwa [norm_sq_pair, toLp0, toLp1])

private lemma dist_toLp_eq {a₁ b₁ a₂ b₂ c : ℝ} (hc : 0 ≤ c)
    (h : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = c ^ 2) :
    dist (WithLp.toLp 2 ![a₁, b₁]) (WithLp.toLp 2 ![a₂, b₂]) = c := by
  rw [dist_eq_norm, toLp_sub]; exact norm_toLp_eq hc h

private lemma abs_sub_le_dist (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma sqrt_two_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma isConeConvexOn_id (C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : Set (EuclideanSpace ℝ (Fin 2))) : IsConeConvexOn C X id := by
  intro x _ y _ a b _ _ _; dsimp only [id_eq]; rw [coneLe_iff, sub_self]; exact C.zero_mem

private lemma isUpperImageSlice_of_subset {C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))}
    {X P : Set (EuclideanSpace ℝ (Fin 2))} (hS : StandingAssumptions C X id)
    (hP : Convex.IsPolytope P) (c y₀ : EuclideanSpace ℝ (Fin 2)) {M r : ℝ} (hr : 0 < r)
    (hsub : upperImage C X id ∩ {y | inner ℝ c y ≤ M} ⊆ P)
    (hball : Metric.ball y₀ r ⊆ upperImage C X id ∩ {y | inner ℝ c y ≤ M}) :
    IsUpperImageSlice C X id (upperImage C X id ∩ {y | inner ℝ c y ≤ M}) := by
  rw [isUpperImageSlice_iff]
  refine ⟨⟨c, M, rfl⟩,
    hP.isCompact.of_isClosed_subset
      ((isClosed_upperImage C hS.isCompact_X hS.continuousOn_Gamma).inter
        (isClosed_le (continuous_const.inner continuous_id) continuous_const)) hsub,
    (convex_upperImage hS.convex_X hS.isConeConvexOn_Gamma).inter
      ((convex_Iic M).linear_preimage (innerSL ℝ c).toLinearMap),
    ⟨y₀, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr)⟩⟩

private lemma mem_halfspace_of_convexHull {P S : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P = convexHull ℝ S) {a b c : ℝ} (h : ∀ x ∈ S, a * x 0 + b * x 1 ≤ c)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) : a * p 0 + b * p 1 ≤ c := by
  rw [hP] at hp
  have hsub :
      convexHull ℝ S ⊆ {y : EuclideanSpace ℝ (Fin 2) | inner ℝ (WithLp.toLp 2 ![a, b]) y ≤ c} :=
    convexHull_min (fun x hx ↦ by rw [Set.mem_ofPred_eq, inner_toLp]; exact h x hx)
      ((convex_Iic c).linear_preimage (innerSL ℝ (WithLp.toLp 2 ![a, b])).toLinearMap)
  have hp' := hsub hp
  rwa [Set.mem_ofPred_eq, inner_toLp] at hp'

private lemma mem_halfspace_three {P : Set (EuclideanSpace ℝ (Fin 2))}
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hP : P = convexHull ℝ ({v₀, v₁, v₂} : Set _))
    {a b c : ℝ} (h0 : a * v₀ 0 + b * v₀ 1 ≤ c) (h1 : a * v₁ 0 + b * v₁ 1 ≤ c)
    (h2 : a * v₂ 0 + b * v₂ 1 ≤ c) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) :
    a * p 0 + b * p 1 ≤ c :=
  mem_halfspace_of_convexHull hP (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption) hp

private lemma mem_halfspace_four {P : Set (EuclideanSpace ℝ (Fin 2))}
    {v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hP : P = convexHull ℝ ({v₀, v₁, v₂, v₃} : Set _)) {a b c : ℝ}
    (h0 : a * v₀ 0 + b * v₀ 1 ≤ c) (h1 : a * v₁ 0 + b * v₁ 1 ≤ c)
    (h2 : a * v₂ 0 + b * v₂ 1 ≤ c) (h3 : a * v₃ 0 + b * v₃ 1 ≤ c)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) : a * p 0 + b * p 1 ≤ c :=
  mem_halfspace_of_convexHull hP
    (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> assumption) hp

private lemma mem_convexHull_three {S : Set (EuclideanSpace ℝ (Fin 2))}
    (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) {y : EuclideanSpace ℝ (Fin 2)}
    (t₀ t₁ t₂ : ℝ) (hv₀ : v₀ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₀ + t₁ + t₂ = 1)
    (hy : y = t₀ • v₀ + (t₁ • v₁ + t₂ • v₂)) : y ∈ convexHull ℝ S := by
  have hconv := convex_convexHull ℝ S
  have h0 := subset_convexHull ℝ S hv₀
  have h1 := subset_convexHull ℝ S hv₁
  have h2 := subset_convexHull ℝ S hv₂
  rw [hy]
  by_cases ht12 : t₁ + t₂ = 0
  · have h10 : t₁ = 0 := by linarith
    have h20 : t₂ = 0 := by linarith
    have h01 : t₀ = 1 := by linarith
    simpa [h01, h10, h20] using h0
  · have hpos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm ht12)
    let p₁₂ : EuclideanSpace ℝ (Fin 2) := (t₁ / (t₁ + t₂)) • v₁ + (t₂ / (t₁ + t₂)) • v₂
    have hp₁₂ : p₁₂ ∈ convexHull ℝ S :=
      hconv h1 h2 (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le) (by field_simp)
    have hp_eq : t₁ • v₁ + t₂ • v₂ = (t₁ + t₂) • p₁₂ := by
      dsimp only [p₁₂]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rw [hp_eq]; exact hconv h0 hp₁₂ ht₀ hpos.le (by linarith)

private lemma mem_extremePoints_of_unique_min {P : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ P) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (haff : ∀ (a b : ℝ) (y z : EuclideanSpace ℝ (Fin 2)), a + b = 1 →
      f (a • y + b • z) = a * f y + b * f z)
    (hmin : ∀ p ∈ P, f v ≤ f p) (huniq : ∀ p ∈ P, f p ≤ f v → p = v) :
    v ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨hv, fun y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have heq : f v = a * f y + b * f z := by rw [← hcomb, haff a b y z hab]
  have hy_ge := hmin y hy; have hz_ge := hmin z hz
  have hsum0 : a * (f y - f v) + b * (f z - f v) = 0 := by
    calc a * (f y - f v) + b * (f z - f v) = (a * f y + b * f z) - (a + b) * f v := by ring
      _ = 0 := by rw [← heq, hab, one_mul, sub_self]
  have hy_le : f y ≤ f v := by
    by_contra hlt; push Not at hlt
    linarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hz_ge)]
  have hz_le : f z ≤ f v := by
    by_contra hlt; push Not at hlt
    linarith [mul_nonneg ha.le (sub_nonneg.mpr hy_ge), mul_pos hb (sub_pos.mpr hlt)]
  exact ⟨huniq y hy hy_le, huniq z hz hz_le⟩

private lemma subproblemNormal_of_dev {A : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} {a b r : ℝ} (hr : 0 < r)
    (hdev : subproblemDev 2 A v = WithLp.toLp 2 ![a, b]) (hnorm : a ^ 2 + b ^ 2 = r ^ 2) :
    subproblemNormal 2 A v = WithLp.toLp 2 ![r⁻¹ * a, r⁻¹ * b] := by
  have hnr : ‖WithLp.toLp 2 ![a, b]‖ = r := norm_toLp_eq hr.le hnorm
  have hne : subproblemDev 2 A v ≠ 0 := by rw [← norm_ne_zero_iff, hdev, hnr]; exact hr.ne'
  rw [subproblemNormal_def, lpNormGrad_two hne, hdev, hnr, toLp_smul]

private lemma lpNorm_dev_zero_of_mem {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompact A)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ A) : lpNorm 2 (subproblemDev 2 A v) = 0 := by
  rw [subproblemDev_def, subproblemSol_def, lpProj_eq_self_of_mem (by norm_num) hA hv,
    sub_self, lpNorm_zero]

private lemma argMaxVertex_eq_of_strict_max {A P : Set (EuclideanSpace ℝ (Fin 2))}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hPS : P = convexHull ℝ (S : Set _))
    {v₀ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ∈ P.extremePoints ℝ)
    (hlt : ∀ v ∈ S, v ≠ v₀ →
      lpNorm 2 (subproblemDev 2 A v) < lpNorm 2 (subproblemDev 2 A v₀)) :
    argMaxVertex 2 A P = v₀ := by
  have hP : Convex.IsPolytope P := ⟨S, hPS.symm⟩
  have hext : argMaxVertex 2 A P ∈ (convexHull ℝ (S : Set _)).extremePoints ℝ :=
    hPS ▸ argMaxVertex_mem_extremePoints (A := A) 2 hP ⟨v₀, extremePoints_subset hv₀⟩
  have hmem : argMaxVertex 2 A P ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    extremePoints_convexHull_subset hext
  have hle := argMaxVertex_isMaxOn (A := A) 2 hP hv₀
  by_contra hne
  exact (hlt _ (Finset.mem_coe.mp hmem) hne).not_ge hle

end Helpers

/-! ### 2. Counterexample to the Literal Outer-Normal Supporting-Halfspace Sign -/

section BallOuterNormalWitness

/-- Nonnegative orthant ordering cone in `EuclideanSpace ℝ (Fin 2)` for the `Ball` instance. -/
def errataBallC : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) := ProperCone.nonnegOrthant (Fin 2)
/-- Definitional equality for `ConvexVectorOpt.errataBallC`. -/
lemma errataBallC_def : errataBallC = ProperCone.nonnegOrthant (Fin 2) := rfl

/-- Feasible closed unit ball centered at `(1, 1)` for the `2`-dimensional `Ball` instance. -/
noncomputable def errataBallX : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![1, 1]) 1
/-- Definitional equality for `ConvexVectorOpt.errataBallX`. -/
lemma errataBallX_def : errataBallX = Metric.closedBall (WithLp.toLp 2 ![1, 1]) 1 := rfl

/-- Identity objective map `Γ = id` for the `2`-dimensional `Ball` instance. -/
def errataBallGamma : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
/-- Definitional equality for `ConvexVectorOpt.errataBallGamma`. -/
lemma errataBallGamma_def : errataBallGamma = id := rfl

/-- Compact convex upper-image slice for the `2`-dimensional `Ball` instance. -/
noncomputable def errataBallSlice : Set (EuclideanSpace ℝ (Fin 2)) :=
  upperImage errataBallC errataBallX id ∩ {y | inner ℝ (WithLp.toLp 2 ![1, 1]) y ≤ 4}
/-- Definitional equality for `ConvexVectorOpt.errataBallSlice`. -/
lemma errataBallSlice_def :
    errataBallSlice =
      upperImage errataBallC errataBallX id ∩ {y | inner ℝ (WithLp.toLp 2 ![1, 1]) y ≤ 4} := rfl

/-- Circumscribed simplex `conv{(0, 0), (4, 0), (0, 4)}` containing `errataBallSlice`. -/
def errataBallP0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ
    ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]} :
      Set (EuclideanSpace ℝ (Fin 2)))
/-- Definitional equality for `ConvexVectorOpt.errataBallP0`. -/
lemma errataBallP0_def :
    errataBallP0 =
      convexHull ℝ
        ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]} :
          Set (EuclideanSpace ℝ (Fin 2))) := rfl

private lemma mem_errataBallX_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ errataBallX) :
    0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [errataBallX_def, Metric.mem_closedBall] at hx
  have h0 : |x 0 - 1| ≤ 1 := by
    simpa [toLp0] using (abs_sub_le_dist x (WithLp.toLp 2 ![1, 1]) 0).trans hx
  have h1 : |x 1 - 1| ≤ 1 := by
    simpa [toLp1] using (abs_sub_le_dist x (WithLp.toLp 2 ![1, 1]) 1).trans hx
  exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩

private lemma mem_errataBallSlice_of_coord {x a : EuclideanSpace ℝ (Fin 2)}
    (hx : dist x (WithLp.toLp 2 ![1, 1]) ≤ 1) (hle0 : x 0 ≤ a 0) (hle1 : x 1 ≤ a 1)
    (hsum : a 0 + a 1 ≤ 4) : a ∈ errataBallSlice := by
  rw [errataBallSlice_def]
  refine ⟨mem_upperImage_iff_exists_coneLe.mpr ⟨x, by rwa [errataBallX_def, Metric.mem_closedBall],
    ?_⟩, ?_⟩
  · rw [errataBallC_def, coneLe_nonnegOrthant_iff]; intro i; fin_cases i <;> assumption
  · rw [Set.mem_ofPred_eq, inner_toLp]; linarith

private lemma four_zero_mem_errataBallSlice : WithLp.toLp 2 ![4, 0] ∈ errataBallSlice :=
  mem_errataBallSlice_of_coord (x := WithLp.toLp 2 ![1, 0])
    (by rw [dist_toLp_eq zero_le_one (by norm_num)]) (by norm_num [toLp0]) (by norm_num [toLp1])
    (by norm_num [toLp0, toLp1])

private lemma zero_four_mem_errataBallSlice : WithLp.toLp 2 ![0, 4] ∈ errataBallSlice :=
  mem_errataBallSlice_of_coord (x := WithLp.toLp 2 ![0, 1])
    (by rw [dist_toLp_eq zero_le_one (by norm_num)]) (by norm_num [toLp0]) (by norm_num [toLp1])
    (by norm_num [toLp0, toLp1])

/-- The `2`-dimensional `Ball` instance satisfies all standing hypotheses
`ConvexVectorOpt.StandingAssumptions`. -/
theorem standingAssumptions_errataBall :
    StandingAssumptions errataBallC errataBallX id := by
  rw [standingAssumptions_iff, errataBallC_def, errataBallX_def]
  exact ⟨le_rfl, isCvopCone_nonnegOrthant (by norm_num),
    ⟨WithLp.toLp 2 ![1, 1], Metric.mem_closedBall_self zero_le_one⟩,
    isCompact_closedBall _ 1, convex_closedBall _ 1,
    ⟨WithLp.toLp 2 ![1, 1], Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self zero_lt_one)⟩,
    continuous_id.continuousOn, isConeConvexOn_id _ _⟩

/-- `errataBallP0` is a convex polytope. -/
theorem isPolytope_errataBallP0 : Convex.IsPolytope errataBallP0 := by
  rw [errataBallP0_def]
  exact ⟨{WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]}, by simp⟩

/-- The slice `errataBallSlice` is contained in the circumscribed simplex `errataBallP0`. -/
theorem errataBallSlice_subset_P0 : errataBallSlice ⊆ errataBallP0 := by
  intro y hy; rw [errataBallSlice_def] at hy
  obtain ⟨x, hxX, hle⟩ := mem_upperImage_iff_exists_coneLe.mp hy.1
  rw [errataBallC_def, coneLe_nonnegOrthant_iff] at hle
  obtain ⟨hx0, hx1⟩ := mem_errataBallX_nonneg hxX
  have hy0 : 0 ≤ y 0 := hx0.trans (hle 0); have hy1 : 0 ≤ y 1 := hx1.trans (hle 1)
  have hsum_le : y 0 + y 1 ≤ 4 := by
    have h := hy.2; rw [Set.mem_ofPred_eq, inner_toLp] at h; linarith
  let t₀ := (4 - (y 0 + y 1)) / 4; let t₁ := y 0 / 4; let t₂ := y 1 / 4
  rw [errataBallP0_def]
  refine mem_convexHull_three (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![4, 0])
    (WithLp.toLp 2 ![0, 4]) t₀ t₁ t₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · dsimp [t₀]; linarith
  · dsimp [t₁]; linarith
  · dsimp [t₂]; linarith
  · dsimp [t₀, t₁, t₂]; ring
  · ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp [t₀, t₁, t₂]; ring

/-- `errataBallSlice` is a compact convex slice of `upperImage errataBallC errataBallX id` with
nonempty interior. -/
theorem isUpperImageSlice_errataBall :
    IsUpperImageSlice errataBallC errataBallX id errataBallSlice := by
  rw [errataBallSlice_def]
  refine isUpperImageSlice_of_subset standingAssumptions_errataBall isPolytope_errataBallP0
    (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) (by norm_num : (0 : ℝ) < 1 / 2)
    errataBallSlice_subset_P0 fun y hy ↦ ?_
  rw [Metric.mem_ball] at hy
  refine ⟨image_subset_upperImage _ _ _
    ⟨y, (by rw [errataBallX_def, Metric.mem_closedBall]; linarith), rfl⟩, ?_⟩
  rw [Set.mem_ofPred_eq, inner_toLp]
  have h0 : |y 0 - 1| < 1 / 2 := by
    simpa [toLp0] using (abs_sub_le_dist y (WithLp.toLp 2 ![1, 1]) 0).trans_lt hy
  have h1 : |y 1 - 1| < 1 / 2 := by
    simpa [toLp1] using (abs_sub_le_dist y (WithLp.toLp 2 ![1, 1]) 1).trans_lt hy
  linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).2]

private lemma subproblemSol_errataBall_zero_aux :
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - √2 / 2, 1 - √2 / 2]
    y₀ ∈ errataBallSlice ∧
      IsMinOn (lpDist 2 (WithLp.toLp 2 ![0, 0])) errataBallSlice y₀ := by
  intro y₀; have hgt := one_lt_sqrt_two; have hsq2 := sqrt_two_sq
  have hy₀_mem : y₀ ∈ errataBallSlice :=
    mem_errataBallSlice_of_coord (x := y₀) (by rw [dist_toLp_eq zero_le_one (by nlinarith)])
      le_rfl le_rfl (by
        simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith)
  have hy₀_dist : dist (WithLp.toLp 2 ![0, 0]) y₀ = √2 - 1 :=
    dist_toLp_eq (by linarith) (by nlinarith)
  refine ⟨hy₀_mem, fun a ha ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]; rw [lpDist_two, lpDist_two, hy₀_dist]
  rw [errataBallSlice_def] at ha
  obtain ⟨x, hxX, hle⟩ := mem_upperImage_iff_exists_coneLe.mp ha.1
  rw [errataBallC_def, coneLe_nonnegOrthant_iff] at hle
  obtain ⟨hx0, hx1⟩ := mem_errataBallX_nonneg hxX
  have hle0 : x 0 ≤ a 0 := hle 0; have hle1 : x 1 ≤ a 1 := hle 1
  have hx_le_a : ‖x‖ ≤ ‖a‖ :=
    (sq_le_sq₀ (norm_nonneg x) (norm_nonneg a)).mp (by rw [norm_sq_pair, norm_sq_pair]; nlinarith)
  have he_norm : ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ = √2 :=
    norm_toLp_eq (by positivity) (by nlinarith)
  have hx_ball : dist x (WithLp.toLp 2 ![1, 1]) ≤ 1 := by
    rwa [errataBallX_def, Metric.mem_closedBall] at hxX
  have htri : ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ ≤ dist x (WithLp.toLp 2 ![1, 1]) + ‖x‖ := by
    rw [dist_comm, dist_eq_norm]; exact norm_le_norm_sub_add _ _
  have ha_norm : ‖a‖ = dist (WithLp.toLp 2 ![0, 0]) a := by rw [toLp_zero, dist_zero_left]
  linarith

/-- Closest-point projection of `![0, 0]` onto `errataBallSlice`:
`subproblemSol 2 errataBallSlice (WithLp.toLp 2 ![0, 0]) = ![1 - √2 / 2, 1 - √2 / 2]`. -/
theorem subproblemSol_errataBall_zero :
    subproblemSol 2 errataBallSlice (WithLp.toLp 2 ![0, 0]) =
      WithLp.toLp 2 ![1 - √2 / 2, 1 - √2 / 2] := by
  obtain ⟨hy₀_mem, hy₀_min⟩ := subproblemSol_errataBall_zero_aux
  rw [subproblemSol_def]
  exact lpProj_eq_of_isMinOn (by norm_num) isUpperImageSlice_errataBall.convex hy₀_mem hy₀_min

private lemma subproblemDev_errataBall_zero :
    subproblemDev 2 errataBallSlice (WithLp.toLp 2 ![0, 0]) =
      WithLp.toLp 2 ![1 - √2 / 2, 1 - √2 / 2] := by
  rw [subproblemDev_def, subproblemSol_errataBall_zero, toLp_zero, sub_zero]

private lemma norm_subproblemDev_errataBall_zero :
    ‖subproblemDev 2 errataBallSlice (WithLp.toLp 2 ![0, 0])‖ = √2 - 1 := by
  have hgt := one_lt_sqrt_two; have hsq2 := sqrt_two_sq
  rw [subproblemDev_errataBall_zero]; exact norm_toLp_eq (by linarith) (by nlinarith)

/-- Inward subproblem cut normal at `![0, 0]` for `errataBallSlice`:
`subproblemNormal 2 errataBallSlice (WithLp.toLp 2 ![0, 0]) = ![√2 / 2, √2 / 2]`. -/
theorem subproblemNormal_errataBall_zero :
    subproblemNormal 2 errataBallSlice (WithLp.toLp 2 ![0, 0]) =
      WithLp.toLp 2 ![√2 / 2, √2 / 2] := by
  have hgt := one_lt_sqrt_two; have hsq2 := sqrt_two_sq
  have hsub : √2 - 1 ≠ 0 := by linarith
  rw [subproblemNormal_of_dev (by linarith : (0 : ℝ) < √2 - 1) subproblemDev_errataBall_zero
    (by nlinarith)]
  refine eq_toLp ?_ ?_ <;> [rw [toLp0]; rw [toLp1]] <;> (field_simp; nlinarith)

/-- The farthest vertex of `errataBallP0` from `errataBallSlice` is `![0, 0]`. -/
theorem argMaxVertex_errataBallP0 :
    argMaxVertex 2 errataBallSlice errataBallP0 = WithLp.toLp 2 ![0, 0] := by
  have hS := isUpperImageSlice_errataBall; have hgt := one_lt_sqrt_two
  have hp0 : ∀ p ∈ errataBallP0, 0 ≤ p 0 := fun p hp ↦ by
    have h := mem_halfspace_three errataBallP0_def (a := -1) (b := 0) (c := 0)
      (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
    linarith
  have hp1 : ∀ p ∈ errataBallP0, 0 ≤ p 1 := fun p hp ↦ by
    have h := mem_halfspace_three errataBallP0_def (a := 0) (b := -1) (c := 0)
      (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
    linarith
  have hv₀_ext : WithLp.toLp 2 ![0, 0] ∈ errataBallP0.extremePoints ℝ := by
    refine mem_extremePoints_of_unique_min (errataBallP0_def ▸ subset_convexHull ℝ _ (by simp))
      (fun p ↦ p 0 + p 1) (fun a b y z _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply]; ring)
      (fun p hp ↦ by rw [toLp0, toLp1, add_zero]; linarith [hp0 p hp, hp1 p hp])
      (fun p hp hle ↦ by
        rw [toLp0, toLp1, add_zero] at hle
        exact eq_toLp (by linarith [hp0 p hp, hp1 p hp]) (by linarith [hp0 p hp, hp1 p hp]))
  have hnz : lpNorm 2 (subproblemDev 2 errataBallSlice (WithLp.toLp 2 ![0, 0])) = √2 - 1 := by
    rw [lpNorm_two, norm_subproblemDev_errataBall_zero]
  refine argMaxVertex_eq_of_strict_max
    (S := {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]})
    (by rw [errataBallP0_def]; simp) hv₀_ext fun v hv hne ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [lpNorm_dev_zero_of_mem hS.isCompact four_zero_mem_errataBallSlice, hnz]; linarith
  · rw [lpNorm_dev_zero_of_mem hS.isCompact zero_four_mem_errataBallSlice, hnz]; linarith

/-- Exact Euclidean Hausdorff distance between `errataBallP0` and `errataBallSlice`:
`Metric.hausdorffDist errataBallP0 errataBallSlice = √2 - 1`. -/
theorem hausdorffDist_errataBallP0_slice_eq :
    Metric.hausdorffDist errataBallP0 errataBallSlice = √2 - 1 := by
  have hS := isUpperImageSlice_errataBall
  rw [← norm_argMaxVertex_two_eq_hausdorffDist isPolytope_errataBallP0 hS.isCompact hS.nonempty
      hS.convex errataBallSlice_subset_P0,
    argMaxVertex_errataBallP0, norm_subproblemDev_errataBall_zero]

/-- Feeding the inward subproblem normal `subproblemNormal 2 errataBallSlice (argMaxVertex ...)`
literally into `outerHalfspace` yields a halfspace containing all of `errataBallP0`. -/
theorem errataBallP0_subset_literalOuterHalfspace :
    errataBallP0 ⊆
      outerHalfspace
        (subproblemNormal 2 errataBallSlice (argMaxVertex 2 errataBallSlice errataBallP0))
        errataBallSlice := by
  rw [argMaxVertex_errataBallP0, subproblemNormal_errataBall_zero]
  have hS := isUpperImageSlice_errataBall
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√2 / 2, √2 / 2]
  have hsup : sSup ((inner ℝ w ·) '' errataBallSlice) = 2 * √2 := by
    refine le_antisymm (csSup_le (hS.nonempty.image _) ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [errataBallSlice_def] at ha
      have ha_le : a 0 + a 1 ≤ 4 := by
        have h := ha.2; rw [Set.mem_ofPred_eq, inner_toLp] at h; linarith
      dsimp only; rw [inner_toLp]
      have hsq : 0 ≤ √2 := by positivity
      nlinarith
    · have hbdd : BddAbove ((inner ℝ w ·) '' errataBallSlice) :=
        (hS.isCompact.image ((innerSL ℝ w).continuous : Continuous (inner ℝ w ·))).bddAbove
      have hmem := le_csSup hbdd ⟨WithLp.toLp 2 ![4, 0], four_zero_mem_errataBallSlice, rfl⟩
      have hval : inner ℝ w (WithLp.toLp 2 ![4, 0]) = 2 * √2 := by
        dsimp only [w]; rw [inner_toLp, toLp0, toLp1]; ring
      linarith
  intro y hy
  rw [mem_outerHalfspace_iff, hsup, inner_toLp]
  have hsq : 0 ≤ √2 := by positivity
  exact mem_halfspace_three errataBallP0_def (by rw [toLp0, toLp1]; nlinarith)
    (by rw [toLp0, toLp1]; nlinarith) (by rw [toLp0, toLp1]; nlinarith) hy

/-- Literal `outerHalfspace` update sequence starting from `errataBallP0` using the unmodified
subproblem normal `subproblemNormal 2 errataBallSlice (argMaxVertex 2 errataBallSlice P)`. -/
noncomputable def literalOuterSeq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
  Nat.rec errataBallP0 fun _ P ↦
    P ∩ outerHalfspace (subproblemNormal 2 errataBallSlice (argMaxVertex 2 errataBallSlice P))
      errataBallSlice

/-- Initial polytope of `ConvexVectorOpt.literalOuterSeq`. -/
@[simp] theorem literalOuterSeq_zero : literalOuterSeq 0 = errataBallP0 := rfl

/-- Step relation of `ConvexVectorOpt.literalOuterSeq`. -/
@[simp] theorem literalOuterSeq_succ (k : ℕ) :
    literalOuterSeq (k + 1) =
      literalOuterSeq k ∩
        outerHalfspace
          (subproblemNormal 2 errataBallSlice (argMaxVertex 2 errataBallSlice (literalOuterSeq k)))
          errataBallSlice := rfl

/-- Because the literal outer-normal cut at `errataBallP0` contains all of `errataBallP0`,
`ConvexVectorOpt.literalOuterSeq` remains stationary at `errataBallP0` for all `k`. -/
theorem literalOuterSeq_eq_P0 : ∀ k : ℕ, literalOuterSeq k = errataBallP0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [literalOuterSeq_succ, ih]
    exact Set.inter_eq_left.mpr errataBallP0_subset_literalOuterHalfspace

/-- Along `literalOuterSeq`, the one-step Hausdorff reduction at `k = 0` is `0`, strictly smaller
than `Metric.hausdorffDist (literalOuterSeq 0) errataBallSlice`. -/
theorem hausdorffDist_literalOuterSeq_zero_one_ne :
    Metric.hausdorffDist (literalOuterSeq 0) (literalOuterSeq 1) = 0 ∧
      Metric.hausdorffDist (literalOuterSeq 0) (literalOuterSeq 1) ≠
        Metric.hausdorffDist (literalOuterSeq 0) errataBallSlice := by
  have hgt := one_lt_sqrt_two
  rw [literalOuterSeq_eq_P0 0, literalOuterSeq_eq_P0 1, Metric.hausdorffDist_self_zero,
    hausdorffDist_errataBallP0_slice_eq]
  exact ⟨rfl, by linarith⟩

/-- `literalOuterSeq` is not an `$H(1, \mathrm{errataBallSlice})$`-sequence. -/
theorem not_isHSequence_literalOuterSeq :
    ¬ IsHSequence 1 errataBallSlice literalOuterSeq := by
  intro hH
  obtain ⟨_, _, hle⟩ := (isHSequence_iff.mp hH).2.2.2.2.2 0
  have hgt := one_lt_sqrt_two
  rw [literalOuterSeq_eq_P0 0, literalOuterSeq_eq_P0 1, Metric.hausdorffDist_self_zero,
    hausdorffDist_errataBallP0_slice_eq, one_mul] at hle
  linarith

/-- The Hausdorff error of `literalOuterSeq` does not converge to `0`. -/
theorem not_tendsto_literalOuterSeq :
    ¬ Filter.Tendsto (fun k ↦ Metric.hausdorffDist (literalOuterSeq k) errataBallSlice)
      Filter.atTop (𝓝 0) := by
  intro ht
  have hconst : (fun k ↦ Metric.hausdorffDist (literalOuterSeq k) errataBallSlice) =
      fun _ ↦ √2 - 1 := funext fun k ↦ by
    rw [literalOuterSeq_eq_P0 k, hausdorffDist_errataBallP0_slice_eq]
  rw [hconst, tendsto_const_nhds_iff] at ht
  linarith [one_lt_sqrt_two]

/-- `literalOuterSeq` does not satisfy the $O(k^{2/(1-q)})$ convergence rate for `q = 2`. -/
theorem not_isBigO_literalOuterSeq :
    ¬ ((fun k : ℕ ↦ Metric.hausdorffDist (literalOuterSeq k) errataBallSlice) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ))))) := by
  intro hO
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ))))
      Filter.atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]; congr 1; norm_num
  exact not_tendsto_literalOuterSeq (hO.trans_tendsto hpow)

/-- In contrast with `outerHalfspace`, the repaired inward cut `ConvexVectorOpt.subproblemCut`
strictly separates the vertex `![0, 0]` from `errataBallSlice`. -/
theorem zero_notMem_subproblemCut_errataBall :
    WithLp.toLp 2 ![0, 0] ∉ subproblemCut 2 errataBallSlice (WithLp.toLp 2 ![0, 0]) := by
  have hS := isUpperImageSlice_errataBall
  refine notMem_subproblemCut (p := 2) (by norm_num) hS.isCompact hS.nonempty hS.convex ?_
  intro hmem
  have hdist : Metric.infDist (WithLp.toLp 2 ![0, 0]) errataBallSlice = 0 :=
    Metric.infDist_zero_of_mem hmem
  have hdist2 : Metric.infDist (WithLp.toLp 2 ![0, 0]) errataBallSlice = √2 - 1 := by
    rw [infDist_eq_dist_lpProj_two hS.isCompact hS.nonempty, ← subproblemSol_def,
      subproblemSol_errataBall_zero]
    have hgt := one_lt_sqrt_two; have hsq2 := sqrt_two_sq
    exact dist_toLp_eq (by linarith) (by nlinarith)
  linarith [one_lt_sqrt_two]

/-- The repaired sequential sequence `seqNormMinSeq 2 errataBallSlice errataBallP0` achieves
strictly positive Hausdorff progress at step `0`. -/
theorem hausdorffDist_errataBallP0_seqNormMinSeq_one_pos :
    0 < Metric.hausdorffDist errataBallP0 (seqNormMinSeq 2 errataBallSlice errataBallP0 1) := by
  have hS := isUpperImageSlice_errataBall
  have hstep := seqNormMinSeq_hausdorffDist_step_eq_two hS.isCompact hS.nonempty hS.convex
    isPolytope_errataBallP0 errataBallSlice_subset_P0 0
  rw [seqNormMinSeq_zero] at hstep
  rw [hstep.1, hausdorffDist_errataBallP0_slice_eq]
  linarith [one_lt_sqrt_two]

end BallOuterNormalWitness

/-! ### 3. Counterexample to Support-Point Distinctness in Step 1 of `thm:batch-rate` -/

section BoxSupportPointWitness

/-- Nonnegative orthant ordering cone in `EuclideanSpace ℝ (Fin 2)` for the box CVOP instance. -/
def errataBoxC : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) := ProperCone.nonnegOrthant (Fin 2)
/-- Definitional equality for `ConvexVectorOpt.errataBoxC`. -/
lemma errataBoxC_def : errataBoxC = ProperCone.nonnegOrthant (Fin 2) := rfl

/-- Feasible box `[1, 3] × [1, 3]` in `EuclideanSpace ℝ (Fin 2)`. -/
def errataBoxX : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | (1 ≤ x 0 ∧ x 0 ≤ 3) ∧ (1 ≤ x 1 ∧ x 1 ≤ 3)}
/-- Definitional equality for `ConvexVectorOpt.errataBoxX`. -/
lemma errataBoxX_def :
    errataBoxX = {x : EuclideanSpace ℝ (Fin 2) | (1 ≤ x 0 ∧ x 0 ≤ 3) ∧ (1 ≤ x 1 ∧ x 1 ≤ 3)} := rfl

/-- Compact convex upper-image slice for the box CVOP instance. -/
noncomputable def errataBoxSlice : Set (EuclideanSpace ℝ (Fin 2)) :=
  upperImage errataBoxC errataBoxX id ∩ {y | inner ℝ (WithLp.toLp 2 ![1, 1]) y ≤ 6}
/-- Definitional equality for `ConvexVectorOpt.errataBoxSlice`. -/
lemma errataBoxSlice_def :
    errataBoxSlice =
      upperImage errataBoxC errataBoxX id ∩ {y | inner ℝ (WithLp.toLp 2 ![1, 1]) y ≤ 6} := rfl

/-- Initial polytope `conv{(0, 1), (1, 1/2), (1, 5), (5, 1)}` containing `errataBoxSlice`. -/
noncomputable def errataBoxP0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ
    ({WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1 / 2],
      WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]} :
      Set (EuclideanSpace ℝ (Fin 2)))
/-- Definitional equality for `ConvexVectorOpt.errataBoxP0`. -/
lemma errataBoxP0_def :
    errataBoxP0 =
      convexHull ℝ
        ({WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1 / 2],
          WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]} :
          Set (EuclideanSpace ℝ (Fin 2))) := rfl

private lemma mem_errataBoxSlice_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ errataBoxSlice ↔ 1 ≤ y 0 ∧ 1 ≤ y 1 ∧ y 0 + y 1 ≤ 6 := by
  rw [errataBoxSlice_def]
  constructor
  · rintro ⟨hy_up, hy_half⟩
    obtain ⟨x, hxX, hle⟩ := mem_upperImage_iff_exists_coneLe.mp hy_up
    rw [errataBoxC_def, coneLe_nonnegOrthant_iff] at hle
    rw [errataBoxX_def] at hxX; have hx := Set.mem_ofPred_eq.mp hxX
    rw [Set.mem_ofPred_eq, inner_toLp] at hy_half
    exact ⟨hx.1.1.trans (hle 0), hx.2.1.trans (hle 1), by linarith⟩
  · rintro ⟨hy0, hy1, hsum⟩
    refine ⟨mem_upperImage_iff_exists_coneLe.mpr ⟨WithLp.toLp 2 ![1, 1], ?_, ?_⟩, ?_⟩
    · rw [errataBoxX_def, Set.mem_ofPred_eq, toLp0, toLp1]; norm_num
    · rw [errataBoxC_def, coneLe_nonnegOrthant_iff]; intro i; fin_cases i <;> simp <;> linarith
    · rw [Set.mem_ofPred_eq, inner_toLp]; linarith

/-- The box CVOP instance `(errataBoxC, errataBoxX, id)` satisfies
`ConvexVectorOpt.StandingAssumptions`. -/
theorem standingAssumptions_errataBox :
    StandingAssumptions errataBoxC errataBoxX id := by
  rw [standingAssumptions_iff, errataBoxC_def]
  have hp0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hXclosed : IsClosed errataBoxX := by
    rw [errataBoxX_def]
    exact ((isClosed_le continuous_const hp0).inter (isClosed_le hp0 continuous_const)).inter
      ((isClosed_le continuous_const hp1).inter (isClosed_le hp1 continuous_const))
  have hXbound : errataBoxX ⊆ Metric.closedBall 0 5 := fun x hx ↦ by
    rw [errataBoxX_def, Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      norm_sq_pair]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hXconv : Convex ℝ errataBoxX := fun x hx y hy a b ha hb hab ↦ by
    rw [errataBoxX_def, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  have hXint : (interior errataBoxX).Nonempty := by
    refine ⟨WithLp.toLp 2 ![2, 2], interior_maximal (fun x hx ↦ ?_)
      (Metric.isOpen_ball (x := WithLp.toLp 2 ![2, 2]) (ε := 1))
      (Metric.mem_ball_self zero_lt_one)⟩
    rw [Metric.mem_ball] at hx; rw [errataBoxX_def, Set.mem_ofPred_eq]
    have h0 : |x 0 - 2| < 1 := by
      simpa [toLp0] using (abs_sub_le_dist x (WithLp.toLp 2 ![2, 2]) 0).trans_lt hx
    have h1 : |x 1 - 2| < 1 := by
      simpa [toLp1] using (abs_sub_le_dist x (WithLp.toLp 2 ![2, 2]) 1).trans_lt hx
    exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
  exact ⟨le_rfl, isCvopCone_nonnegOrthant (by norm_num),
    ⟨WithLp.toLp 2 ![2, 2], by rw [errataBoxX_def, Set.mem_ofPred_eq, toLp0, toLp1]; norm_num⟩,
    (isCompact_closedBall 0 5).of_isClosed_subset hXclosed hXbound, hXconv, hXint,
    continuous_id.continuousOn, isConeConvexOn_id _ _⟩

/-- `errataBoxP0` is a convex polytope. -/
theorem isPolytope_errataBoxP0 : Convex.IsPolytope errataBoxP0 := by
  rw [errataBoxP0_def]
  exact ⟨{WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1 / 2],
    WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]}, by simp⟩

private lemma mem_conv_box1_of_ineqs {y : EuclideanSpace ℝ (Fin 2)}
    (hy0 : 1 ≤ y 0) (hy_sum : y 0 + y 1 ≤ 6) (hy_bot : 3 ≤ 8 * y 1 - y 0) :
    y ∈ convexHull ℝ
      ({WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let μ₁ := 2 * (6 - (y 0 + y 1)) / 9; let μ₂ := (8 * y 1 - y 0 - 3) / 36
  let μ₃ := (y 0 - 1) / 4
  refine mem_convexHull_three (WithLp.toLp 2 ![1, 1 / 2]) (WithLp.toLp 2 ![1, 5])
    (WithLp.toLp 2 ![5, 1]) μ₁ μ₂ μ₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · dsimp [μ₁]; linarith
  · dsimp [μ₂]; linarith
  · dsimp [μ₃]; linarith
  · dsimp [μ₁, μ₂, μ₃]; ring
  · ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp [μ₁, μ₂, μ₃]; ring

/-- `errataBoxSlice` is contained in `errataBoxP0`. -/
theorem errataBoxSlice_subset_P0 : errataBoxSlice ⊆ errataBoxP0 := by
  intro y hy; obtain ⟨hy0, _, hsum⟩ := mem_errataBoxSlice_iff.mp hy
  have hsub : convexHull ℝ
      ({WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆ errataBoxP0 := by
    rw [errataBoxP0_def]; refine convexHull_mono fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  exact hsub (mem_conv_box1_of_ineqs hy0 hsum (by linarith [(mem_errataBoxSlice_iff.mp hy).2.1]))

/-- `errataBoxSlice` is a compact convex slice of `upperImage errataBoxC errataBoxX id` with
nonempty interior. -/
theorem isUpperImageSlice_errataBox :
    IsUpperImageSlice errataBoxC errataBoxX id errataBoxSlice := by
  rw [errataBoxSlice_def]
  refine isUpperImageSlice_of_subset standingAssumptions_errataBox isPolytope_errataBoxP0
    (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![2, 2]) (by norm_num : (0 : ℝ) < 1 / 2)
    errataBoxSlice_subset_P0 fun y hy ↦ ?_
  rw [Metric.mem_ball] at hy
  have h0 : |y 0 - 2| < 1 / 2 := by
    simpa [toLp0] using (abs_sub_le_dist y (WithLp.toLp 2 ![2, 2]) 0).trans_lt hy
  have h1 : |y 1 - 2| < 1 / 2 := by
    simpa [toLp1] using (abs_sub_le_dist y (WithLp.toLp 2 ![2, 2]) 1).trans_lt hy
  rw [← errataBoxSlice_def, mem_errataBoxSlice_iff]
  exact ⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h1).1],
    by linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).2]⟩

private lemma one_one_mem_errataBoxSlice : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ errataBoxSlice := by
  rw [mem_errataBoxSlice_iff, toLp0, toLp1]; norm_num

private lemma subproblemSol_errataBox_of_le {v : EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ a ∈ errataBoxSlice, dist v (WithLp.toLp 2 ![1, 1]) ^ 2 ≤ dist v a ^ 2) :
    subproblemSol 2 errataBoxSlice v = WithLp.toLp 2 ![1, 1] := by
  rw [subproblemSol_def]
  refine lpProj_eq_of_isMinOn (by norm_num) isUpperImageSlice_errataBox.convex
    one_one_mem_errataBoxSlice fun a ha ↦ ?_
  dsimp only [Set.mem_ofPred_eq]; rw [lpDist_two, lpDist_two]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (hmin a ha)

private lemma subproblemSol_errataBox_b0 :
    subproblemSol 2 errataBoxSlice (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![1, 1] :=
  subproblemSol_errataBox_of_le fun a ha ↦ by
    obtain ⟨ha0, _, _⟩ := mem_errataBoxSlice_iff.mp ha
    rw [dist_sq_pair, dist_sq_pair, toLp0, toLp1, toLp0, toLp1]; nlinarith

private lemma subproblemSol_errataBox_b1 :
    subproblemSol 2 errataBoxSlice (WithLp.toLp 2 ![1, 1 / 2]) = WithLp.toLp 2 ![1, 1] :=
  subproblemSol_errataBox_of_le fun a ha ↦ by
    obtain ⟨_, ha1, _⟩ := mem_errataBoxSlice_iff.mp ha
    rw [dist_sq_pair, dist_sq_pair, toLp0, toLp1, toLp0, toLp1]; nlinarith

private lemma errataBoxP0_ineqs {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ errataBoxP0) :
    0 ≤ p 0 ∧ 2 ≤ p 0 + 2 * p 1 ∧ -1 ≤ 4 * p 0 - p 1 ∧
      p 0 + p 1 ≤ 6 ∧ 3 ≤ 8 * p 1 - p 0 := by
  have h1 := mem_halfspace_four errataBoxP0_def (a := -1) (b := 0) (c := 0)
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1])
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
  have h2 := mem_halfspace_four errataBoxP0_def (a := -1) (b := -2) (c := -2)
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1])
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
  have h3 := mem_halfspace_four errataBoxP0_def (a := -4) (b := 1) (c := 1)
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1])
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
  have h4 := mem_halfspace_four errataBoxP0_def (a := 1) (b := 1) (c := 6)
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1])
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
  have h5 := mem_halfspace_four errataBoxP0_def (a := 1) (b := -8) (c := -3)
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1])
    (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma subproblemDev_errataBox_b0 :
    subproblemDev 2 errataBoxSlice (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![1, 0] := by
  rw [subproblemDev_def, subproblemSol_errataBox_b0, toLp_sub]; norm_num

private lemma subproblemNormal_errataBox_b0 :
    subproblemNormal 2 errataBoxSlice (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![1, 0] := by
  rw [subproblemNormal_of_dev zero_lt_one subproblemDev_errataBox_b0 (by norm_num)]; norm_num

private lemma subproblemDev_errataBox_b1 :
    subproblemDev 2 errataBoxSlice (WithLp.toLp 2 ![1, 1 / 2]) = WithLp.toLp 2 ![0, 1 / 2] := by
  rw [subproblemDev_def, subproblemSol_errataBox_b1, toLp_sub]; norm_num

private lemma subproblemNormal_errataBox_b1 :
    subproblemNormal 2 errataBoxSlice (WithLp.toLp 2 ![1, 1 / 2]) = WithLp.toLp 2 ![0, 1] := by
  rw [subproblemNormal_of_dev (by norm_num : (0 : ℝ) < 1 / 2) subproblemDev_errataBox_b1
    (by norm_num)]
  norm_num

private lemma b2_mem_errataBoxSlice : WithLp.toLp 2 ![1, 5] ∈ errataBoxSlice := by
  rw [mem_errataBoxSlice_iff, toLp0, toLp1]; norm_num

private lemma b3_mem_errataBoxSlice : WithLp.toLp 2 ![5, 1] ∈ errataBoxSlice := by
  rw [mem_errataBoxSlice_iff, toLp0, toLp1]; norm_num

private lemma lpNorm_dev_b0_eq :
    lpNorm 2 (subproblemDev 2 errataBoxSlice (WithLp.toLp 2 ![0, 1])) = 1 := by
  rw [lpNorm_two, subproblemDev_errataBox_b0]; exact norm_toLp_eq zero_le_one (by norm_num)

private lemma lpNorm_dev_b1_eq :
    lpNorm 2 (subproblemDev 2 errataBoxSlice (WithLp.toLp 2 ![1, 1 / 2])) = 1 / 2 := by
  rw [lpNorm_two, subproblemDev_errataBox_b1]; exact norm_toLp_eq (by norm_num) (by norm_num)

/-- At step `k = 0`, the sequential algorithm selects vertex `![0, 1]` on `errataBoxP0`. -/
theorem argMaxVertex_errataBox_zero :
    argMaxVertex 2 errataBoxSlice (seqNormMinSeq 2 errataBoxSlice errataBoxP0 0) =
      WithLp.toLp 2 ![0, 1] := by
  rw [seqNormMinSeq_zero]
  have hS := isUpperImageSlice_errataBox
  have hb₀_ext : WithLp.toLp 2 ![0, 1] ∈ errataBoxP0.extremePoints ℝ := by
    refine mem_extremePoints_of_unique_min (errataBoxP0_def ▸ subset_convexHull ℝ _ (by simp))
      (fun p ↦ p 0) (fun a b y z _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply])
      (fun p hp ↦ by rw [toLp0]; exact (errataBoxP0_ineqs hp).1)
      (fun p hp hp_le ↦ by
        have hineq := errataBoxP0_ineqs hp; rw [toLp0] at hp_le
        exact eq_toLp (le_antisymm hp_le hineq.1) (by linarith [hineq.2.1, hineq.2.2.1]))
  refine argMaxVertex_eq_of_strict_max
    (S := {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1 / 2],
      WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]})
    (by rw [errataBoxP0_def]; simp) hb₀_ext fun v hv hne ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [lpNorm_dev_b0_eq, lpNorm_dev_b1_eq]; norm_num
  · rw [lpNorm_dev_zero_of_mem hS.isCompact b2_mem_errataBoxSlice, lpNorm_dev_b0_eq]; norm_num
  · rw [lpNorm_dev_zero_of_mem hS.isCompact b3_mem_errataBoxSlice, lpNorm_dev_b0_eq]; norm_num

private lemma seqNormMinSeq_errataBox_one_eq :
    seqNormMinSeq 2 errataBoxSlice errataBoxP0 1 =
      convexHull ℝ
        ({WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  have hS := isUpperImageSlice_errataBox
  have hb₀_not : WithLp.toLp 2 ![0, 1] ∉ errataBoxSlice := by
    rw [mem_errataBoxSlice_iff, toLp0]; norm_num
  have hnot_sub : ¬ errataBoxP0 ⊆ errataBoxSlice := fun hsub ↦
    hb₀_not (hsub (by rw [errataBoxP0_def]; exact subset_convexHull ℝ _ (by simp)))
  have hstep1 : seqNormMinSeq 2 errataBoxSlice errataBoxP0 1 =
      errataBoxP0 ∩ subproblemCut 2 errataBoxSlice (WithLp.toLp 2 ![0, 1]) := by
    classical
    rw [seqNormMinSeq_succ, seqNormMinSeq_zero, seqNormMinStep_def]
    simp only [hnot_sub, ↓reduceIte]
    rw [← seqNormMinSeq_zero 2 errataBoxSlice errataBoxP0, argMaxVertex_errataBox_zero]
  have hcut : subproblemCut 2 errataBoxSlice (WithLp.toLp 2 ![0, 1]) =
      {y : EuclideanSpace ℝ (Fin 2) | 1 ≤ y 0} := by
    have hinf : sInf ((inner ℝ (subproblemNormal 2 errataBoxSlice (WithLp.toLp 2 ![0, 1])) ·) ''
        errataBoxSlice) = 1 := by
      rw [sInf_inner_subproblemNormal_eq (by norm_num) hS.isCompact hS.nonempty hS.convex hb₀_not,
        subproblemNormal_errataBox_b0, subproblemSol_errataBox_b0, inner_toLp, toLp0, toLp1]
      norm_num
    ext y
    rw [mem_subproblemCut_iff, hinf, subproblemNormal_errataBox_b0, inner_toLp, Set.mem_ofPred_eq]
    simp only [zero_mul, add_zero, one_mul]
  rw [hstep1, hcut]
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hyP0, hycut⟩; rw [Set.mem_ofPred_eq] at hycut
    have hineq := errataBoxP0_ineqs hyP0
    exact mem_conv_box1_of_ineqs hycut hineq.2.2.2.1 hineq.2.2.2.2
  · refine convexHull_min (fun x hx ↦ ⟨?_, ?_⟩)
      (isPolytope_errataBoxP0.convex.inter ((convex_Ici (1 : ℝ)).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap))
    · rw [errataBoxP0_def]; refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    · rcases hx with rfl | rfl | rfl
      · rw [Set.mem_ofPred_eq, toLp0]
      · rw [Set.mem_ofPred_eq, toLp0]
      · rw [Set.mem_ofPred_eq, toLp0]; norm_num

/-- At step `k = 1`, the sequential algorithm selects vertex `![1, 1 / 2]` on
`seqNormMinSeq 2 errataBoxSlice errataBoxP0 1`. -/
theorem argMaxVertex_errataBox_one :
    argMaxVertex 2 errataBoxSlice (seqNormMinSeq 2 errataBoxSlice errataBoxP0 1) =
      WithLp.toLp 2 ![1, 1 / 2] := by
  have hS := isUpperImageSlice_errataBox
  have hP1 := seqNormMinSeq_errataBox_one_eq
  have hP1_ineqs : ∀ p ∈ seqNormMinSeq 2 errataBoxSlice errataBoxP0 1,
      1 ≤ p 0 ∧ 1 / 2 ≤ p 1 ∧ 3 ≤ 8 * p 1 - p 0 := fun p hp ↦ by
    have h1 := mem_halfspace_three hP1 (a := -1) (b := 0) (c := -1)
      (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
    have h2 := mem_halfspace_three hP1 (a := 0) (b := -1) (c := -1 / 2)
      (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
    have h3 := mem_halfspace_three hP1 (a := 1) (b := -8) (c := -3)
      (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) (by norm_num [toLp0, toLp1]) hp
    exact ⟨by linarith, by linarith, by linarith⟩
  have hb₁_ext : WithLp.toLp 2 ![1, 1 / 2] ∈
      (seqNormMinSeq 2 errataBoxSlice errataBoxP0 1).extremePoints ℝ := by
    refine mem_extremePoints_of_unique_min (hP1 ▸ subset_convexHull ℝ _ (by simp))
      (fun p ↦ p 1) (fun a b y z _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply])
      (fun p hp ↦ by rw [toLp1]; exact (hP1_ineqs p hp).2.1)
      (fun p hp hp_le ↦ by
        have hineq := hP1_ineqs p hp; rw [toLp1] at hp_le
        exact eq_toLp (by linarith [hineq.1, hineq.2.2]) (le_antisymm hp_le hineq.2.1))
  refine argMaxVertex_eq_of_strict_max
    (S := {WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, 5], WithLp.toLp 2 ![5, 1]})
    (by rw [hP1]; simp) hb₁_ext fun v hv hne ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [lpNorm_dev_zero_of_mem hS.isCompact b2_mem_errataBoxSlice, lpNorm_dev_b1_eq]; norm_num
  · rw [lpNorm_dev_zero_of_mem hS.isCompact b3_mem_errataBoxSlice, lpNorm_dev_b1_eq]; norm_num

/-- On the box CVOP instance, iterations `k = 0` and `k = 1` produce distinct cut normals
(`![1, 0]` and `![0, 1]`) yet share the exact same support point `![1, 1] ∈ errataBoxSlice`. -/
theorem errataBox_support_point_repeats :
    subproblemSol 2 errataBoxSlice
        (argMaxVertex 2 errataBoxSlice (seqNormMinSeq 2 errataBoxSlice errataBoxP0 0)) =
        WithLp.toLp 2 ![1, 1] ∧
      subproblemSol 2 errataBoxSlice
        (argMaxVertex 2 errataBoxSlice (seqNormMinSeq 2 errataBoxSlice errataBoxP0 1)) =
        WithLp.toLp 2 ![1, 1] ∧
      subproblemNormal 2 errataBoxSlice
        (argMaxVertex 2 errataBoxSlice (seqNormMinSeq 2 errataBoxSlice errataBoxP0 0)) ≠
        subproblemNormal 2 errataBoxSlice
          (argMaxVertex 2 errataBoxSlice (seqNormMinSeq 2 errataBoxSlice errataBoxP0 1)) := by
  rw [argMaxVertex_errataBox_zero, argMaxVertex_errataBox_one,
    subproblemSol_errataBox_b0, subproblemSol_errataBox_b1,
    subproblemNormal_errataBox_b0, subproblemNormal_errataBox_b1]
  refine ⟨rfl, rfl, fun h ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  rw [toLp0, toLp0] at h0; norm_num at h0

end BoxSupportPointWitness

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
