module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.TransformOperators

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Orthogonal Intertwiner Between Boosted Plane Pencils and `stdXiKAt`

This module constructs the orthogonal intertwiner and isometric parametrization on `stdXiKAt` used
in the Tonelli formal duality proof for `R_α` and `R_α^*` in Section 3 of Datta, Deshmukh, and
Kumar (`arXiv:2610.39502v1`), in Lean with standard axioms:

1. **Parametrization of `stdXiKAt m (d + 1) hk h`**: `stdPlanePoint` and `stdXiKAtIsoParamD`,
   yielding the polar formula `eWeightedKPlaneTransform_stdXiKAt`.
2. **Bispherical boost target and `O(m + 1)` intertwiner**: `dualTargetVec`,
   `distOriginXiK_and_hypDist_boostTo_dualTargetVec`, `exists_orth_intertwiner_boostTo_stdXiK`,
   and the Haar integral equality `lintegral_orth_boostTo_eq_stdXiKAt`.

## Main declarations

* `Papers.arxiv_2610_39502.orthActHyp`, `Papers.arxiv_2610_39502.stdPlanePoint`,
  `Papers.arxiv_2610_39502.eWeightedKPlaneTransform_stdXiKAt`.
* `Papers.arxiv_2610_39502.dualTargetVec`, `Papers.arxiv_2610_39502.hypTime_dualTargetVec`,
  `Papers.arxiv_2610_39502.distOriginXiK_and_hypDist_boostTo_dualTargetVec`,
  `Papers.arxiv_2610_39502.lintegral_orth_boostTo_eq_stdXiKAt`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, Proposition 3.7
  `\label{FormalDualProposition}`, lines 268–303): geometric and orthogonal-group intertwiner
  supporting Tonelli duality.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Orthogonal Action and Isometric Parametrization of `stdXiKAt` -/

/-- Orthogonal group `O(m + 1)` action on `HypSpace m` via `LorentzGroup.ofOrthogonal`. -/
def orthActHyp {m : ℕ} (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (x : HypSpace m) : HypSpace m :=
  LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • x

theorem orthActHyp_def {m : ℕ} (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (x : HypSpace m) :
    orthActHyp Q x =
      LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • x := by rfl

theorem ofWithMetric_orthActHyp {m : ℕ} (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (x : HypSpace m) :
    (orthActHyp Q x).ofWithMetric =
      MeasureTheory.orthToLinearIsometryEquiv Q x.ofWithMetric :=
  LorentzGroup.ofOrthogonal_smul (MeasureTheory.orthToLinearIsometryEquiv Q) x

theorem orthActHyp_mul {m : ℕ} (P R : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (x : HypSpace m) :
    orthActHyp (P * R) x = orthActHyp P (orthActHyp R x) := by
  rw [orthActHyp_def, orthActHyp_def, orthActHyp_def, map_mul, ofOrthogonal_mul, mul_smul]

@[continuity, fun_prop]
theorem continuous_orthActHyp (m : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × HypSpace m ↦
      orthActHyp p.1 p.2) := by
  have heq : (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × HypSpace m ↦
      orthActHyp p.1 p.2) =
      fun p ↦ WithMetric.toWithMetric (hypMetric m)
        ((MeasureTheory.orthToLinearIsometryEquiv p.1) p.2.ofWithMetric) :=
    funext fun ⟨Q, x⟩ ↦ WithMetric.ofWithMetric_injective (ofWithMetric_orthActHyp Q x)
  rw [heq]
  exact WithMetric.continuous_toWithMetric.comp
    (((MeasureTheory.continuous_orthToLinearIsometryEquiv (m + 1)).comp continuous_fst).clm_apply
      (WithMetric.continuous_ofWithMetric.comp continuous_snd))

/-- Orthogonal-complement component of `stdNormalDir m k hk` in `ℝ^{m + 1 - k}` under
`splitEquiv`. -/
def stdOrthUnitVec (m k : ℕ) (hk : k ≤ m) : EuclideanSpace ℝ (Fin (m + 1 - k)) :=
  (splitEquiv m k hk (stdNormalDir m k hk)).snd

theorem stdOrthUnitVec_def (m k : ℕ) (hk : k ≤ m) :
    stdOrthUnitVec m k hk = (splitEquiv m k hk (stdNormalDir m k hk)).snd := by rfl

private lemma splitEquiv_symm_stdOrthUnitVec (m k : ℕ) (hk : k ≤ m) :
    (splitEquiv m k hk).symm (WithLp.toLp 2 (0, stdOrthUnitVec m k hk)) =
      stdNormalDir m k hk := by
  have hfst : (splitEquiv m k hk (stdNormalDir m k hk)).fst = 0 :=
    (splitEquiv_fst_eq_zero_iff hk _).mpr (stdNormalDir_mem_orth m k hk)
  have hpair : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), stdOrthUnitVec m k hk) =
      splitEquiv m k hk (stdNormalDir m k hk) :=
    WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
  rw [hpair, (splitEquiv m k hk).symm_apply_apply]

private lemma norm_stdOrthUnitVec (m k : ℕ) (hk : k ≤ m) :
    ‖stdOrthUnitVec m k hk‖ = 1 := by
  have h := congrArg norm (splitEquiv_symm_stdOrthUnitVec m k hk)
  rw [(splitEquiv m k hk).symm.norm_map, stdNormalDir_norm,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, WithLp.prod_norm_sq_eq_of_L2] at h
  change ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 + ‖stdOrthUnitVec m k hk‖ ^ 2 = 1 at h
  rw [norm_zero, sq, zero_mul, zero_add] at h
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (stdOrthUnitVec m k hk)])

private def stdOrthUnit (m k : ℕ) (hk : k ≤ m) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1 :=
  ⟨stdOrthUnitVec m k hk, by rw [mem_sphere_zero_iff_norm, norm_stdOrthUnitVec]⟩

/-- Geodesic polar point on `stdXiKAt m k hk h` at distance `t` from its foot in direction `ζ`. -/
def stdPlanePoint {m k : ℕ} (hk : k ≤ m) (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m)
    ((splitEquiv m k hk).symm
      (WithLp.toLp 2 (Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k)),
        (Real.cosh t * Real.sinh h) • stdOrthUnitVec m k hk)))

theorem stdPlanePoint_def {m k : ℕ} (hk : k ≤ m) (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    stdPlanePoint hk h t ζ =
      WithMetric.toWithMetric (hypMetric m)
        ((splitEquiv m k hk).symm
          (WithLp.toLp 2 (Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k)),
            (Real.cosh t * Real.sinh h) • stdOrthUnitVec m k hk))) := by rfl

@[continuity, fun_prop]
theorem continuous_stdPlanePoint (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun p : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      stdPlanePoint hk p.1.1 p.1.2 p.2) := by
  refine WithMetric.continuous_toWithMetric.comp ((splitEquiv m k hk).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp ?_))
  exact ((Real.continuous_sinh.comp (continuous_snd.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).prodMk
    (((Real.continuous_cosh.comp (continuous_snd.comp continuous_fst)).mul
      (Real.continuous_sinh.comp (continuous_fst.comp continuous_fst))).smul continuous_const)

private lemma hypTime_smul_stdNormalDir (m k : ℕ) (hk : k ≤ m) (h : ℝ) :
    hypTime (Real.sinh h • stdNormalDir m k hk) = Real.cosh h := by
  rw [hypTime_def, norm_smul, stdNormalDir_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hid : 1 + Real.sinh h ^ 2 = Real.cosh h ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq h]
  rw [hid, Real.sqrt_sq (Real.cosh_pos h).le]

private def stdXiKAtIsoRawD {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ)
    (z : HypSpace d) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m)
    ((splitEquiv m (d + 1) hk).symm
      (WithLp.toLp 2 (z.ofWithMetric,
        (hypTime z.ofWithMetric * Real.sinh h) • stdOrthUnitVec m (d + 1) hk)))

private lemma hypTime_stdXiKAtIsoRawD {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ)
    (z : HypSpace d) :
    hypTime (stdXiKAtIsoRawD hk h z).ofWithMetric =
      hypTime z.ofWithMetric * Real.cosh h := by
  dsimp only [stdXiKAtIsoRawD]
  rw [WithMetric.ofWithMetric_toWithMetric, hypTime_def, (splitEquiv m (d + 1) hk).symm.norm_map]
  have hnsq : ‖WithLp.toLp 2 (z.ofWithMetric,
      (hypTime z.ofWithMetric * Real.sinh h) • stdOrthUnitVec m (d + 1) hk)‖ ^ 2 =
      ‖z.ofWithMetric‖ ^ 2 + (hypTime z.ofWithMetric * Real.sinh h) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.ofWithMetric‖ ^ 2 +
      ‖(hypTime z.ofWithMetric * Real.sinh h) • stdOrthUnitVec m (d + 1) hk‖ ^ 2 = _
    rw [norm_smul, norm_stdOrthUnitVec, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnsq]
  have hid : 1 + (‖z.ofWithMetric‖ ^ 2 + (hypTime z.ofWithMetric * Real.sinh h) ^ 2) =
      (hypTime z.ofWithMetric * Real.cosh h) ^ 2 := by
    have h1 := hypTime_sq z.ofWithMetric
    have h2 := Real.cosh_sq_sub_sinh_sq h
    linear_combination -h1 - (hypTime z.ofWithMetric ^ 2) * h2
  rw [hid, Real.sqrt_sq (mul_pos (hypTime_pos _) (Real.cosh_pos h)).le]

private lemma stdXiKAtIsoRawD_mem {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ)
    (z : HypSpace d) :
    stdXiKAtIsoRawD hk h z ∈ xiKSet (stdXiKAt m (d + 1) hk h) := by
  rw [mem_xiKSet_iff, xiK_eq_span_originFoot_sup_slice, xiKSlice_stdXiKAt]
  have hfoot : hypLift (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric =
      (Real.cosh h,
        (splitEquiv m (d + 1) hk).symm
          (WithLp.toLp 2 (0, Real.sinh h • stdOrthUnitVec m (d + 1) hk))) := by
    refine Prod.ext ?_ ?_
    · rw [hypLift_fst, originFoot_stdXiKAt_ofWithMetric, hypTime_smul_stdNormalDir]
    · rw [hypLift_snd, originFoot_stdXiKAt_ofWithMetric, ← splitEquiv_symm_stdOrthUnitVec,
        ← map_smul]
      congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
  let u := (splitEquiv m (d + 1) hk).symm (WithLp.toLp 2 (z.ofWithMetric, 0))
  have hu : u ∈ stdSubspace m (d + 1) hk := by
    rw [← splitEquiv_snd_eq_zero_iff hk]; dsimp only [u]
    rw [(splitEquiv m (d + 1) hk).apply_symm_apply]; rfl
  have heq : hypLift (stdXiKAtIsoRawD hk h z).ofWithMetric =
      hypTime z.ofWithMetric • hypLift (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric +
        ((0 : ℝ), u) := by
    refine Prod.ext ?_ ?_
    · rw [hypLift_fst, hypTime_stdXiKAtIsoRawD, hfoot, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        add_zero]
    · rw [hypLift_snd, hfoot, Prod.snd_add, Prod.smul_snd]
      dsimp only [stdXiKAtIsoRawD, u]
      rw [WithMetric.ofWithMetric_toWithMetric, ← map_smul, ← map_add]
      congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [smul_smul]
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_sup_right ⟨u, hu, rfl⟩)

private def stdXiKAtIsoParamD {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ) :
    HypSpace d ≃ₜ {x : HypSpace m // x ∈ xiKSet (stdXiKAt m (d + 1) hk h)} where
  toFun z := ⟨stdXiKAtIsoRawD hk h z, stdXiKAtIsoRawD_mem hk h z⟩
  invFun y := WithMetric.toWithMetric (hypMetric d) (splitEquiv m (d + 1) hk y.1.ofWithMetric).fst
  left_inv z := by
    apply WithMetric.ofWithMetric_injective
    dsimp only [stdXiKAtIsoRawD]
    rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric,
      (splitEquiv m (d + 1) hk).apply_symm_apply]
    rfl
  right_inv y := by
    apply Subtype.ext; apply WithMetric.ofWithMetric_injective
    have hy := mem_xiKSet_iff.mp y.2
    rw [xiK_eq_span_originFoot_sup_slice, xiKSlice_stdXiKAt] at hy
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨u, hu, rfl⟩ := hw₂
    have hfst_eq : hypTime y.1.ofWithMetric = a * Real.cosh h := by
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, LinearMap.inr_apply, add_zero,
        hypLift_fst, originFoot_stdXiKAt_ofWithMetric, hypTime_smul_stdNormalDir] using
        (congrArg Prod.fst hsum).symm
    have ha_pos : 0 < a :=
      pos_of_mul_pos_left (hfst_eq ▸ hypTime_pos y.1.ofWithMetric) (Real.cosh_pos h).le
    have hsnd_eq : y.1.ofWithMetric = (a * Real.sinh h) • stdNormalDir m (d + 1) hk + u := by
      simpa only [Prod.snd_add, Prod.smul_snd, LinearMap.inr_apply, hypLift_snd,
        originFoot_stdXiKAt_ofWithMetric, smul_smul] using (congrArg Prod.snd hsum).symm
    have hsplit_y : splitEquiv m (d + 1) hk y.1.ofWithMetric =
        WithLp.toLp 2 ((splitEquiv m (d + 1) hk u).fst,
          (a * Real.sinh h) • stdOrthUnitVec m (d + 1) hk) := by
      rw [hsnd_eq, map_add, map_smul, ← splitEquiv_symm_stdOrthUnitVec,
        (splitEquiv m (d + 1) hk).apply_symm_apply]
      have hu_snd : (splitEquiv m (d + 1) hk u).snd = 0 :=
        (splitEquiv_snd_eq_zero_iff hk u).mpr hu
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (a * Real.sinh h) • (0 : EuclideanSpace ℝ (Fin (d + 1))) +
          (splitEquiv m (d + 1) hk u).fst = (splitEquiv m (d + 1) hk u).fst
        simp
      · change (a * Real.sinh h) • stdOrthUnitVec m (d + 1) hk +
          (splitEquiv m (d + 1) hk u).snd = (a * Real.sinh h) • stdOrthUnitVec m (d + 1) hk
        rw [hu_snd, add_zero]
    set v := (splitEquiv m (d + 1) hk u).fst
    have ha_eq : hypTime v = a := by
      have hysq := hypTime_sq y.1.ofWithMetric
      rw [hfst_eq, mul_pow, ← (splitEquiv m (d + 1) hk).norm_map y.1.ofWithMetric, hsplit_y,
        WithLp.prod_norm_sq_eq_of_L2] at hysq
      have hns : ‖(WithLp.toLp 2 (v, (a * Real.sinh h) • stdOrthUnitVec m (d + 1) hk)).fst‖ ^ 2 +
          ‖(WithLp.toLp 2 (v, (a * Real.sinh h) • stdOrthUnitVec m (d + 1) hk)).snd‖ ^ 2 =
          ‖v‖ ^ 2 + (a * Real.sinh h) ^ 2 := by
        change ‖v‖ ^ 2 + ‖(a * Real.sinh h) • stdOrthUnitVec m (d + 1) hk‖ ^ 2 = _
        rw [norm_smul, norm_stdOrthUnitVec, mul_one, Real.norm_eq_abs, sq_abs]
      rw [hns] at hysq
      have ha_sq : 1 + ‖v‖ ^ 2 = a ^ 2 := by
        linear_combination -hysq + a ^ 2 * Real.cosh_sq_sub_sinh_sq h
      rw [hypTime_def, ha_sq, Real.sqrt_sq ha_pos.le]
    dsimp only [stdXiKAtIsoRawD]
    rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric]
    have hfst_y : (splitEquiv m (d + 1) hk y.1.ofWithMetric).fst = v := by rw [hsplit_y]; rfl
    rw [hfst_y, ha_eq, ← hsplit_y, (splitEquiv m (d + 1) hk).symm_apply_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk (WithMetric.continuous_toWithMetric.comp
      ((splitEquiv m (d + 1) hk).symm.continuous.comp
        ((WithLp.prod_continuous_toLp 2 _ _).comp ?_))) _
    exact WithMetric.continuous_ofWithMetric.prodMk
      (((contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).mul
        continuous_const).smul continuous_const)
  continuous_invFun :=
    WithMetric.continuous_toWithMetric.comp
      ((WithLp.prod_continuous_ofLp 2 _ _).fst.comp ((splitEquiv m (d + 1) hk).continuous.comp
        (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val)))

private lemma hypDist_stdXiKAtIsoParamD {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ)
    (x y : HypSpace d) :
    hypDist (stdXiKAtIsoParamD hk h x).1 (stdXiKAtIsoParamD hk h y).1 = hypDist x y := by
  refine Real.cosh_injOn (hypDist_nonneg _ _) (hypDist_nonneg _ _) ?_
  change Real.cosh (hypDist (stdXiKAtIsoRawD hk h x) (stdXiKAtIsoRawD hk h y)) =
    Real.cosh (hypDist x y)
  rw [cosh_hypDist_eq, cosh_hypDist_eq, hypTime_stdXiKAtIsoRawD, hypTime_stdXiKAtIsoRawD]
  have hin : ⟪(stdXiKAtIsoRawD hk h x).ofWithMetric,
      (stdXiKAtIsoRawD hk h y).ofWithMetric⟫_ℝ =
      ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ +
        (hypTime x.ofWithMetric * Real.sinh h) * (hypTime y.ofWithMetric * Real.sinh h) := by
    dsimp only [stdXiKAtIsoRawD]
    rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric,
      (splitEquiv m (d + 1) hk).symm.inner_map_map, WithLp.prod_inner_apply]
    change ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ +
      ⟪(hypTime x.ofWithMetric * Real.sinh h) • stdOrthUnitVec m (d + 1) hk,
        (hypTime y.ofWithMetric * Real.sinh h) • stdOrthUnitVec m (d + 1) hk⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_stdOrthUnitVec, one_pow, mul_one]
  rw [hin]
  linear_combination (hypTime x.ofWithMetric * hypTime y.ofWithMetric) * Real.cosh_sq_sub_sinh_sq h

private lemma stdXiKAtIsoParamD_hypOrigin {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ) :
    (stdXiKAtIsoParamD hk h (hypOrigin d)).1 = originFoot (stdXiKAt m (d + 1) hk h) := by
  apply WithMetric.ofWithMetric_injective
  change (stdXiKAtIsoRawD hk h (hypOrigin d)).ofWithMetric = _
  dsimp only [stdXiKAtIsoRawD]
  rw [WithMetric.ofWithMetric_toWithMetric, ofWithMetric_hypOrigin, hypTime_zero,
    one_mul, originFoot_stdXiKAt_ofWithMetric, ← splitEquiv_symm_stdOrthUnitVec, ← map_smul]
  congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp

private lemma stdXiKAtIsoParamD_hypPolarAt {m d : ℕ} (hk : d + 1 ≤ m) (h t : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (stdXiKAtIsoParamD hk h (hypPolarAt (hypOrigin d) t ω)).1 =
      stdPlanePoint hk h t ω := by
  rw [hypPolarAt_hypOrigin]
  apply WithMetric.ofWithMetric_injective
  change (stdXiKAtIsoRawD hk h (hypPolarOrigin t ω)).ofWithMetric = _
  dsimp only [stdXiKAtIsoRawD, stdPlanePoint]
  rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric,
    hypTime_hypPolarOrigin, ofWithMetric_hypPolarOrigin]

private lemma eWeightedKPlaneTransform_stdXiKAt_integrand {m d : ℕ} (hk : d + 1 ≤ m)
    (α h t : ℝ) (ht : 0 < t) (G : HypSpace m → ℝ≥0∞)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    G (stdXiKAtIsoParamD hk h (hypPolarAt (hypOrigin d) t ω)).1 *
      ENNReal.ofReal
        (Real.sinh (hypDist (stdXiKAtIsoParamD hk h (hypPolarAt (hypOrigin d) t ω)).1
          (originFoot (stdXiKAt m (d + 1) hk h))) ^ (α - ((d + 1 : ℕ) : ℝ))) =
    G (stdPlanePoint hk h t ω) * ENNReal.ofReal (Real.sinh t ^ (α - ((d + 1 : ℕ) : ℝ))) := by
  have hd : hypDist (stdXiKAtIsoParamD hk h (hypPolarAt (hypOrigin d) t ω)).1
      (originFoot (stdXiKAt m (d + 1) hk h)) = t := by
    rw [← stdXiKAtIsoParamD_hypOrigin hk h, hypDist_stdXiKAtIsoParamD, hypDist_comm,
      hypPolarAt_hypOrigin, hypDist_hypOrigin_hypPolarOrigin ht.le]
  rw [hd, stdXiKAtIsoParamD_hypPolarAt hk h t ω]

private lemma eWeightedKPlaneTransform_stdXiKAt_sphere {m d : ℕ} (hk : d + 1 ≤ m)
    (α h t : ℝ) (ht : 0 < t) {G : HypSpace m → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (fun x ↦ G x * ENNReal.ofReal
          (Real.sinh (hypDist x (originFoot (stdXiKAt m (d + 1) hk h))) ^
            (α - ((d + 1 : ℕ) : ℝ))))
          (stdXiKAtIsoParamD hk h (hypPolarAt (hypOrigin d) t ω)).1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) *
      ENNReal.ofReal (Real.sinh t ^ d) =
    (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        G (stdPlanePoint hk h t ζ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) *
      ENNReal.ofReal (Real.sinh t ^ (α - 1)) := by
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hmG : Measurable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      G (stdPlanePoint hk h t ζ)) :=
    hG.comp ((continuous_stdPlanePoint m (d + 1) hk).comp
      ((continuous_const (y := (h, t))).prodMk continuous_id)).measurable
  have hrpow : ENNReal.ofReal (Real.sinh t ^ (α - ((d + 1 : ℕ) : ℝ))) *
      ENNReal.ofReal (Real.sinh t ^ d) = ENNReal.ofReal (Real.sinh t ^ (α - 1)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hsh_pos.le _), ← Real.rpow_natCast,
      ← Real.rpow_add hsh_pos]
    congr 1; congr 1; push_cast; ring
  apply Eq.trans (congrArg (· * ENNReal.ofReal (Real.sinh t ^ d))
    (lintegral_congr fun ω ↦ eWeightedKPlaneTransform_stdXiKAt_integrand hk α h t ht G ω))
  rw [lintegral_mul_const _ hmG, mul_assoc, hrpow]

/-- Polar integral representation of `eWeightedKPlaneTransform` on `stdXiKAt m k hk h`. -/
theorem eWeightedKPlaneTransform_stdXiKAt {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α h : ℝ) {G : HypSpace m → ℝ≥0∞} (hG : Measurable G) :
    eWeightedKPlaneTransform hk1 α G (stdXiKAt m k hk h) =
      ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          G (stdPlanePoint hk h t ζ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) *
          ENNReal.ofReal (Real.sinh t ^ (α - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  have hmφ : Measurable (fun z : HypSpace d ↦ (stdXiKAtIsoParamD hk h z).1) :=
    continuous_subtype_val.measurable.comp (stdXiKAtIsoParamD hk h).continuous.measurable
  let hw_fn : HypSpace m → ℝ≥0∞ := fun x ↦
    G x * ENNReal.ofReal
      (Real.sinh (hypDist x (originFoot (stdXiKAt m (d + 1) hk h))) ^
        (α - ((d + 1 : ℕ) : ℝ)))
  have hw_meas : Measurable hw_fn :=
    hG.mul (((Real.continuous_sinh.comp
      ((continuous_hypDist_right (originFoot (stdXiKAt m (d + 1) hk h))).congr fun x ↦
        hypDist_comm _ x)).measurable.pow_const _).ennreal_ofReal)
  have hmap_eq : (riemannianVolume (𝓡 (d + 1)) (HypSpace d)).map
        (fun z ↦ (stdXiKAtIsoParamD hk h z).1) =
      xiKSubmanifoldMeasure hk1 (stdXiKAt m (d + 1) hk h) :=
    xiKSubmanifoldMeasure_eq_map_of_isometry hk1 (stdXiKAt m (d + 1) hk h)
      (stdXiKAtIsoParamD hk h) (hypDist_stdXiKAtIsoParamD hk h)
  have hstep1 : eWeightedKPlaneTransform hk1 α G (stdXiKAt m (d + 1) hk h) =
      ∫⁻ z : HypSpace d, hw_fn (stdXiKAtIsoParamD hk h z).1
        ∂riemannianVolume (𝓡 (d + 1)) (HypSpace d) := by
    rw [eWeightedKPlaneTransform_def, ← hmap_eq, lintegral_map hw_meas hmφ]
  have hstep2 :
      (∫⁻ z : HypSpace d, hw_fn (stdXiKAtIsoParamD hk h z).1
        ∂riemannianVolume (𝓡 (d + 1)) (HypSpace d)) =
      ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          hw_fn (stdXiKAtIsoParamD hk h (hypPolarAt (hypOrigin d) t ω)).1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) *
          ENNReal.ofReal (Real.sinh t ^ d) :=
    lintegral_hypSpace_eq_polar (hypOrigin d) (hw_meas.comp hmφ)
  refine hstep1.trans (hstep2.trans (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_))
  exact eWeightedKPlaneTransform_stdXiKAt_sphere hk α h t ht hG

/-! ### 2. Orthogonal Intertwiner Between Boosted Pencils and `stdXiKAt` -/

/-- Target vector in `ℝ^{m+1}` constructed from bispherical parameters `(h, t, ζ, η)` for the
boosted-pencil orthogonal intertwiner. -/
def dualTargetVec {m k : ℕ} (hk : k ≤ m) (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (splitEquiv m k hk).symm
    (WithLp.toLp 2 ((-(Real.cosh h * Real.sinh t)) • (ζ : EuclideanSpace ℝ (Fin k)),
      (-Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))))

theorem dualTargetVec_def {m k : ℕ} (hk : k ≤ m) (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    dualTargetVec hk h t ζ η =
      (splitEquiv m k hk).symm
        (WithLp.toLp 2 ((-(Real.cosh h * Real.sinh t)) • (ζ : EuclideanSpace ℝ (Fin k)),
          (-Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))) := by rfl

theorem hypTime_dualTargetVec {m k : ℕ} (hk : k ≤ m) (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    hypTime (dualTargetVec hk h t ζ η) = Real.cosh h * Real.cosh t := by
  rw [dualTargetVec_def, hypTime_def, (splitEquiv m k hk).symm.norm_map]
  have hnsq : ‖WithLp.toLp 2 ((-(Real.cosh h * Real.sinh t)) • (ζ : EuclideanSpace ℝ (Fin k)),
      (-Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))‖ ^ 2 =
      (Real.cosh h * Real.sinh t) ^ 2 + Real.sinh h ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(-(Real.cosh h * Real.sinh t)) • (ζ : EuclideanSpace ℝ (Fin k))‖ ^ 2 +
      ‖(-Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 = _
    rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs, sq_abs, neg_sq,
      norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [hnsq]
  have hid : 1 + ((Real.cosh h * Real.sinh t) ^ 2 + Real.sinh h ^ 2) =
      (Real.cosh h * Real.cosh t) ^ 2 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq h - Real.cosh h ^ 2 * Real.cosh_sq_sub_sinh_sq t
  rw [hid, Real.sqrt_sq (mul_pos (Real.cosh_pos h) (Real.cosh_pos t)).le]

theorem distOriginXiK_and_hypDist_boostTo_dualTargetVec {m k : ℕ} (hk : k ≤ m)
    {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    let y₀ := dualTargetVec hk h t ζ η
    let ξ₀ := lorentzActXiK (LorentzGroup.boostTo y₀) (stdXiK m k hk)
    distOriginXiK ξ₀ = h ∧
      hypDist (WithMetric.toWithMetric (hypMetric m) y₀) (originFoot ξ₀) = t := by
  intro y₀ ξ₀
  have hdist_orig : distOriginXiK ξ₀ = h := by
    apply Real.sinh_injective
    dsimp only [ξ₀]
    rw [sinh_distOriginXiK_lorentzActXiK_stdXiK hk (LorentzGroup.boostTo y₀),
      LorentzGroup.boostTo_inv, LorentzGroup.boostTo_smul_hypOrigin]
    have hneg : splitEquiv m k hk (-y₀) =
        WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)),
          Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))) := by
      dsimp only [y₀]; rw [dualTargetVec_def, map_neg, (splitEquiv m k hk).apply_symm_apply]
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    change ‖(splitEquiv m k hk (-y₀)).snd‖ = Real.sinh h
    rw [hneg]
    change ‖Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ = Real.sinh h
    rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr hh)]
  refine ⟨hdist_orig, ?_⟩
  let x₀ : HypSpace m := WithMetric.toWithMetric (hypMetric m) y₀
  have hx₀_mem : x₀ ∈ xiKSet ξ₀ := by
    dsimp only [ξ₀, x₀]
    rw [← LorentzGroup.boostTo_smul_hypOrigin y₀, mem_xiKSet_lorentzActXiK, inv_smul_smul]
    exact hypOrigin_mem_stdXiK m k hk
  have hpyth := cosh_hypDist_origin_eq_cosh_distOriginXiK_mul ξ₀ hx₀_mem
  have hcosh0 : Real.cosh (hypDist (hypOrigin m) x₀) = Real.cosh h * Real.cosh t := by
    rw [cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul, inner_zero_left, sub_zero]
    exact hypTime_dualTargetVec hk h t ζ η
  rw [hcosh0, hdist_orig] at hpyth
  exact Real.cosh_injOn (hypDist_nonneg _ _) ht
    (hypDist_comm x₀ (originFoot ξ₀) ▸ mul_left_cancel₀ (Real.cosh_pos h).ne' hpyth.symm)

private lemma originFoot_boostTo_dualTargetVec {m k : ℕ} (hk : k ≤ m)
    (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    let y₀ := dualTargetVec hk h t ζ η
    let a := (Real.cosh h + Real.cosh t) / (1 + Real.cosh h * Real.cosh t)
    let b := (Real.sinh h * Real.sinh t) / (1 + Real.cosh h * Real.cosh t)
    (originFoot (lorentzActXiK (LorentzGroup.boostTo y₀) (stdXiK m k hk))).ofWithMetric =
      (splitEquiv m k hk).symm
        (WithLp.toLp 2 ((-b * Real.sinh h) • (ζ : EuclideanSpace ℝ (Fin k)),
          (-a * Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))) := by
  intro y₀ a b
  have hden : 0 < 1 + Real.cosh h * Real.cosh t := by
    linarith [mul_pos (Real.cosh_pos h) (Real.cosh_pos t)]
  rw [originFoot_lorentzActXiK, LorentzGroup.boostTo_inv, LorentzGroup.boostTo_smul_hypOrigin]
  let p₀ : HypSpace m := WithMetric.toWithMetric (hypMetric m) (-y₀)
  have hneg : splitEquiv m k hk (-y₀) =
      WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)),
        Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))) := by
    dsimp only [y₀]; rw [dualTargetVec_def, map_neg, (splitEquiv m k hk).apply_symm_apply]
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
  let u_par := (splitEquiv m k hk).symm
    (WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)), 0))
  have hproj : (stdSubspace m k hk).starProjection (-y₀) = u_par := by
    have hmem : u_par ∈ stdSubspace m k hk := by
      rw [← splitEquiv_snd_eq_zero_iff hk]; dsimp only [u_par]
      rw [(splitEquiv m k hk).apply_symm_apply]; rfl
    have horth : -y₀ - u_par ∈ (stdSubspace m k hk)ᗮ := by
      rw [← splitEquiv_fst_eq_zero_iff hk, map_sub, hneg]; dsimp only [u_par]
      rw [(splitEquiv m k hk).apply_symm_apply]
      exact sub_self ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)))
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun z hz ↦
      (Submodule.mem_orthogonal' _ _).mp horth z hz
  let w₀ := (splitEquiv m k hk).symm
    (WithLp.toLp 2 (Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k)), 0))
  have hfp : footOfPerp (stdXiK m k hk) p₀ = WithMetric.toWithMetric (hypMetric m) w₀ := by
    apply WithMetric.ofWithMetric_injective
    rw [footOfPerp_stdXiK_ofWithMetric hk p₀, WithMetric.ofWithMetric_toWithMetric]
    change (Real.sqrt (1 + ‖(splitEquiv m k hk (-y₀)).snd‖ ^ 2))⁻¹ •
      (stdSubspace m k hk).starProjection (-y₀) = w₀
    rw [hneg, hproj]
    have hsnd_n : ‖(WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)),
        Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))).snd‖ ^ 2 = Real.sinh h ^ 2 := by
      change ‖Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 = _
      rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_eq_abs, sq_abs]
    have hsqrt : Real.sqrt (1 + Real.sinh h ^ 2) = Real.cosh h := by
      have hid : 1 + Real.sinh h ^ 2 = Real.cosh h ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq h]
      rw [hid, Real.sqrt_sq (Real.cosh_pos h).le]
    rw [hsnd_n, hsqrt]; dsimp only [u_par, w₀]; rw [← map_smul]
    congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext
    · change (Real.cosh h)⁻¹ • ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k))) = _
      rw [smul_smul, inv_mul_cancel_left₀ (Real.cosh_pos h).ne']
    · simp
  change (LorentzGroup.boostTo y₀ • footOfPerp (stdXiK m k hk) p₀).ofWithMetric = _
  rw [hfp, LorentzGroup.ofWithMetric_boostTo_smul, hypTime_dualTargetVec]
  have htw : hypTime w₀ = Real.cosh t := by
    dsimp only [w₀]; rw [hypTime_def, (splitEquiv m k hk).symm.norm_map]
    have hns : ‖WithLp.toLp 2 (Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k)),
        (0 : EuclideanSpace ℝ (Fin (m + 1 - k))))‖ ^ 2 = Real.sinh t ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k))‖ ^ 2 +
        ‖(0 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 = _
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs, sq_abs, norm_zero]
      ring
    rw [hns]
    have hid : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    rw [hid, Real.sqrt_sq (Real.cosh_pos t).le]
  have hin_yw : ⟪y₀, w₀⟫_ℝ = -(Real.cosh h * Real.sinh t) * Real.sinh t := by
    dsimp only [y₀, w₀]; rw [dualTargetVec_def]
    rw [(splitEquiv m k hk).symm.inner_map_map, WithLp.prod_inner_apply]
    change ⟪(-(Real.cosh h * Real.sinh t)) • (ζ : EuclideanSpace ℝ (Fin k)),
        Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k))⟫_ℝ +
      ⟪(-Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k))), 0⟫_ℝ = _
    rw [inner_zero_right, add_zero, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ζ, one_pow, mul_one]
  have hst2 : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  have hsh2 : Real.sinh h ^ 2 = Real.cosh h ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq h]
  have hcoeff : hypTime w₀ + ⟪y₀, w₀⟫_ℝ / (1 + Real.cosh h * Real.cosh t) = a := by
    rw [htw, hin_yw]; dsimp only [a]; field_simp [hden.ne']; rw [hst2]; ring
  rw [hcoeff]; dsimp only [w₀, y₀]; rw [dualTargetVec_def, ← map_smul, ← map_add]
  congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext
  · change Real.sinh t • (ζ : EuclideanSpace ℝ (Fin k)) +
      a • ((-(Real.cosh h * Real.sinh t)) • (ζ : EuclideanSpace ℝ (Fin k))) =
      (-b * Real.sinh h) • (ζ : EuclideanSpace ℝ (Fin k))
    rw [smul_smul, ← add_smul]; congr 1; dsimp only [a, b]; field_simp [hden.ne']; rw [hsh2]; ring
  · change (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) +
      a • ((-Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))) =
      (-a * Real.sinh h) • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))
    rw [zero_add, smul_smul]; congr 1; ring

private lemma mem_xiKSlice_boostTo_stdXiK_of_snd_eq_zero {m k : ℕ} (hk : k ≤ m)
    (y₀ w : EuclideanSpace ℝ (Fin (m + 1)))
    (hsnd : (splitEquiv m k hk (w + (⟪-y₀, w⟫_ℝ / (1 + hypTime (-y₀))) • (-y₀))).snd = 0) :
    w ∈ xiKSlice (lorentzActXiK (LorentzGroup.boostTo y₀) (stdXiK m k hk)) := by
  rw [mem_xiKSlice_iff, coe_lorentzActXiK]
  let u := (LorentzGroup.boostTo (-y₀)).toLinearEquiv (0, w)
  have hu_mem : u ∈ (stdXiK m k hk).1 := by
    rw [xiK_eq_span_originFoot_sup_slice, originFoot_stdXiK, ofWithMetric_hypOrigin,
      hypLift_zero, xiKSlice_stdXiK]
    have hu2 : u.2 ∈ stdSubspace m k hk := by
      rw [← splitEquiv_snd_eq_zero_iff hk]; dsimp only [u]
      rw [LorentzGroup.boostTo_apply, zero_add]
      exact hsnd
    have hu_eq : u = u.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) + ((0 : ℝ), u.2) :=
      Prod.ext (by simp) (by simp)
    rw [hu_eq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ⟨u.2, hu2, rfl⟩)
  refine ⟨u, hu_mem, ?_⟩
  dsimp only [u]; rw [← LorentzGroup.boostTo_inv]
  change ((LorentzGroup.boostTo y₀ * (LorentzGroup.boostTo y₀)⁻¹).toLinearEquiv) (0, w) = (0, w)
  rw [mul_inv_cancel]; rfl

private def planeRotMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ζ : E₁) (η : E₂) (a b : ℝ) (p : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2
    (p.ofLp.1 - ((1 + a) * ⟪ζ, p.ofLp.1⟫_ℝ + b * ⟪η, p.ofLp.2⟫_ℝ) • ζ,
      p.ofLp.2 + (b * ⟪ζ, p.ofLp.1⟫_ℝ - (1 + a) * ⟪η, p.ofLp.2⟫_ℝ) • η)

private lemma planeRotMap_comp_neg {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {ζ : E₁} {η : E₂} (hζ : ⟪ζ, ζ⟫_ℝ = 1) (hη : ⟪η, η⟫_ℝ = 1)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (p : WithLp 2 (E₁ × E₂)) :
    planeRotMap ζ η a (-b) (planeRotMap ζ η a b p) = p := by
  apply WithLp.ofLp_injective 2
  dsimp only [planeRotMap]
  set v := p.ofLp.1
  set w := p.ofLp.2
  set xζ := ⟪ζ, v⟫_ℝ
  set yη := ⟪η, w⟫_ℝ
  have hx' : ⟪ζ, v - ((1 + a) * xζ + b * yη) • ζ⟫_ℝ = -a * xζ - b * yη := by
    rw [inner_sub_right, real_inner_smul_right, hζ]; ring
  have hy' : ⟪η, w + (b * xζ - (1 + a) * yη) • η⟫_ℝ = b * xζ - a * yη := by
    rw [inner_add_right, real_inner_smul_right, hη]; ring
  rw [hx', hy']
  apply Prod.ext
  · rw [sub_sub, ← add_smul]
    have hc : ((1 + a) * xζ + b * yη) + ((1 + a) * (-a * xζ - b * yη) + -b * (b * xζ - a * yη)) =
        0 := by linear_combination -xζ * hab
    rw [hc, zero_smul, sub_zero]
  · rw [add_assoc, ← add_smul]
    have hc : (b * xζ - (1 + a) * yη) +
        (-b * (-a * xζ - b * yη) - (1 + a) * (b * xζ - a * yη)) = 0 := by
      linear_combination yη * hab
    rw [hc, zero_smul, add_zero]

private def planeRotEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {ζ : E₁} {η : E₂} (hζ : ⟪ζ, ζ⟫_ℝ = 1) (hη : ⟪η, η⟫_ℝ = 1)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) where
  toFun := planeRotMap ζ η a b
  invFun := planeRotMap ζ η a (-b)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    dsimp only [planeRotMap]
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_right]
    apply Prod.ext
    · change p.ofLp.1 + q.ofLp.1 -
          ((1 + a) * (⟪ζ, p.ofLp.1⟫_ℝ + ⟪ζ, q.ofLp.1⟫_ℝ) +
            b * (⟪η, p.ofLp.2⟫_ℝ + ⟪η, q.ofLp.2⟫_ℝ)) • ζ =
        (p.ofLp.1 - ((1 + a) * ⟪ζ, p.ofLp.1⟫_ℝ + b * ⟪η, p.ofLp.2⟫_ℝ) • ζ) +
          (q.ofLp.1 - ((1 + a) * ⟪ζ, q.ofLp.1⟫_ℝ + b * ⟪η, q.ofLp.2⟫_ℝ) • ζ)
      rw [sub_add_sub_comm, ← add_smul]; congr 2; ring
    · change p.ofLp.2 + q.ofLp.2 +
          (b * (⟪ζ, p.ofLp.1⟫_ℝ + ⟪ζ, q.ofLp.1⟫_ℝ) -
            (1 + a) * (⟪η, p.ofLp.2⟫_ℝ + ⟪η, q.ofLp.2⟫_ℝ)) • η =
        (p.ofLp.2 + (b * ⟪ζ, p.ofLp.1⟫_ℝ - (1 + a) * ⟪η, p.ofLp.2⟫_ℝ) • η) +
          (q.ofLp.2 + (b * ⟪ζ, q.ofLp.1⟫_ℝ - (1 + a) * ⟪η, q.ofLp.2⟫_ℝ) • η)
      rw [add_add_add_comm, ← add_smul]; congr 2; ring
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    dsimp only [planeRotMap]
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right,
      RingHom.id_apply]
    apply Prod.ext
    · change c • p.ofLp.1 - ((1 + a) * (c * ⟪ζ, p.ofLp.1⟫_ℝ) + b * (c * ⟪η, p.ofLp.2⟫_ℝ)) • ζ =
        c • (p.ofLp.1 - ((1 + a) * ⟪ζ, p.ofLp.1⟫_ℝ + b * ⟪η, p.ofLp.2⟫_ℝ) • ζ)
      rw [smul_sub, smul_smul]; congr 2; ring
    · change c • p.ofLp.2 + (b * (c * ⟪ζ, p.ofLp.1⟫_ℝ) - (1 + a) * (c * ⟪η, p.ofLp.2⟫_ℝ)) • η =
        c • (p.ofLp.2 + (b * ⟪ζ, p.ofLp.1⟫_ℝ - (1 + a) * ⟪η, p.ofLp.2⟫_ℝ) • η)
      rw [smul_add, smul_smul]; congr 2; ring
  left_inv := planeRotMap_comp_neg hζ hη hab
  right_inv p := by
    have hab' : a ^ 2 + (-b) ^ 2 = 1 := by rwa [neg_sq]
    simpa only [neg_neg] using planeRotMap_comp_neg hζ hη hab' p
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    set v := p.ofLp.1
    set w := p.ofLp.2
    set xζ := ⟪ζ, v⟫_ℝ
    set yη := ⟪η, w⟫_ℝ
    have hv : ‖v - ((1 + a) * xζ + b * yη) • ζ‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * ((1 + a) * xζ + b * yη) * xζ + ((1 + a) * xζ + b * yη) ^ 2 := by
      have hζ1 : ‖ζ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hζ]
      rw [norm_sub_sq_real, inner_smul_right,
        show ⟪v, ζ⟫_ℝ = xζ from real_inner_comm ζ v,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hζ1, mul_one]
      ring
    have hw : ‖w + (b * xζ - (1 + a) * yη) • η‖ ^ 2 =
        ‖w‖ ^ 2 + 2 * (b * xζ - (1 + a) * yη) * yη + (b * xζ - (1 + a) * yη) ^ 2 := by
      have hη1 : ‖η‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hη]
      rw [norm_add_sq_real, inner_smul_right,
        show ⟪w, η⟫_ℝ = yη from real_inner_comm η w,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hη1, mul_one]
      ring
    change ‖v - ((1 + a) * xζ + b * yη) • ζ‖ ^ 2 +
      ‖w + (b * xζ - (1 + a) * yη) • η‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2
    rw [hv, hw]
    linear_combination (xζ ^ 2 + yη ^ 2) * hab

private lemma planeRotEquiv_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {ζ : E₁} {η : E₂} (hζ : ⟪ζ, ζ⟫_ℝ = 1) (hη : ⟪η, η⟫_ℝ = 1)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (v : E₁) (w : E₂) :
    planeRotEquiv hζ hη hab (WithLp.toLp 2 (v, w)) =
      WithLp.toLp 2 (v - ((1 + a) * ⟪ζ, v⟫_ℝ + b * ⟪η, w⟫_ℝ) • ζ,
        w + (b * ⟪ζ, v⟫_ℝ - (1 + a) * ⟪η, w⟫_ℝ) • η) := rfl

private lemma exists_orth_intertwiner_boostTo_stdXiK {m k : ℕ} (hk : k ≤ m)
    (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    let y₀ := dualTargetVec hk h t ζ η
    let ξ₀ := lorentzActXiK (LorentzGroup.boostTo y₀) (stdXiK m k hk)
    ∃ R : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      orthActXiK R (stdXiKAt m k hk h) = ξ₀ ∧
        orthActHyp R (stdPlanePoint hk h t ζ) = WithMetric.toWithMetric (hypMetric m) y₀ := by
  intro y₀ ξ₀
  obtain ⟨Q_η, hQ_η⟩ := exists_orthSphereAct_eq (stdOrthUnit m k hk) η
  let U_η := MeasureTheory.orthToLinearIsometryEquiv Q_η
  have hU_η : U_η (stdOrthUnitVec m k hk) = (η : EuclideanSpace ℝ (Fin (m + 1 - k))) := by
    have h1 := congrArg Subtype.val hQ_η; rwa [coe_orthSphereAct] at h1
  let a : ℝ := (Real.cosh h + Real.cosh t) / (1 + Real.cosh h * Real.cosh t)
  let b : ℝ := (Real.sinh h * Real.sinh t) / (1 + Real.cosh h * Real.cosh t)
  have hden : 0 < 1 + Real.cosh h * Real.cosh t := by
    linarith [mul_pos (Real.cosh_pos h) (Real.cosh_pos t)]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]; field_simp [hden.ne']
    linear_combination (1 - Real.cosh t ^ 2) * Real.cosh_sq_sub_sinh_sq h -
      Real.sinh h ^ 2 * Real.cosh_sq_sub_sinh_sq t
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin (m + 1 - k))
  let ζv : E₁ := ζ
  let ηv : E₂ := η
  have hζ_norm : ⟪ζv, ζv⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ζ, one_pow]
  have hη_norm : ⟪ηv, ηv⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere η, one_pow]
  let liftU : WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1, U_η p.ofLp.2)
      invFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1, U_η.symm p.ofLp.2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (map_add U_η _ _))
      map_smul' := fun c _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (map_smul U_η c _))
      left_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (U_η.symm_apply_apply _))
      right_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (U_η.apply_symm_apply _))
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖p.ofLp.1‖ ^ 2 + ‖U_η p.ofLp.2‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
        rw [U_η.norm_map] }
  let L_R : E ≃ₗᵢ[ℝ] E :=
    (splitEquiv m k hk).trans
      (liftU.trans ((planeRotEquiv hζ_norm hη_norm hab).trans (splitEquiv m k hk).symm))
  obtain ⟨R, hR⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective (m + 1) L_R
  have hLR_pair : ∀ (v : E₁) (w : E₂),
      MeasureTheory.orthToLinearIsometryEquiv R ((splitEquiv m k hk).symm (WithLp.toLp 2 (v, w))) =
        (splitEquiv m k hk).symm
          (WithLp.toLp 2 (v - ((1 + a) * ⟪ζv, v⟫_ℝ + b * ⟪ηv, U_η w⟫_ℝ) • ζv,
            U_η w + (b * ⟪ζv, v⟫_ℝ - (1 + a) * ⟪ηv, U_η w⟫_ℝ) • ηv)) := fun v w ↦ by
    rw [hR]; dsimp only [L_R, LinearIsometryEquiv.trans_apply]
    rw [(splitEquiv m k hk).apply_symm_apply]
    change (splitEquiv m k hk).symm
      (planeRotEquiv hζ_norm hη_norm hab (WithLp.toLp 2 (v, U_η w))) = _
    rw [planeRotEquiv_apply]
  have hny : -y₀ = (splitEquiv m k hk).symm
      (WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • ζv, Real.sinh h • ηv)) := by
    dsimp only [y₀, ζv, ηv]; rw [dualTargetVec_def, ← map_neg]
    congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
  refine ⟨R, ?_, ?_⟩
  · apply eq_of_xiKSlice_eq_of_originFoot_eq
    · rw [xiKSlice_orthActXiK, xiKSlice_stdXiKAt]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        change MeasureTheory.orthToLinearIsometryEquiv R p ∈ xiKSlice ξ₀
        have hsnd0 : (splitEquiv m k hk p).snd = 0 := (splitEquiv_snd_eq_zero_iff hk p).mpr hp
        set v := (splitEquiv m k hk p).fst
        set xζ := ⟪ζv, v⟫_ℝ
        have hp_eq : p = (splitEquiv m k hk).symm (WithLp.toLp 2 (v, 0)) := by
          have hpair : WithLp.toLp 2 (v, (0 : E₂)) = splitEquiv m k hk p :=
            WithLp.ofLp_injective 2 (Prod.ext rfl hsnd0.symm)
          rw [hpair, (splitEquiv m k hk).symm_apply_apply]
        have hRp : MeasureTheory.orthToLinearIsometryEquiv R p =
            (splitEquiv m k hk).symm (WithLp.toLp 2 (v - xζ • ζv, 0)) +
              xζ • (splitEquiv m k hk).symm (WithLp.toLp 2 ((-a) • ζv, b • ηv)) := by
          conv_lhs => rw [hp_eq, hLR_pair v 0]
          simp only [map_zero, inner_zero_right, mul_zero, add_zero, sub_zero, zero_add]
          rw [← (splitEquiv m k hk).symm.map_smul, ← (splitEquiv m k hk).symm.map_add]
          congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext
          · change v - ((1 + a) * xζ) • ζv = (v - xζ • ζv) + xζ • ((-a) • ζv)
            rw [smul_smul, sub_eq_add_neg v (xζ • ζv), add_assoc, ← neg_smul, ← add_smul,
              sub_eq_add_neg, ← neg_smul]
            congr 2; ring
          · change (b * xζ) • ηv = (0 : E₂) + xζ • (b • ηv)
            rw [zero_add, smul_smul, mul_comm]
        rw [hRp]
        have h1_mem : (splitEquiv m k hk).symm (WithLp.toLp 2 (v - xζ • ζv, 0)) ∈ xiKSlice ξ₀ := by
          refine mem_xiKSlice_boostTo_stdXiK_of_snd_eq_zero hk y₀ _ ?_
          have hin0 : ⟪-y₀, (splitEquiv m k hk).symm (WithLp.toLp 2 (v - xζ • ζv, 0))⟫_ℝ = 0 := by
            rw [hny, (splitEquiv m k hk).symm.inner_map_map, WithLp.prod_inner_apply]
            change ⟪(Real.cosh h * Real.sinh t) • ζv, v - xζ • ζv⟫_ℝ +
              ⟪Real.sinh h • ηv, (0 : E₂)⟫_ℝ = 0
            rw [inner_zero_right, add_zero, real_inner_smul_left, inner_sub_right,
              real_inner_smul_right, hζ_norm, mul_one, sub_self, mul_zero]
          rw [hin0, zero_div, zero_smul, add_zero, (splitEquiv m k hk).apply_symm_apply]; rfl
        have h2_mem : (splitEquiv m k hk).symm (WithLp.toLp 2 ((-a) • ζv, b • ηv)) ∈
            xiKSlice ξ₀ := by
          refine mem_xiKSlice_boostTo_stdXiK_of_snd_eq_zero hk y₀ _ ?_
          set w₂ := (splitEquiv m k hk).symm (WithLp.toLp 2 ((-a) • ζv, b • ηv))
          have htn : hypTime (-y₀) = Real.cosh h * Real.cosh t := by
            rw [hypTime_def, norm_neg, ← hypTime_def, hypTime_dualTargetVec]
          have hin2 : ⟪-y₀, w₂⟫_ℝ = -Real.sinh t := by
            dsimp only [w₂]
            rw [hny, (splitEquiv m k hk).symm.inner_map_map, WithLp.prod_inner_apply]
            change ⟪(Real.cosh h * Real.sinh t) • ζv, (-a) • ζv⟫_ℝ +
              ⟪Real.sinh h • ηv, b • ηv⟫_ℝ = -Real.sinh t
            rw [real_inner_smul_left, real_inner_smul_right, hζ_norm, mul_one,
              real_inner_smul_left, real_inner_smul_right, hη_norm, mul_one]
            have hsh2 : Real.sinh h ^ 2 = Real.cosh h ^ 2 - 1 := by
              linarith [Real.cosh_sq_sub_sinh_sq h]
            dsimp only [a, b]; field_simp [hden.ne']; rw [hsh2]; ring
          rw [hin2, htn, hny, map_add, map_smul]; dsimp only [w₂]
          rw [(splitEquiv m k hk).apply_symm_apply, (splitEquiv m k hk).apply_symm_apply]
          change b • ηv + (-Real.sinh t / (1 + Real.cosh h * Real.cosh t)) • (Real.sinh h • ηv) = 0
          rw [smul_smul, ← add_smul]
          have h0 : b + -Real.sinh t / (1 + Real.cosh h * Real.cosh t) * Real.sinh h = 0 := by
            dsimp only [b]; ring
          rw [h0, zero_smul]
        exact (xiKSlice ξ₀).add_mem h1_mem ((xiKSlice ξ₀).smul_mem xζ h2_mem)
      · rw [← (Submodule.equivMapOfInjective
          (MeasureTheory.orthToLinearIsometryEquiv R).toLinearMap
          (MeasureTheory.orthToLinearIsometryEquiv R).injective _).finrank_eq,
          MeasureTheory.finrank_stdCoordSubspace, finrank_xiKSlice]
    · apply WithMetric.ofWithMetric_injective
      rw [originFoot_orthActXiK, LorentzGroup.ofOrthogonal_smul,
        originFoot_stdXiKAt_ofWithMetric, originFoot_boostTo_dualTargetVec hk h t ζ η,
        ← splitEquiv_symm_stdOrthUnitVec, ← map_smul]
      have hpair_smul : Real.sinh h • WithLp.toLp 2 ((0 : E₁), stdOrthUnitVec m k hk) =
          WithLp.toLp 2 (0, Real.sinh h • stdOrthUnitVec m k hk) :=
        WithLp.ofLp_injective 2 (Prod.ext (smul_zero _) rfl)
      rw [hpair_smul, hLR_pair]
      have hsnd_n : U_η (Real.sinh h • stdOrthUnitVec m k hk) = Real.sinh h • ηv := by
        rw [map_smul, hU_η]
      rw [hsnd_n]; congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (0 : E₁) - ((1 + a) * ⟪ζv, (0 : E₁)⟫_ℝ + b * ⟪ηv, Real.sinh h • ηv⟫_ℝ) • ζv =
          (-b * Real.sinh h) • ζv
        rw [inner_zero_right, mul_zero, zero_add, real_inner_smul_right, hη_norm, mul_one,
          zero_sub, ← neg_smul, neg_mul]
      · change Real.sinh h • ηv +
          (b * ⟪ζv, (0 : E₁)⟫_ℝ - (1 + a) * ⟪ηv, Real.sinh h • ηv⟫_ℝ) • ηv =
          (-a * Real.sinh h) • ηv
        rw [inner_zero_right, mul_zero, zero_sub, real_inner_smul_right, hη_norm, mul_one,
          ← add_smul]
        congr 1; ring
  · apply WithMetric.ofWithMetric_injective
    rw [ofWithMetric_orthActHyp, WithMetric.ofWithMetric_toWithMetric, stdPlanePoint_def,
      hLR_pair]
    have hsnd_pt : U_η ((Real.cosh t * Real.sinh h) • stdOrthUnitVec m k hk) =
        (Real.cosh t * Real.sinh h) • ηv := by rw [map_smul, hU_η]
    rw [hsnd_pt]; dsimp only [y₀]; rw [dualTargetVec_def]; congr 1
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change Real.sinh t • ζv - ((1 + a) * ⟪ζv, Real.sinh t • ζv⟫_ℝ +
          b * ⟪ηv, (Real.cosh t * Real.sinh h) • ηv⟫_ℝ) • ζv =
        (-(Real.cosh h * Real.sinh t)) • ζv
      rw [real_inner_smul_right, hζ_norm, mul_one, real_inner_smul_right, hη_norm, mul_one,
        ← sub_smul]
      congr 1
      have hsh2 : Real.sinh h ^ 2 = Real.cosh h ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq h]
      dsimp only [a, b]; field_simp [hden.ne']; rw [hsh2]; ring
    · change (Real.cosh t * Real.sinh h) • ηv + (b * ⟪ζv, Real.sinh t • ζv⟫_ℝ -
          (1 + a) * ⟪ηv, (Real.cosh t * Real.sinh h) • ηv⟫_ℝ) • ηv = (-Real.sinh h) • ηv
      rw [real_inner_smul_right, hζ_norm, mul_one, real_inner_smul_right, hη_norm, mul_one,
        ← add_smul]
      congr 1
      have hst2 : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      dsimp only [a, b]; field_simp [hden.ne']; rw [hst2]; ring

/-- Orthogonal Haar integral equality intertwining the boosted `k`-plane pencil with `stdXiKAt`. -/
theorem lintegral_orth_boostTo_eq_stdXiKAt {m k : ℕ} (hk : k ≤ m)
    (h t : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1)
    (F : HypSpace m → ℝ≥0∞) (Φ : XiK m k → ℝ≥0∞) :
    let y₀ := dualTargetVec hk h t ζ η
    let ξ₀ := lorentzActXiK (LorentzGroup.boostTo y₀) (stdXiK m k hk)
    (∫⁻ P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      F (orthActHyp P (WithMetric.toWithMetric (hypMetric m) y₀)) * Φ (orthActXiK P ξ₀)
      ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) =
      ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
  intro y₀ ξ₀
  obtain ⟨R, hR_xi, hR_pt⟩ := exists_orth_intertwiner_boostTo_stdXiK hk h t ζ η
  have hcongr : ∀ P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      F (orthActHyp P (WithMetric.toWithMetric (hypMetric m) y₀)) * Φ (orthActXiK P ξ₀) =
      F (orthActHyp (P * R) (stdPlanePoint hk h t ζ)) *
        Φ (orthActXiK (P * R) (stdXiKAt m k hk h)) := fun P ↦ by
    have h1 : orthActHyp P (WithMetric.toWithMetric (hypMetric m) y₀) =
        orthActHyp (P * R) (stdPlanePoint hk h t ζ) := by
      dsimp only [y₀] at hR_pt ⊢; rw [← hR_pt, orthActHyp_mul]
    have h2 : orthActXiK P ξ₀ = orthActXiK (P * R) (stdXiKAt m k hk h) := by
      dsimp only [ξ₀, y₀] at hR_xi ⊢
      rw [← hR_xi, orthActXiK_def, orthActXiK_def, orthActXiK_def, ← lorentzActXiK_mul,
        ← ofOrthogonal_mul, ← map_mul]
    rw [h1, h2]
  simp_rw [hcongr]
  exact lintegral_mul_right_eq_self
    (fun Q ↦ F (orthActHyp Q (stdPlanePoint hk h t ζ)) *
      Φ (orthActXiK Q (stdXiKAt m k hk h))) R

end Papers.arxiv_2610_39502
