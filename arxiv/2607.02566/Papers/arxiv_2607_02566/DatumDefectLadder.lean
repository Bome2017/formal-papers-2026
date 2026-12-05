module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Baweja, "Earth-baseline VLBI
   restores the observability of a lunar surface station in joint orbit-and-clock
   determination", arXiv:2607.02566 (v1), https://arxiv.org/abs/2607.02566. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02566.EarthBaselineModel

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Three-Station Datum-Defect Ladder and Observation-Starvation Decomposition

This module proves the joint positional Fisher kernel isomorphism with the Earth-station
infinitesimal rigid-motion stabilizer, establishes the exact datum-defect ladder `6 → 3 → 1 → 0`
across `nE = 0, 1, 2, 3` non-collinear Earth stations with surface-station observability verdicts,
and formalizes the observation-count starvation decomposition separating the true positional datum
defect (`3 → 1 → 0`) from observation under-determination (`3 → 1 → 0`, summing to `6 → 2 → 0`
at `K = 3` versus non-starved `6 ≤ K`) from `arXiv:2607.02566v1`.

## Main declarations

* `Papers.«arxiv-2607.02566».inner_sub_rigidMotion_eq_eval`,
  `Papers.«arxiv-2607.02566».earthRigidStabilizer`,
  `Papers.«arxiv-2607.02566».span_sat_sub_earth_eq_top`,
  `Papers.«arxiv-2607.02566».mem_ker_jointPositionalFisher_iff`,
  `Papers.«arxiv-2607.02566».ker_jointPositionalFisher_equiv_earthRigidStabilizer`,
  `Papers.«arxiv-2607.02566».finrank_ker_jointPositionalFisher_eq_stabilizer`.
* `Papers.«arxiv-2607.02566».finrank_earthRigidStabilizer_zero`,
  `Papers.«arxiv-2607.02566».finrank_ker_joint_zero_earth`,
  `Papers.«arxiv-2607.02566».earthRigidStabilizerOneEquiv`,
  `Papers.«arxiv-2607.02566».finrank_earthRigidStabilizer_one`,
  `Papers.«arxiv-2607.02566».finrank_ker_joint_one_earth`,
  `Papers.«arxiv-2607.02566».not_isBlockObservable_joint_one_earth`,
  `Papers.«arxiv-2607.02566».earthRigidStabilizerTwoEquiv`,
  `Papers.«arxiv-2607.02566».finrank_earthRigidStabilizer_two`,
  `Papers.«arxiv-2607.02566».finrank_ker_joint_two_earth`,
  `Papers.«arxiv-2607.02566».not_isBlockObservable_joint_two_earth`,
  `Papers.«arxiv-2607.02566».earthRigidStabilizer_three_eq_bot`,
  `Papers.«arxiv-2607.02566».finrank_ker_joint_three_earth`,
  `Papers.«arxiv-2607.02566».posDef_and_isBlockObservable_joint_three_earth`,
  `Papers.«arxiv-2607.02566».three_station_threshold_witness`.
* `Papers.«arxiv-2607.02566».stateParamCount`, `Papers.«arxiv-2607.02566».totalObsCount`,
  `Papers.«arxiv-2607.02566».totalObsCount_eq_card`,
  `Papers.«arxiv-2607.02566».truePositionalDefect`, `Papers.«arxiv-2607.02566».obsCountDeficit`,
  `Papers.«arxiv-2607.02566».sparse_default_counts`,
  `Papers.«arxiv-2607.02566».rich_six_sat_non_starved`,
  `Papers.«arxiv-2607.02566».non_starved_iff_six_le_sat`,
  `Papers.«arxiv-2607.02566».sparse_three_sat_ladder_decomposition`,
  `Papers.«arxiv-2607.02566».sparse_fullState_nullity_lower_bounds`.

## Source correspondence

* `sections/02b-theory.tex`, §3.4 & Eq. `\eqref{eq:defect}` (`\label{eq:defect}`):
  `inner_sub_rigidMotion_eq_eval`, `earthRigidStabilizer`, `span_sat_sub_earth_eq_top`,
  `mem_ker_jointPositionalFisher_iff`, `ker_jointPositionalFisher_equiv_earthRigidStabilizer`,
  `finrank_ker_jointPositionalFisher_eq_stabilizer`, `finrank_earthRigidStabilizer_zero`,
  `finrank_ker_joint_zero_earth`, `finrank_earthRigidStabilizer_one`,
  `finrank_ker_joint_one_earth`, `not_isBlockObservable_joint_one_earth`,
  `finrank_earthRigidStabilizer_two`, `finrank_ker_joint_two_earth`,
  `not_isBlockObservable_joint_two_earth`, `earthRigidStabilizer_three_eq_bot`,
  `finrank_ker_joint_three_earth`, `posDef_and_isBlockObservable_joint_three_earth`,
  `three_station_threshold_witness`.
* `sections/02-methodology.tex`, §2.2 & `sections/04-results.tex`, §4.1, §4.5:
  `stateParamCount`, `totalObsCount`, `totalObsCount_eq_card`, `truePositionalDefect`,
  `obsCountDeficit`, `sparse_default_counts`, `rich_six_sat_non_starved`,
  `non_starved_iff_six_le_sat`, `sparse_three_sat_ladder_decomposition`,
  `sparse_fullState_nullity_lower_bounds`.
-/

public section

noncomputable section

open Matrix EuclideanGeometry
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2607_02566

/-! ### 1. Rigid-Motion Chord Evaluation and Stabilizer Isomorphism -/

/-- For any infinitesimal rigid motion `v` of `ℝ³`, projecting `v x` onto `x - y` agrees with
projecting `v y` onto `x - y`. -/
theorem inner_sub_rigidMotion_eq_eval
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsInfinitesimalRigidMotion v) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x - y, v x⟫_ℝ = ⟪x - y, v y⟫_ℝ := by
  have horth : ⟪x - y, v x - v y⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (isInfinitesimalRigidMotion_iff.mp hv x y)
  rwa [inner_sub_right, sub_eq_zero] at horth

/-- Submodule of infinitesimal rigid motions of `ℝ³` that vanish at every Earth station `rE e`. -/
def earthRigidStabilizer {nE : ℕ} (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) where
  carrier := {v | IsInfinitesimalRigidMotion v ∧ ∀ e : Fin nE, v (rE e) = 0}
  zero_mem' := ⟨(infinitesimalRigidMotionSubmodule _).zero_mem, fun _ ↦ rfl⟩
  add_mem' {u v} hu hv :=
    ⟨(infinitesimalRigidMotionSubmodule _).add_mem hu.1 hv.1, fun e ↦ by simp [hu.2 e, hv.2 e]⟩
  smul_mem' c {v} hv :=
    ⟨(infinitesimalRigidMotionSubmodule _).smul_mem c hv.1, fun e ↦ by simp [hv.2 e]⟩

/-- Definitional carrier of `earthRigidStabilizer`. -/
theorem earthRigidStabilizer_def {nE : ℕ} (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    (earthRigidStabilizer rE : Set (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))) =
      {v | IsInfinitesimalRigidMotion v ∧ ∀ e : Fin nE, v (rE e) = 0} := by rfl

@[simp, grind =]
theorem mem_earthRigidStabilizer_iff {nE : ℕ} {rE : Fin nE → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    v ∈ earthRigidStabilizer rE ↔
      IsInfinitesimalRigidMotion v ∧ ∀ e : Fin nE, v (rE e) = 0 := by rfl

/-- If the lunar satellite constellation spans at least an affine plane in `ℝ³` and Earth station
`rE e` lies off that satellite affine span, then the Earth-to-satellite displacement vectors
`p (satIdx k) - rE e` span `ℝ³` and every satellite position is distinct from `rE e`. -/
theorem span_sat_sub_earth_eq_top {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (e : Fin nE)
    (hdim : 2 ≤ Module.finrank ℝ
      (affineSpan ℝ (Set.range fun k : Fin K ↦ p (satIdx k))).direction)
    (hoff : rE e ∉ affineSpan ℝ (Set.range fun k : Fin K ↦ p (satIdx k))) :
    Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤ ∧
      ∀ k : Fin K, p (satIdx k) ≠ rE e := by
  let s : Fin K → EuclideanSpace ℝ (Fin 3) := fun k ↦ p (satIdx k)
  have hsep : ∀ k : Fin K, s k ≠ rE e := fun k heq ↦
    hoff (heq ▸ mem_affineSpan ℝ (Set.mem_range_self k))
  have hneK : Nonempty (Fin K) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hbot : (affineSpan ℝ (Set.range s)).direction = ⊥ := by
      rw [direction_affineSpan, Set.range_eq_empty s, vectorSpan_empty]
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨k₀⟩ := hneK
  let D := (affineSpan ℝ (Set.range s)).direction
  let W := Submodule.span ℝ (Set.range fun k : Fin K ↦ s k - rE e)
  have hDW : D ≤ W := by
    have hD : D = Submodule.span ℝ (Set.range fun k : Fin K ↦ s k - s k₀) := by
      dsimp only [D]
      rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ s k₀]
      rfl
    rw [hD]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk : s k - rE e ∈ W := Submodule.subset_span (Set.mem_range_self k)
    have hk₀ : s k₀ - rE e ∈ W := Submodule.subset_span (Set.mem_range_self k₀)
    change s k - s k₀ ∈ W
    rw [show s k - s k₀ = (s k - rE e) - (s k₀ - rE e) by abel]
    exact W.sub_mem hk hk₀
  have hmemW : s k₀ - rE e ∈ W := Submodule.subset_span (Set.mem_range_self k₀)
  have hnotD : s k₀ - rE e ∉ D := fun hmemD ↦ by
    have hneg : rE e -ᵥ s k₀ ∈ D := by simpa only [vsub_eq_sub, neg_sub] using D.neg_mem hmemD
    have hmem_aff := AffineSubspace.vadd_mem_of_mem_direction hneg
      (mem_affineSpan ℝ (Set.mem_range_self k₀))
    rw [vsub_vadd] at hmem_aff
    exact hoff hmem_aff
  have hlt_fin : Module.finrank ℝ D < Module.finrank ℝ W :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hDW fun hEq ↦ hnotD (hEq ▸ hmemW))
  have hle_top : Module.finrank ℝ W ≤ 3 := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le W
  refine ⟨Submodule.eq_top_of_finrank_eq ?_, hsep⟩
  rw [finrank_euclideanSpace_fin]
  dsimp only [D, W, s] at hlt_fin hle_top ⊢
  omega

private lemma earthRigidStabilizer_mem_ker_jointPositionalFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ) (w_vlbi : EarthPairIdx nE → ℝ)
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : V ∈ earthRigidStabilizer rE) :
    jointPositionalFisher p rE w_int w_es w_vlbi *ᵥ posFlatEquiv K (V ∘ p) = 0 := by
  classical
  obtain ⟨hVrig, hVrE⟩ := mem_earthRigidStabilizer_iff.mp hV
  have hutriv : (V ∘ p) ∈ Submodule.span ℝ (Set.range (rigidGen p)) := by
    rw [span_rigidGen_eq_trivialFlexSubmodule p]
    exact mem_trivialFlexSubmodule_iff.mpr ⟨V, hVrig, rfl⟩
  have hv_int : internalRangeFisher p w_int *ᵥ posFlatEquiv K (V ∘ p) = 0 := by
    refine span_rigidGen_le_ker_internalRangeFisher p w_int ?_
    have himg := Submodule.mem_map_of_mem (f := (posFlatEquiv K).toLinearMap) hutriv
    rwa [Submodule.map_span, ← Set.range_comp] at himg
  have hunit (x : EuclideanSpace ℝ (Fin 3)) (e : Fin nE) : ⟪unitDir x (rE e), V x⟫_ℝ = 0 := by
    rw [unitDir_def, real_inner_smul_left, inner_sub_rigidMotion_eq_eval hVrig x (rE e),
      hVrE e, inner_zero_right, mul_zero]
  have hHes : earthSatRangeJacobian p rE *ᵥ posFlatEquiv K (V ∘ p) = 0 :=
    funext fun ek ↦ (earthSatRangeJacobian_mulVec p (V ∘ p) rE ek).trans
      (hunit (p (satIdx ek.2)) ek.1)
  have hv_es : earthSatRangeFisher p rE w_es *ᵥ posFlatEquiv K (V ∘ p) = 0 := by
    rw [earthSatRangeFisher_def, fisherMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHes, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hHvlbi : vlbiJacobian p rE *ᵥ posFlatEquiv K (V ∘ p) = 0 := by
    ext b
    rw [Pi.zero_apply, vlbiJacobian_mulVec, inner_sub_left, Function.comp_apply,
      hunit (p stationIdx) b.1.1, hunit (p stationIdx) b.1.2, sub_self]
  have hv_vlbi : vlbiFisher p rE w_vlbi *ᵥ posFlatEquiv K (V ∘ p) = 0 := by
    rw [vlbiFisher_def, fisherMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hHvlbi, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [jointPositionalFisher_def, indirectTieFisher_def, Matrix.add_mulVec, Matrix.add_mulVec,
    hv_int, hv_es, hv_vlbi, add_zero, add_zero]

/-- On an affinely spanning lunar cluster with pairwise distinct positions, positive range weights,
nonnegative VLBI weights, and spanning Earth-to-satellite directions at each Earth station, a
vector `v` lies in the kernel of `jointPositionalFisher` iff `v = posFlatEquiv K (V ∘ p)` for a
unique `V` in `earthRigidStabilizer rE`. -/
theorem mem_ker_jointPositionalFisher_iff {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin nE,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx nE K → ℝ} {w_vlbi : EarthPairIdx nE → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) (hw_vlbi : ∀ b, 0 ≤ w_vlbi b)
    (v : PosCoord K → ℝ) :
    v ∈ LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin ↔
      ∃! V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        V ∈ earthRigidStabilizer rE ∧ v = posFlatEquiv K (V ∘ p) := by
  have hinj_rest := restrictToConfig_injective_of_affineSpan_eq_top hp
  constructor
  · intro hv
    have hpsd_ind := posSemidef_indirectTieFisher p rE (fun e ↦ (hw_int e).le)
      (fun ek ↦ (hw_es ek).le)
    have hpsd_vlbi := posSemidef_vlbiFisher p rE hw_vlbi
    rw [jointPositionalFisher_def, ker_add_of_posSemidef hpsd_ind hpsd_vlbi,
      Submodule.mem_inf] at hv
    obtain ⟨hv_ind, -⟩ := hv
    have hpsd_int : (internalRangeFisher p w_int).PosSemidef := by
      rw [internalRangeFisher_def]; exact posSemidef_fisherMatrix _ fun e ↦ (hw_int e).le
    have hpsd_es : (earthSatRangeFisher p rE w_es).PosSemidef := by
      rw [earthSatRangeFisher_def]; exact posSemidef_fisherMatrix _ fun ek ↦ (hw_es ek).le
    rw [indirectTieFisher_def, ker_add_of_posSemidef hpsd_int hpsd_es, Submodule.mem_inf] at hv_ind
    obtain ⟨hv_int, hv_es⟩ := hv_ind
    rw [ker_internalRangeFisher_eq_span_rigidGen p hp hdist hw_int] at hv_int
    let u : ClusterPos K := (posFlatEquiv K).symm v
    have hv_eq : posFlatEquiv K u = v := (posFlatEquiv K).apply_symm_apply v
    have hutriv : u ∈ trivialFlexSubmodule p := by
      rw [← span_rigidGen_eq_trivialFlexSubmodule p]
      have himg := Submodule.mem_map_of_mem (f := (posFlatEquiv K).symm.toLinearMap) hv_int
      rw [Submodule.map_span, ← Set.range_comp] at himg
      have hcomp : ((posFlatEquiv K).symm ∘ (posFlatEquiv K ∘ rigidGen p)) = rigidGen p := by
        ext m q a; simp
      simpa only [LinearEquiv.coe_toLinearMap, hcomp] using himg
    obtain ⟨V, hVrig, hVp⟩ := mem_trivialFlexSubmodule_iff.mp hutriv
    have hHes : earthSatRangeJacobian p rE *ᵥ posFlatEquiv K (V ∘ p) = 0 := by
      rw [hVp, hv_eq]
      exact (fisherMatrix_mulVec_eq_zero_iff (earthSatRangeJacobian p rE) hw_es v).mp
        (by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, earthSatRangeFisher_def] at hv_es)
    have hVrE : ∀ e : Fin nE, V (rE e) = 0 := fun e ↦ by
      have hgen : ∀ k : Fin K, ⟪p (satIdx k) - rE e, V (rE e)⟫_ℝ = 0 := fun k ↦ by
        by_cases hne : p (satIdx k) = rE e
        · simp [hne]
        · have hrow := congrFun hHes (e, k)
          rw [earthSatRangeJacobian_mulVec, Pi.zero_apply, unitDir_def, real_inner_smul_left,
            mul_eq_zero] at hrow
          have hchord := hrow.resolve_left
            (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
          dsimp only [Function.comp_apply] at hchord
          rwa [inner_sub_rigidMotion_eq_eval hVrig (p (satIdx k)) (rE e)] at hchord
      have hall : ∀ w ∈ Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e),
          ⟪w, V (rE e)⟫_ℝ = 0 := fun w hw ↦ by
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
        obtain ⟨k, rfl⟩ := hz; exact hgen k
      have hself := hall (V (rE e)) (hspan_es e ▸ Submodule.mem_top)
      rw [real_inner_self_eq_norm_sq] at hself
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
    refine ⟨V, ⟨⟨hVrig, hVrE⟩, by rw [hVp, hv_eq]⟩, fun W ⟨hW, hWv⟩ ↦ ?_⟩
    have hVWp : V ∘ p = W ∘ p := (posFlatEquiv K).injective (by rw [hVp, hv_eq, hWv])
    have heq_sub : (⟨W, hW.1⟩ : infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) =
        ⟨V, hVrig⟩ :=
      hinj_rest (by simpa only [LinearMap.domRestrict_apply, restrictToConfig_def] using hVWp.symm)
    exact congrArg Subtype.val heq_sub
  · rintro ⟨V, ⟨hV, rfl⟩, -⟩
    exact earthRigidStabilizer_mem_ker_jointPositionalFisher p rE w_int w_es w_vlbi hV

/-- Linear equivalence identifying the kernel of `jointPositionalFisher` with the Earth-station
rigid-motion stabilizer `earthRigidStabilizer rE`. -/
def ker_jointPositionalFisher_equiv_earthRigidStabilizer {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin nE,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx nE K → ℝ} {w_vlbi : EarthPairIdx nE → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin ≃ₗ[ℝ]
      earthRigidStabilizer rE :=
  let toKer : earthRigidStabilizer rE →ₗ[ℝ]
      LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin :=
    { toFun := fun V ↦
        ⟨posFlatEquiv K (V.1 ∘ p),
          earthRigidStabilizer_mem_ker_jointPositionalFisher p rE w_int w_es w_vlbi V.2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext ⟨q, a⟩; simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext ⟨q, a⟩; simp }
  (LinearEquiv.ofBijective toKer ⟨by
    refine (injective_iff_map_eq_zero toKer).mpr fun V hV0 ↦ Subtype.ext ?_
    have hflat : posFlatEquiv K (V.1 ∘ p) = 0 := congrArg Subtype.val hV0
    have hcomp : V.1 ∘ p = 0 := (posFlatEquiv K).injective (hflat.trans (map_zero _).symm)
    have hsub : (⟨V.1, V.2.1⟩ : infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) = 0 :=
      (injective_iff_map_eq_zero _).mp (restrictToConfig_injective_of_affineSpan_eq_top hp) _
        (by simpa only [LinearMap.domRestrict_apply, restrictToConfig_def] using hcomp)
    exact congrArg (Subtype.val (p := fun v ↦ v ∈ infinitesimalRigidMotionSubmodule _)) hsub,
  fun v ↦ by
    obtain ⟨V, ⟨hV, hv_eq⟩, -⟩ :=
      (mem_ker_jointPositionalFisher_iff p rE hp hdist hspan_es hw_int hw_es hw_vlbi v.1).mp v.2
    exact ⟨⟨V, hV⟩, Subtype.ext hv_eq.symm⟩⟩).symm

/-- Dimension equality between `ker jointPositionalFisher` and `earthRigidStabilizer rE`. -/
theorem finrank_ker_jointPositionalFisher_eq_stabilizer {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin nE,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx nE K → ℝ} {w_vlbi : EarthPairIdx nE → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    Module.finrank ℝ (LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin) =
      Module.finrank ℝ (earthRigidStabilizer rE) :=
  (ker_jointPositionalFisher_equiv_earthRigidStabilizer p rE hp hdist hspan_es hw_int hw_es
    hw_vlbi).finrank_eq

/-! ### 2. The Three-Station Datum-Defect Ladder (`6 → 3 → 1 → 0`) -/

private lemma crossVec_self (u : EuclideanSpace ℝ (Fin 3)) : crossVec u u = 0 := by
  ext i; simp [crossVec_def]

private lemma crossVec_zero_right (ω : EuclideanSpace ℝ (Fin 3)) : crossVec ω 0 = 0 := by
  simpa only [crossVecLM_apply] using map_zero (crossVecLM ω)

private lemma isInfinitesimalRigidMotion_crossVec_sub (ω x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsInfinitesimalRigidMotion (fun x ↦ crossVec ω (x - x₀)) := by
  rw [isInfinitesimalRigidMotion_iff]
  intro x y
  have hsub : crossVec ω (x - x₀) - crossVec ω (y - x₀) = crossVec ω (x - y) := by
    rw [← crossVec_sub_right]; congr 1; abel
  rw [hsub, real_inner_comm]
  exact inner_crossVec_self_right ω (x - y)

private lemma exists_omega_of_rigidMotion_apply_eq_zero
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : IsInfinitesimalRigidMotion V) {x₀ : EuclideanSpace ℝ (Fin 3)} (hV₀ : V x₀ = 0) :
    ∃! ω : EuclideanSpace ℝ (Fin 3), ∀ x : EuclideanSpace ℝ (Fin 3), V x = crossVec ω (x - x₀) := by
  obtain ⟨A, hA, b, hAb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hV
  obtain ⟨ω, hω, hω_uniq⟩ := existsUnique_crossVec_of_isSkewSymmetric hA
  have hb : b = -crossVec ω x₀ := by
    have h0 := hV₀; rw [hAb x₀, hω x₀] at h0; exact eq_neg_of_add_eq_zero_right h0
  refine ⟨ω, fun x ↦ by rw [hAb x, hω x, hb, ← sub_eq_add_neg, ← crossVec_sub_right],
    fun ω' hω' ↦ hω_uniq ω' fun z ↦ ?_⟩
  have hz := hω' (z + x₀)
  rw [add_sub_cancel_right] at hz
  have hzω : V (z + x₀) = crossVec ω z := by
    rw [hAb (z + x₀), hω (z + x₀), hb, ← sub_eq_add_neg, ← crossVec_sub_right, add_sub_cancel_right]
  exact (hω z).trans (hzω.symm.trans hz)

private lemma exists_crossVec_ne_zero_left {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) :
    ∃ ω : EuclideanSpace ℝ (Fin 3), crossVec ω d ≠ 0 := by
  by_cases h0 : d 0 ≠ 0
  · refine ⟨!₂[0, 1, 0], fun hc ↦ h0 ?_⟩
    simpa [crossVec_def, cross_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  · push Not at h0
    by_cases h1 : d 1 ≠ 0
    · refine ⟨!₂[1, 0, 0], fun hc ↦ h1 ?_⟩
      simpa [crossVec_def, cross_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
    · push Not at h1
      have h2ne : d 2 ≠ 0 := fun h2 ↦ hd (by ext i; fin_cases i <;> assumption)
      refine ⟨!₂[1, 0, 0], fun hc ↦ h2ne ?_⟩
      simpa [crossVec_def, cross_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc

private lemma eq_smul_of_crossVec_eq_zero {ω d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0)
    (hcross : crossVec ω d = 0) : ∃ c : ℝ, ω = c • d := by
  have hnorm_ne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  refine ⟨⟪ω, d⟫_ℝ / ‖d‖ ^ 2, ?_⟩
  have hc0 : ω 1 * d 2 - ω 2 * d 1 = 0 := by
    simpa [crossVec_def, cross_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hcross
  have hc1 : ω 2 * d 0 - ω 0 * d 2 = 0 := by
    simpa [crossVec_def, cross_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hcross
  have hc2 : ω 0 * d 1 - ω 1 * d 0 = 0 := by
    simpa [crossVec_def, cross_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hcross
  have hsq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hinn : ⟪ω, d⟫_ℝ = ω 0 * d 0 + ω 1 * d 1 + ω 2 * d 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    ring
  have hkey : ∀ i : Fin 3, ‖d‖ ^ 2 * ω i = ⟪ω, d⟫_ℝ * d i := fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rw [hsq, hinn]
    rcases hi with rfl | rfl | rfl
    · linear_combination d 1 * hc2 - d 2 * hc1
    · linear_combination d 2 * hc0 - d 0 * hc2
    · linear_combination d 0 * hc1 - d 1 * hc0
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc ω i = ‖d‖ ^ 2 * ω i / ‖d‖ ^ 2 := (mul_div_cancel_left₀ (ω i) hnorm_ne).symm
    _ = ⟪ω, d⟫_ℝ / ‖d‖ ^ 2 * d i := by rw [hkey i, div_mul_eq_mul_div]

/-- With zero Earth stations, `earthRigidStabilizer rE` is the full 6-dimensional submodule of
infinitesimal rigid motions of `ℝ³`. -/
theorem earthRigidStabilizer_zero_eq (rE : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    earthRigidStabilizer rE = infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)) := by
  ext v
  simp only [mem_earthRigidStabilizer_iff, mem_infinitesimalRigidMotionSubmodule_iff,
    and_iff_left_iff_imp]
  exact fun _ e ↦ e.elim0

/-- With `nE = 0` Earth stations, `earthRigidStabilizer rE` has dimension `6`. -/
theorem finrank_earthRigidStabilizer_zero (rE : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (earthRigidStabilizer rE) = 6 := by
  rw [earthRigidStabilizer_zero_eq rE, finrank_infinitesimalRigidMotionSubmodule]

/-- With `nE = 0` Earth stations, the joint positional Fisher matrix has kernel dimension `6`. -/
theorem finrank_ker_joint_zero_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 0 → EuclideanSpace ℝ (Fin 3)) (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hdist : Pairwise fun a b ↦ p a ≠ p b) {w_int : PairIdx K → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (w_es : EarthSatIdx 0 K → ℝ) (w_vlbi : EarthPairIdx 0 → ℝ) :
    Module.finrank ℝ (LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin) =
      6 := by
  rw [finrank_ker_jointPositionalFisher_eq_stabilizer p rE hp hdist (fun e ↦ e.elim0) hw_int
    (fun ek ↦ ek.1.elim0) (fun b ↦ b.1.1.elim0), finrank_earthRigidStabilizer_zero]

/-- With a single Earth station `rE 0`, `earthRigidStabilizer rE` is linearly isomorphic to `ℝ³`
via `ω ↦ (x ↦ ω × (x - rE 0))` (rotations of the lunar cluster about `rE 0`). -/
def earthRigidStabilizerOneEquiv (rE : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    earthRigidStabilizer rE ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let toStab : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] earthRigidStabilizer rE :=
    { toFun := fun ω ↦
        ⟨fun x ↦ crossVec ω (x - rE 0),
          ⟨isInfinitesimalRigidMotion_crossVec_sub ω (rE 0),
            fun e ↦ by rw [Fin.eq_zero e]; dsimp only; rw [sub_self, crossVec_zero_right]⟩⟩
      map_add' := fun ω₁ ω₂ ↦ Subtype.ext <| funext fun x ↦ crossVec_add_left ω₁ ω₂ (x - rE 0)
      map_smul' := fun c ω ↦ Subtype.ext <| funext fun x ↦ crossVec_smul_left c ω (x - rE 0) }
  (LinearEquiv.ofBijective toStab
    ⟨by
      refine (injective_iff_map_eq_zero toStab).mpr fun ω hω ↦ ?_
      have hzero : ∀ x, crossVec ω (x - rE 0) = 0 := fun x ↦ by
        simpa only [toStab, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, Pi.zero_apply]
          using congrFun (congrArg Subtype.val hω) x
      exact (exists_omega_of_rigidMotion_apply_eq_zero
        (isInfinitesimalRigidMotion_crossVec_sub 0 (rE 0))
        (by simp [crossVec_zero_left])).unique
        (fun x ↦ by rw [hzero x, crossVec_zero_left]) (fun _ ↦ rfl),
    fun V ↦ by
      obtain ⟨ω, hω, -⟩ := exists_omega_of_rigidMotion_apply_eq_zero V.2.1 (V.2.2 0)
      exact ⟨ω, Subtype.ext (funext hω).symm⟩⟩).symm

/-- With `nE = 1` Earth station, `earthRigidStabilizer rE` has dimension `3`. -/
theorem finrank_earthRigidStabilizer_one (rE : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (earthRigidStabilizer rE) = 3 := by
  rw [(earthRigidStabilizerOneEquiv rE).finrank_eq, finrank_euclideanSpace_fin]

/-- With `nE = 1` Earth station and spanning Earth-to-satellite directions, the joint positional
Fisher kernel has exact dimension `3`. -/
theorem finrank_ker_joint_one_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 1 → EuclideanSpace ℝ (Fin 3)) (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin 1,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx 1 K → ℝ} (hw_int : ∀ e, 0 < w_int e)
    (hw_es : ∀ ek, 0 < w_es ek) (w_vlbi : EarthPairIdx 1 → ℝ) :
    Module.finrank ℝ (LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin) =
      3 := by
  rw [finrank_ker_jointPositionalFisher_eq_stabilizer p rE hp hdist hspan_es hw_int hw_es
    (fun b ↦ by exfalso; omega), finrank_earthRigidStabilizer_one]

/-- With `nE = 1` Earth station distinct from the lunar surface station, the lunar surface
station's 3-D position block is unobservable under `jointPositionalFisher`. -/
theorem not_isBlockObservable_joint_one_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 1 → EuclideanSpace ℝ (Fin 3)) (hne : p stationIdx ≠ rE 0)
    (w_int : PairIdx K → ℝ) (w_es : EarthSatIdx 1 K → ℝ) (w_vlbi : EarthPairIdx 1 → ℝ) :
    ¬ IsBlockObservable stationPosEmbed (jointPositionalFisher p rE w_int w_es w_vlbi) := by
  rw [isBlockObservable_stationPosEmbed_iff]
  intro hobs
  obtain ⟨ω, hω_ne⟩ := exists_crossVec_ne_zero_left (sub_ne_zero.mpr hne)
  let V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ crossVec ω (x - rE 0)
  have hV : V ∈ earthRigidStabilizer rE :=
    ⟨isInfinitesimalRigidMotion_crossVec_sub ω (rE 0),
      fun e ↦ by rw [Fin.eq_zero e]; simp [V, crossVec_zero_right]⟩
  exact hω_ne (hobs (V ∘ p)
    (earthRigidStabilizer_mem_ker_jointPositionalFisher p rE w_int w_es w_vlbi hV))

/-- For two distinct Earth stations `rE 0 ≠ rE 1`, an ambient map `V` belongs to
`earthRigidStabilizer rE` iff `V` is a scalar multiple of the axial rotation about the chord
`rE 1 - rE 0`. -/
theorem mem_earthRigidStabilizer_two_iff {rE : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (hne : rE 0 ≠ rE 1) (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    V ∈ earthRigidStabilizer rE ↔
      ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), V x = c • crossVec (rE 1 - rE 0) (x - rE 0) := by
  constructor
  · intro ⟨hV, hVrE⟩
    obtain ⟨ω, hω, -⟩ := exists_omega_of_rigidMotion_apply_eq_zero hV (hVrE 0)
    obtain ⟨c, rfl⟩ := eq_smul_of_crossVec_eq_zero (sub_ne_zero.mpr hne.symm)
      (by rw [← hω (rE 1), hVrE 1])
    exact ⟨c, fun x ↦ by rw [hω x, crossVec_smul_left]⟩
  · rintro ⟨c, hc⟩
    rw [show V = fun x ↦ crossVec (c • (rE 1 - rE 0)) (x - rE 0) by
      ext x i; rw [hc x, crossVec_smul_left]]
    refine ⟨isInfinitesimalRigidMotion_crossVec_sub _ (rE 0), fun e ↦ ?_⟩
    fin_cases e <;> simp [crossVec_zero_right, crossVec_smul_left, crossVec_self]

/-- For two distinct Earth stations `rE 0 ≠ rE 1`, `earthRigidStabilizer rE` is linearly
isomorphic to `ℝ` via `c ↦ (x ↦ c • ((rE 1 - rE 0) × (x - rE 0)))`. -/
def earthRigidStabilizerTwoEquiv {rE : Fin 2 → EuclideanSpace ℝ (Fin 3)} (hne : rE 0 ≠ rE 1) :
    earthRigidStabilizer rE ≃ₗ[ℝ] ℝ :=
  let toStab : ℝ →ₗ[ℝ] earthRigidStabilizer rE :=
    { toFun := fun c ↦
        ⟨fun x ↦ c • crossVec (rE 1 - rE 0) (x - rE 0),
          (mem_earthRigidStabilizer_two_iff hne _).mpr ⟨c, fun _ ↦ rfl⟩⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| funext fun x ↦ add_smul c₁ c₂ _
      map_smul' := fun a c ↦ Subtype.ext <| funext fun x ↦ mul_smul a c _ }
  (LinearEquiv.ofBijective toStab
    ⟨by
      refine (injective_iff_map_eq_zero toStab).mpr fun c hc ↦ ?_
      have hzero : ∀ x, c • crossVec (rE 1 - rE 0) (x - rE 0) = 0 := fun x ↦ by
        simpa only [toStab, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, Pi.zero_apply]
          using congrFun (congrArg Subtype.val hc) x
      obtain ⟨u, hu⟩ := exists_crossVec_ne_zero_left (sub_ne_zero.mpr hne.symm)
      have hu_right : crossVec (rE 1 - rE 0) u ≠ 0 := fun h0 ↦ hu <| by
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
        have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
        have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
        have h02 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
        simp only [crossVec_def, vec3ToEucl_apply, cross_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] at h00 h01 h02
        rcases hi with rfl | rfl | rfl
        · change crossVec u (rE 1 - rE 0) 0 = 0
          simp only [crossVec_def, vec3ToEucl_apply, cross_apply, Matrix.cons_val_zero]; linarith
        · change crossVec u (rE 1 - rE 0) 1 = 0
          simp only [crossVec_def, vec3ToEucl_apply, cross_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero]; linarith
        · change crossVec u (rE 1 - rE 0) 2 = 0
          simp only [crossVec_def, vec3ToEucl_apply, cross_apply, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; linarith
      have heval := hzero (u + rE 0)
      rw [add_sub_cancel_right] at heval
      exact (smul_eq_zero.mp heval).resolve_right hu_right,
    fun V ↦ by
      obtain ⟨c, hc⟩ := (mem_earthRigidStabilizer_two_iff hne V.1).mp V.2
      exact ⟨c, Subtype.ext (funext hc).symm⟩⟩).symm

/-- With `nE = 2` distinct Earth stations, `earthRigidStabilizer rE` has dimension `1`. -/
theorem finrank_earthRigidStabilizer_two {rE : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (hne : rE 0 ≠ rE 1) :
    Module.finrank ℝ (earthRigidStabilizer rE) = 1 := by
  rw [(earthRigidStabilizerTwoEquiv hne).finrank_eq, Module.finrank_self]

/-- With `nE = 2` distinct Earth stations and spanning Earth-to-satellite directions, the joint
positional Fisher kernel has exact dimension `1`. -/
theorem finrank_ker_joint_two_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 2 → EuclideanSpace ℝ (Fin 3)) (hne : rE 0 ≠ rE 1)
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin 2,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx 2 K → ℝ} {w_vlbi : EarthPairIdx 2 → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    Module.finrank ℝ (LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin) =
      1 := by
  rw [finrank_ker_jointPositionalFisher_eq_stabilizer p rE hp hdist hspan_es hw_int hw_es hw_vlbi,
    finrank_earthRigidStabilizer_two hne]

/-- With `nE = 2` Earth stations not collinear with the lunar surface station, the surface
station's 3-D position block remains unobservable under `jointPositionalFisher`. -/
theorem not_isBlockObservable_joint_two_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (hnoncol : crossVec (rE 1 - rE 0) (p stationIdx - rE 0) ≠ 0)
    (w_int : PairIdx K → ℝ) (w_es : EarthSatIdx 2 K → ℝ) (w_vlbi : EarthPairIdx 2 → ℝ) :
    ¬ IsBlockObservable stationPosEmbed (jointPositionalFisher p rE w_int w_es w_vlbi) := by
  rw [isBlockObservable_stationPosEmbed_iff]
  intro hobs
  let V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ crossVec (rE 1 - rE 0) (x - rE 0)
  have hV : V ∈ earthRigidStabilizer rE :=
    ⟨isInfinitesimalRigidMotion_crossVec_sub _ (rE 0),
      fun e ↦ by fin_cases e <;> simp [V, crossVec_zero_right, crossVec_self]⟩
  exact hnoncol (hobs (V ∘ p)
    (earthRigidStabilizer_mem_ker_jointPositionalFisher p rE w_int w_es w_vlbi hV))

/-- Three affinely independent (non-collinear) Earth stations annihilate all infinitesimal rigid
motions: `earthRigidStabilizer rE = ⊥`. -/
theorem earthRigidStabilizer_three_eq_bot {rE : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hrE : AffineIndependent ℝ rE) :
    earthRigidStabilizer rE = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro V ⟨hV, hVrE⟩
  obtain ⟨ω, hω, -⟩ := exists_omega_of_rigidMotion_apply_eq_zero hV (hVrE 0)
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ rE 0).mp hrE
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hd₁ : rE 1 - rE 0 ≠ 0 := by simpa only [vsub_eq_sub] using hli.ne_zero i₁
  have hd₂ : rE 2 - rE 0 ≠ 0 := by simpa only [vsub_eq_sub] using hli.ne_zero i₂
  obtain ⟨a₁, ha₁⟩ := eq_smul_of_crossVec_eq_zero hd₁ (by rw [← hω (rE 1), hVrE 1])
  obtain ⟨a₂, ha₂⟩ := eq_smul_of_crossVec_eq_zero hd₂ (by rw [← hω (rE 2), hVrE 2])
  let coeff : {x : Fin 3 // x ≠ 0} → ℝ := fun i ↦ if i = i₁ then a₁ else -a₂
  have hsum : ∑ i : {x : Fin 3 // x ≠ 0}, coeff i • (rE i -ᵥ rE 0) = 0 := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by decide
    have h21 : i₂ ≠ i₁ := by decide
    rw [huniv, Finset.sum_pair h21.symm]
    simp only [coeff, h21, ite_true, ite_false]
    dsimp only [i₁, i₂]
    rw [vsub_eq_sub, vsub_eq_sub, neg_smul, ← sub_eq_add_neg, ← ha₁, ← ha₂, sub_self]
  have ha₁0 : a₁ = 0 := by simpa [coeff] using Fintype.linearIndependent_iff.mp hli coeff hsum i₁
  ext x i
  rw [hω x, ha₁, ha₁0, zero_smul, crossVec_zero_left]
  rfl

/-- With `nE = 3` non-collinear Earth stations, `earthRigidStabilizer rE` has dimension `0`. -/
theorem finrank_earthRigidStabilizer_three {rE : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hrE : AffineIndependent ℝ rE) :
    Module.finrank ℝ (earthRigidStabilizer rE) = 0 := by
  rw [earthRigidStabilizer_three_eq_bot hrE, finrank_bot]

/-- With `nE = 3` non-collinear Earth stations and spanning Earth-to-satellite directions, the
joint positional Fisher kernel has dimension `0` (datum defect completely closed). -/
theorem finrank_ker_joint_three_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hrE : AffineIndependent ℝ rE)
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin 3,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx 3 K → ℝ} {w_vlbi : EarthPairIdx 3 → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    Module.finrank ℝ (LinearMap.ker (jointPositionalFisher p rE w_int w_es w_vlbi).mulVecLin) =
      0 := by
  rw [finrank_ker_jointPositionalFisher_eq_stabilizer p rE hp hdist hspan_es hw_int hw_es hw_vlbi,
    finrank_earthRigidStabilizer_three hrE]

/-- At `nE = 3` non-collinear Earth stations, `jointPositionalFisher` is strictly positive
definite and the lunar surface station's absolute 3-D position block is observable. -/
theorem posDef_and_isBlockObservable_joint_three_earth {K : ℕ} (p : ClusterPos K)
    (rE : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hrE : AffineIndependent ℝ rE)
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdist : Pairwise fun a b ↦ p a ≠ p b)
    (hspan_es : ∀ e : Fin 3,
      Submodule.span ℝ (Set.range fun k : Fin K ↦ p (satIdx k) - rE e) = ⊤)
    {w_int : PairIdx K → ℝ} {w_es : EarthSatIdx 3 K → ℝ} {w_vlbi : EarthPairIdx 3 → ℝ}
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    (jointPositionalFisher p rE w_int w_es w_vlbi).PosDef ∧
      IsBlockObservable stationPosEmbed (jointPositionalFisher p rE w_int w_es w_vlbi) := by
  classical
  let M := jointPositionalFisher p rE w_int w_es w_vlbi
  have hpsd : M.PosSemidef := posSemidef_jointPositionalFisher p rE
    (fun e ↦ (hw_int e).le) (fun ek ↦ (hw_es ek).le) hw_vlbi
  have hker : LinearMap.ker M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp
      (finrank_ker_joint_three_earth p rE hrE hp hdist hspan_es hw_int hw_es hw_vlbi)
  have hpd : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
    refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hz ↦ hx ?_
    have hmem : x ∈ LinearMap.ker M.mulVecLin := hpsd.dotProduct_mulVec_zero_iff.mp hz.symm
    rwa [hker, Submodule.mem_bot] at hmem
  exact ⟨hpd, (isBlockObservable_iff_forall_single stationPosEmbed M).mpr
    fun i ↦ isObservableDir_of_posDef hpd _⟩

/-- Concrete 3-D witness of the three-station threshold on a three-satellite lunar cluster `p` and
three non-collinear Earth stations `rE`: restricting to the first `1`, `2`, and `3` Earth stations
yields joint positional Fisher kernel dimensions `3, 1, 0`, with the surface station unobservable
at `1` and `2` Earth stations and strictly positive definite / observable at `3`. -/
theorem three_station_threshold_witness :
    ∃ (p : ClusterPos 3) (rE : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ rE ∧
      affineSpan ℝ (Set.range p) = ⊤ ∧
      (Pairwise fun a b ↦ p a ≠ p b) ∧
      (Module.finrank ℝ
        (LinearMap.ker (jointPositionalFisher p (fun _ : Fin 1 ↦ rE 0) 1 1 1).mulVecLin) = 3 ∧
        ¬ IsBlockObservable stationPosEmbed
          (jointPositionalFisher p (fun _ : Fin 1 ↦ rE 0) 1 1 1)) ∧
      (Module.finrank ℝ
        (LinearMap.ker
          (jointPositionalFisher p (fun i : Fin 2 ↦ rE (Fin.castLE (by decide) i)) 1 1 1).mulVecLin)
            = 1 ∧
        ¬ IsBlockObservable stationPosEmbed
          (jointPositionalFisher p (fun i : Fin 2 ↦ rE (Fin.castLE (by decide) i)) 1 1 1)) ∧
      (Module.finrank ℝ (LinearMap.ker (jointPositionalFisher p rE 1 1 1).mulVecLin) = 0 ∧
        (jointPositionalFisher p rE 1 1 1).PosDef ∧
        IsBlockObservable stationPosEmbed (jointPositionalFisher p rE 1 1 1)) := by
  let p : ClusterPos 3 := Sum.elim (fun _ ↦ !₂[0, 0, 2]) ![!₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1]]
  let rE : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]]
  have hpSt : p stationIdx = !₂[0, 0, 2] := rfl
  have hpSat : ∀ k : Fin 3,
      p (satIdx k) = (![!₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1]] : Fin 3 → _) k := fun _ ↦ rfl
  have hrE : AffineIndependent ℝ rE := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ rE 0, Fintype.linearIndependent_iff]
    intro g hg i
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by decide
    have h21 : i₂ ≠ i₁ := by decide
    rw [show ∑ j : {x : Fin 3 // x ≠ 0}, g j • (rE j -ᵥ rE 0) =
        g i₁ • (rE 1 - rE 0) + g i₂ • (rE 2 - rE 0) from by
      rw [huniv, Finset.sum_pair h21.symm]; rfl] at hg
    have hg1 : g i₁ = 0 := by simpa [rE] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have hg2 : g i₂ = 0 := by simpa [rE] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have hi : i = i₁ ∨ i = i₂ := by fin_cases i <;> decide
    rcases hi with rfl | rfl <;> assumption
  have hp : affineSpan ℝ (Set.range p) = ⊤ := by
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    let D := (affineSpan ℝ (Set.range p)).direction
    have hd1 : p (satIdx 1) -ᵥ p (satIdx 0) ∈ D := by
      dsimp only [D]; rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
    have hd2 : p (satIdx 2) -ᵥ p (satIdx 0) ∈ D := by
      dsimp only [D]; rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
    have hd3 : p stationIdx -ᵥ p (satIdx 0) ∈ D := by
      dsimp only [D]; rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
    have hmem_dir : x 0 • (p (satIdx 1) -ᵥ p (satIdx 0)) + x 1 • (p (satIdx 2) -ᵥ p (satIdx 0)) +
        (x 2 - 1) • (p stationIdx -ᵥ p (satIdx 0)) ∈ D :=
      D.add_mem (D.add_mem (D.smul_mem (x 0) hd1) (D.smul_mem (x 1) hd2))
        (D.smul_mem (x 2 - 1) hd3)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hmem_dir
      (mem_affineSpan ℝ (Set.mem_range_self (satIdx 0)))
    have hEq : (x 0 • (p (satIdx 1) -ᵥ p (satIdx 0)) + x 1 • (p (satIdx 2) -ᵥ p (satIdx 0)) +
        (x 2 - 1) • (p stationIdx -ᵥ p (satIdx 0))) +ᵥ p (satIdx 0) = x := by
      ext a
      fin_cases a
      · simp [hpSt, hpSat]
      · simp [hpSt, hpSat]
      · simp [hpSt, hpSat]; ring
    rwa [hEq] at hmem
  have hdist : Pairwise fun a b ↦ p a ≠ p b := by
    intro a b hab heq
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · exact hab rfl
    · fin_cases j <;>
        (have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq; simp [p] at h)
    · fin_cases i <;>
        (have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq; simp [p] at h)
    · fin_cases i <;> fin_cases j
      · exact hab rfl
      · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq; simp [p] at h
      · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq; simp [p] at h
      · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq; simp [p] at h
      · exact hab rfl
      · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq; simp [p] at h
      · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq; simp [p] at h
      · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq; simp [p] at h
      · exact hab rfl
  have hspan_es : ∀ e : Fin 3,
      Submodule.span ℝ (Set.range fun k : Fin 3 ↦ p (satIdx k) - rE e) = ⊤ := fun e ↦ by
    rw [Submodule.eq_top_iff']
    intro x
    let W := Submodule.span ℝ (Set.range fun k : Fin 3 ↦ p (satIdx k) - rE e)
    have hv0 : p (satIdx 0) - rE e ∈ W := Submodule.subset_span (Set.mem_range_self 0)
    have hv1 : p (satIdx 1) - rE e ∈ W := Submodule.subset_span (Set.mem_range_self 1)
    have hv2 : p (satIdx 2) - rE e ∈ W := Submodule.subset_span (Set.mem_range_self 2)
    have he1 : p (satIdx 1) - p (satIdx 0) ∈ W := by
      simpa only [sub_sub_sub_cancel_right] using W.sub_mem hv1 hv0
    have he2 : p (satIdx 2) - p (satIdx 0) ∈ W := by
      simpa only [sub_sub_sub_cancel_right] using W.sub_mem hv2 hv0
    have hrEz : rE e 2 = 0 := by fin_cases e <;> rfl
    have he3 : (p (satIdx 0) - rE e) - (p (satIdx 0) - rE e) 0 • (p (satIdx 1) - p (satIdx 0)) -
        (p (satIdx 0) - rE e) 1 • (p (satIdx 2) - p (satIdx 0)) ∈ W :=
      W.sub_mem (W.sub_mem hv0 (W.smul_mem _ he1)) (W.smul_mem _ he2)
    have hx := W.add_mem (W.add_mem (W.smul_mem (x 0) he1) (W.smul_mem (x 1) he2))
      (W.smul_mem (x 2) he3)
    have hEq : x 0 • (p (satIdx 1) - p (satIdx 0)) + x 1 • (p (satIdx 2) - p (satIdx 0)) +
        x 2 • ((p (satIdx 0) - rE e) -
          (p (satIdx 0) - rE e) 0 • (p (satIdx 1) - p (satIdx 0)) -
          (p (satIdx 0) - rE e) 1 • (p (satIdx 2) - p (satIdx 0))) = x := by
      ext a
      fin_cases a <;> simp [hpSat, hrEz]
    rwa [hEq] at hx
  have hne1 : p stationIdx ≠ rE 0 := fun h ↦ by
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp [hpSt, rE] at hz
  have hne01 : rE 0 ≠ rE 1 := fun h ↦ by
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [rE] at hx
  have hnoncol : crossVec (rE 1 - rE 0) (p stationIdx - rE 0) ≠ 0 := fun h ↦ by
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp [crossVec_def, cross_apply, hpSt, rE] at hy
  let rE₁ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ rE 0
  let rE₂ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ rE (Fin.castLE (by decide) i)
  exact ⟨p, rE, hrE, hp, hdist,
    ⟨finrank_ker_joint_one_earth p rE₁ hp hdist (fun _ ↦ hspan_es 0)
      (fun _ ↦ one_pos) (fun _ ↦ one_pos) 1,
      not_isBlockObservable_joint_one_earth p rE₁ hne1 1 1 1⟩,
    ⟨finrank_ker_joint_two_earth p rE₂ hne01 hp hdist
      (fun i ↦ hspan_es (Fin.castLE (by decide) i))
      (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one),
      not_isBlockObservable_joint_two_earth p rE₂ hnoncol 1 1 1⟩,
    ⟨finrank_ker_joint_three_earth p rE hrE hp hdist hspan_es
      (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one),
      posDef_and_isBlockObservable_joint_three_earth p rE hrE hp hdist hspan_es
        (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one)⟩⟩

/-! ### 3. Observation-Count Starvation vs True Positional Datum Defect -/

/-- Total joint state parameter count `4 * (K + 1)` (`3 + 3K` positions and `1 + K` clocks). -/
def stateParamCount (K : ℕ) : ℕ := 4 * (K + 1)

/-- Definitional unfolding of `stateParamCount`. -/
theorem stateParamCount_def (K : ℕ) : stateParamCount K = 4 * (K + 1) := by rfl

/-- `stateParamCount K` coincides with `Fintype.card (StateCoord K)`. -/
theorem stateParamCount_eq_card (K : ℕ) : stateParamCount K = Fintype.card (StateCoord K) := by
  rw [stateParamCount_def, card_stateCoord]

/-- Single-epoch joint observation count: `1` station clock-sync pseudo-observable, `K`
station-to-satellite links, `K.choose 2` inter-satellite links, `K * nE` Earth-to-satellite links,
and `nE.choose 2` Earth-baseline VLBI delays. -/
def totalObsCount (K nE : ℕ) : ℕ :=
  1 + K + K.choose 2 + K * nE + nE.choose 2

/-- Definitional unfolding of `totalObsCount`. -/
theorem totalObsCount_def (K nE : ℕ) :
    totalObsCount K nE = 1 + K + K.choose 2 + K * nE + nE.choose 2 := by rfl

/-- `totalObsCount K nE` equals the exact cardinality of the disjoint union of observation index
types `Unit ⊕ PairIdx K ⊕ EarthSatIdx nE K ⊕ EarthPairIdx nE`. -/
theorem totalObsCount_eq_card (K nE : ℕ) :
    totalObsCount K nE =
      Fintype.card (Unit ⊕ PairIdx K ⊕ EarthSatIdx nE K ⊕ EarthPairIdx nE) := by
  simp only [totalObsCount_def, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  ring

/-- True positional datum defect `6, 3, 1, 0` as a function of the number `nE` of non-collinear
Earth stations. -/
def truePositionalDefect : ℕ → ℕ
  | 0 => 6
  | 1 => 3
  | 2 => 1
  | _ + 3 => 0

/-- Definitional unfolding of `truePositionalDefect`. -/
theorem truePositionalDefect_def (nE : ℕ) :
    truePositionalDefect nE =
      match nE with
      | 0 => 6
      | 1 => 3
      | 2 => 1
      | _ + 3 => 0 := by rfl

/-- Observation-count under-determination deficit beyond the true positional datum defect:
`stateParamCount K - (totalObsCount K nE + truePositionalDefect nE)`. -/
def obsCountDeficit (K nE : ℕ) : ℕ :=
  stateParamCount K - (totalObsCount K nE + truePositionalDefect nE)

/-- Definitional unfolding of `obsCountDeficit`. -/
theorem obsCountDeficit_def (K nE : ℕ) :
    obsCountDeficit K nE =
      stateParamCount K - (totalObsCount K nE + truePositionalDefect nE) := by rfl

/-- Parameter and observation counts for the sparse default scenario (`K = 3` satellites,
`nE = 6` Earth stations): `16` state parameters, `15` VLBI baselines, `25` non-VLBI observations,
and `40` total observations. -/
theorem sparse_default_counts :
    stateParamCount 3 = 16 ∧
      Nat.choose 6 2 = 15 ∧
      totalObsCount 3 6 - Nat.choose 6 2 = 25 ∧
      totalObsCount 3 6 = 40 := by
  decide

/-- The six-satellite constellation (`K = 6`) has `28` state parameters, is non-starved
(`stateParamCount 6 ≤ totalObsCount 6 nE` and `obsCountDeficit 6 nE = 0`) for every `nE ≥ 1`, and
has `28, 35, 43` observations at `nE = 1, 2, 3`. -/
theorem rich_six_sat_non_starved :
    stateParamCount 6 = 28 ∧
      totalObsCount 6 1 = 28 ∧
      totalObsCount 6 2 = 35 ∧
      totalObsCount 6 3 = 43 ∧
      (∀ nE : ℕ, 1 ≤ nE →
        stateParamCount 6 ≤ totalObsCount 6 nE ∧ obsCountDeficit 6 nE = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, fun nE hnE ↦ ?_⟩
  have hobs : 28 ≤ totalObsCount 6 nE := by
    rw [totalObsCount_def, show Nat.choose 6 2 = 15 by decide]
    omega
  rw [obsCountDeficit_def, stateParamCount_def]
  omega

/-- Six satellites (`6 ≤ K`) is the exact sharp threshold at which the joint network is free of
observation-count starvation across all positive Earth-station counts `nE ≥ 1` (covering `K = 6`
and `K = 8` alike, whereas `K < 6` has `totalObsCount K 1 < stateParamCount K`). -/
theorem non_starved_iff_six_le_sat (K : ℕ) :
    (∀ nE : ℕ, 1 ≤ nE → stateParamCount K ≤ totalObsCount K nE) ↔ 6 ≤ K := by
  constructor
  · intro h
    by_contra hlt
    have h1 := h 1 le_rfl
    interval_cases K <;> revert h1 <;> decide
  · intro hK nE hnE
    rw [stateParamCount_def, totalObsCount_def, Nat.choose_two_right]
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 6 := ⟨K - 6, by omega⟩
    rw [show m + 6 - 1 = m + 5 by omega]
    have hdiv : (m + 6) * (m + 5) / 2 ≥ 2 * m + 15 := by
      have hmul : (m + 6) * (m + 5) ≥ 2 * (2 * m + 15) := by nlinarith
      omega
    have hKnE : m + 6 ≤ (m + 6) * nE := Nat.le_mul_of_pos_right (m + 6) hnE
    omega

/-- Exact decomposition of the sparse three-satellite (`K = 3`) apparent ladder `(6, 2, 0)` across
`nE = 1, 2, 3` into the true positional datum defect `(3, 1, 0)` plus an equal observation-count
deficit `(3, 1, 0)`. -/
theorem sparse_three_sat_ladder_decomposition :
    (totalObsCount 3 1, totalObsCount 3 2, totalObsCount 3 3) = (10, 14, 19) ∧
      (truePositionalDefect 1, truePositionalDefect 2, truePositionalDefect 3) = (3, 1, 0) ∧
      (obsCountDeficit 3 1, obsCountDeficit 3 2, obsCountDeficit 3 3) = (3, 1, 0) ∧
      totalObsCount 3 1 + truePositionalDefect 1 + obsCountDeficit 3 1 = stateParamCount 3 ∧
      totalObsCount 3 2 + truePositionalDefect 2 + obsCountDeficit 3 2 = stateParamCount 3 ∧
      (truePositionalDefect 1 + obsCountDeficit 3 1,
        truePositionalDefect 2 + obsCountDeficit 3 2,
        truePositionalDefect 3 + obsCountDeficit 3 3) = (6, 2, 0) := by
  decide

/-- Rank-Nullity lower bounds on any full-state three-satellite Jacobian
`H : Matrix ι (StateCoord 3) ℝ` with positive weights: at `nE = 1` (`10` observations)
`ker (fisherMatrix H w)` has dimension at least `6` (with equality iff `rank H = 10`), and at
`nE = 2` (`14` observations) dimension at least `2` (with equality iff `rank H = 14`). -/
theorem sparse_fullState_nullity_lower_bounds {ι : Type*} [Fintype ι]
    (H : Matrix ι (StateCoord 3) ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    (Fintype.card ι = totalObsCount 3 1 →
      6 ≤ Module.finrank ℝ (LinearMap.ker (fisherMatrix H w).mulVecLin) ∧
        (Module.finrank ℝ (LinearMap.ker (fisherMatrix H w).mulVecLin) = 6 ↔
          Module.finrank ℝ (LinearMap.range H.mulVecLin) = 10)) ∧
    (Fintype.card ι = totalObsCount 3 2 →
      2 ≤ Module.finrank ℝ (LinearMap.ker (fisherMatrix H w).mulVecLin) ∧
        (Module.finrank ℝ (LinearMap.ker (fisherMatrix H w).mulVecLin) = 2 ↔
          Module.finrank ℝ (LinearMap.range H.mulVecLin) = 14)) := by
  have hker : LinearMap.ker (fisherMatrix H w).mulVecLin = LinearMap.ker H.mulVecLin :=
    ker_fisherMatrix_eq_ker H hw
  have hrn : Module.finrank ℝ (LinearMap.range H.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker H.mulVecLin) = 16 := by
    have h := H.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, card_stateCoord 3] at h
    omega
  have hle : Module.finrank ℝ (LinearMap.range H.mulVecLin) ≤ Fintype.card ι := by
    simpa only [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range H.mulVecLin)
  have h10 : totalObsCount 3 1 = 10 := by decide
  have h14 : totalObsCount 3 2 = 14 := by decide
  rw [hker]
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> omega

end Papers.arxiv_2607_02566
