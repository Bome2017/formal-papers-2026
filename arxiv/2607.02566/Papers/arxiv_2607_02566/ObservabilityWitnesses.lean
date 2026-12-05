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

public import Papers.arxiv_2607_02566.EarthFrameTies
public import Papers.arxiv_2607_02566.DatumDefectLadder

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Concrete 3-D Intended-Domain Observability Witnesses

This module constructs explicit non-degenerate 3-D Euclidean terrestrial and lunar network
configurations in `EuclideanSpace ℝ (Fin 3)` that jointly satisfy the geometric hypotheses of the
internal datum-defect theorem, the indirect-tie versus direct-VLBI restore-and-sharpen dichotomy,
the weight-degradation Cramér–Rao divergence and continuity laws, the three-station datum-defect
ladder (`6 → 3 → 1 → 0`), and the far-field plane-of-sky rank-2 ceiling from `arXiv:2607.02566v1`:

1. **Three non-collinear Earth stations** (`earthTriad`): an affinely independent terrestrial
   triangle in the plane `z = 10`, excluding every lunar body with `z ≠ 10` from its affine span.
2. **Sparse polar three-satellite cluster** (`polarSparseCluster`): a lunar surface station at the
   origin with three pairwise distinct satellites in the polar orbital plane `y = 0`, whose
   station-to-satellite look directions have exact rank `2` (leaving a 1-D cross-track positional
   defect under range-only tracking for all positive weights), restored to full positive
   definiteness by `earthTriad` VLBI with `w⁻¹` Cramér–Rao divergence as `w → 0⁺`, while failing
   at `nE = 1` and `nE = 2` Earth stations.
3. **Rich six-satellite constellation** (`richCluster6`): an octahedral six-satellite lunar
   constellation around the surface station (`28` full-state parameters, non-starved for all
   `nE ≥ 1`), simultaneously witnessing the 6-D internal rigid-body defect, all four steps
   `6 → 3 → 1 → 0` of the three-station datum-defect ladder across `nE = 0, 1, 2, 3`, positive
   definiteness and Loewner Cramér–Rao sharpening under VLBI, and continuous variance recovery as
   `w → 0`.
4. **Far-field plane-of-sky rank-2 witness** (`losZ`, `farField_planeOfSky_witness`): unit
   Earth–Moon line-of-sight vector `!₂[0, 0, 1]` transverse to `earthTriad`, realizing the exact
   far-field VLBI null space `span {losZ}` and plane-of-sky rank `2`.

## Main declarations

* `Papers.«arxiv-2607.02566».earthTriad`,
  `Papers.«arxiv-2607.02566».affineIndependent_earthTriad`,
  `Papers.«arxiv-2607.02566».two_le_finrank_direction_earthTriad`,
  `Papers.«arxiv-2607.02566».not_mem_affineSpan_earthTriad_of_z_ne`: non-collinear three-station
  terrestrial network in `ℝ³`.
* `Papers.«arxiv-2607.02566».polarSparseCluster`,
  `Papers.«arxiv-2607.02566».pairwise_ne_polarSparseCluster`,
  `Papers.«arxiv-2607.02566».finrank_span_lookDir_polarSparseCluster`,
  `Papers.«arxiv-2607.02566».polarCrossTrackDir`,
  `Papers.«arxiv-2607.02566».polar_sparse_restore_and_divergence_witness`: sparse polar 3-satellite
  lunar cluster witnessing range-only cross-track unobservability, VLBI restoration, `w → 0⁺`
  Cramér–Rao divergence, and sub-threshold failure at `nE = 1, 2`.
* `Papers.«arxiv-2607.02566».richCluster6`,
  `Papers.«arxiv-2607.02566».affineSpan_richCluster6`,
  `Papers.«arxiv-2607.02566».pairwise_ne_richCluster6`,
  `Papers.«arxiv-2607.02566».span_richCluster6_sub_eq_top`,
  `Papers.«arxiv-2607.02566».span_lookDir_richCluster6_eq_top`,
  `Papers.«arxiv-2607.02566».rich_six_sat_complete_witness`: octahedral 6-satellite lunar
  constellation jointly instantiating the 6-D internal defect, the `6 → 3 → 1 → 0` datum-defect
  ladder, Loewner Cramér–Rao sharpening, and `w → 0` variance continuity.
* `Papers.«arxiv-2607.02566».losZ`, `Papers.«arxiv-2607.02566».norm_losZ`,
  `Papers.«arxiv-2607.02566».losZ_not_mem_direction_earthTriad`,
  `Papers.«arxiv-2607.02566».farField_planeOfSky_witness`: far-field plane-of-sky rank-2 witness.

## Source correspondence

* `sections/02-methodology.tex`, §2.2–2.3: `polarSparseCluster`, `polarCrossTrackDir`,
  `richCluster6`.
* `sections/02b-theory.tex`, Theorem 1 (`\label{thm:rigid}`), §3.3, Table 1
  (`\label{tab:restore}`), and §3.4 (`\label{eq:defect}`): `earthTriad`,
  `finrank_span_lookDir_polarSparseCluster`, `polar_sparse_restore_and_divergence_witness`,
  `rich_six_sat_complete_witness`, `farField_planeOfSky_witness`.
* `sections/04-results.tex`, §4.1–4.5 & §4.7: `polar_sparse_restore_and_divergence_witness`,
  `rich_six_sat_complete_witness`, `farField_planeOfSky_witness`.
-/

public section

noncomputable section

open Matrix EuclideanGeometry Filter
open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2607_02566

private lemma inner_eq_coord_sum (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

private lemma norm_eq_one_of_coord_sq {v : EuclideanSpace ℝ (Fin 3)}
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])

private lemma unitDir_eq_sub_of_coord_sq {x y : EuclideanSpace ℝ (Fin 3)}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 1) :
    unitDir x y = x - y := by
  rw [unitDir_def, norm_eq_one_of_coord_sq (by simpa using h), inv_one, one_smul]

/-! ### 1. Three Non-Collinear Earth Stations -/

/-- Three non-collinear Earth stations forming a right triangle in the horizontal plane `z = 10`
of `EuclideanSpace ℝ (Fin 3)`. -/
def earthTriad : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 10], !₂[1, 0, 10], !₂[0, 1, 10]]

/-- Definitional unfolding of `earthTriad`. -/
theorem earthTriad_def : earthTriad = ![!₂[0, 0, 10], !₂[1, 0, 10], !₂[0, 1, 10]] := by rfl

/-- Coordinates of the first Earth station `earthTriad 0`. -/
@[simp, grind =] theorem earthTriad_zero : earthTriad 0 = !₂[0, 0, 10] := by rfl

/-- Coordinates of the second Earth station `earthTriad 1`. -/
@[simp, grind =] theorem earthTriad_one : earthTriad 1 = !₂[1, 0, 10] := by rfl

/-- Coordinates of the third Earth station `earthTriad 2`. -/
@[simp, grind =] theorem earthTriad_two : earthTriad 2 = !₂[0, 1, 10] := by rfl

private lemma earthTriad_coord_two (e : Fin 3) : earthTriad e 2 = 10 := by fin_cases e <;> simp

private lemma coord_two_eq_zero_of_mem_direction_earthTriad {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ (affineSpan ℝ (Set.range earthTriad)).direction) : v 2 = 0 := by
  rw [direction_affineSpan, vectorSpan_def] at hv
  let proj₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (2 : Fin 3)).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  change v ∈ LinearMap.ker proj₂
  refine Submodule.span_le.mpr ?_ hv
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  change earthTriad i 2 - earthTriad j 2 = 0
  rw [earthTriad_coord_two i, earthTriad_coord_two j, sub_self]

/-- The three Earth stations `earthTriad` are affinely independent over `ℝ`. -/
theorem affineIndependent_earthTriad : AffineIndependent ℝ earthTriad := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ earthTriad 0, Fintype.linearIndependent_iff]
  intro g hg i
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by decide
  have h21 : i₂ ≠ i₁ := by decide
  rw [show ∑ j : {x : Fin 3 // x ≠ 0}, g j • (earthTriad j -ᵥ earthTriad 0) =
      g i₁ • (earthTriad 1 - earthTriad 0) + g i₂ • (earthTriad 2 - earthTriad 0) from by
    rw [huniv, Finset.sum_pair h21.symm]; rfl] at hg
  have hg1 : g i₁ = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have hg2 : g i₂ = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have hi : i = i₁ ∨ i = i₂ := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> assumption

/-- The affine span of `earthTriad` has direction dimension at least `2`. -/
theorem two_le_finrank_direction_earthTriad :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range earthTriad)).direction := by
  have hli :=
    (affineIndependent_iff_linearIndependent_vsub ℝ earthTriad 0).mp affineIndependent_earthTriad
  have hle : Submodule.span ℝ
      (Set.range fun i : {i : Fin 3 // i ≠ 0} ↦ earthTriad i -ᵥ earthTriad 0) ≤
      (affineSpan ℝ (Set.range earthTriad)).direction := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (Set.range earthTriad) ⟨i.1, rfl⟩)
      (subset_affineSpan ℝ (Set.range earthTriad) ⟨0, rfl⟩)
  have hcard : Fintype.card {i : Fin 3 // i ≠ 0} = 2 := by decide
  rw [← hcard, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono hle

/-- Every point in `ℝ³` whose third coordinate differs from `10` lies strictly outside the affine
span of `earthTriad`. -/
theorem not_mem_affineSpan_earthTriad_of_z_ne {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 ≠ 10) :
    x ∉ affineSpan ℝ (Set.range earthTriad) := by
  intro hmem
  have hdir : x -ᵥ earthTriad 0 ∈ (affineSpan ℝ (Set.range earthTriad)).direction :=
    AffineSubspace.vsub_mem_direction hmem (subset_affineSpan ℝ (Set.range earthTriad) ⟨0, rfl⟩)
  have hz : (x - earthTriad 0) 2 = 0 := coord_two_eq_zero_of_mem_direction_earthTriad hdir
  simp only [PiLp.sub_apply, earthTriad_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_eq_zero] at hz
  exact hx hz

private lemma crossVec_earthTriad_origin_ne_zero :
    crossVec (earthTriad 1 - earthTriad 0)
      ((!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) - earthTriad 0) ≠ 0 := by
  intro h
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  rw [crossVec_def, vec3ToEucl_apply] at hy
  simp [cross_apply] at hy

/-! ### 2. Sparse Polar Three-Satellite Cluster -/

/-- Sparse three-satellite lunar configuration with the surface station at the origin and all three
satellites in the polar `x`-`z` orbital plane `y = 0`. -/
def polarSparseCluster : ClusterPos 3 :=
  Sum.elim (fun _ : Unit ↦ !₂[0, 0, 0]) ![!₂[1, 0, 0], !₂[0, 0, 1], !₂[-1, 0, 1]]

/-- Definitional unfolding of `polarSparseCluster`. -/
theorem polarSparseCluster_def :
    polarSparseCluster =
      Sum.elim (fun _ : Unit ↦ !₂[0, 0, 0]) ![!₂[1, 0, 0], !₂[0, 0, 1], !₂[-1, 0, 1]] := by rfl

/-- Position of the lunar surface station in `polarSparseCluster`. -/
@[simp, grind =]
theorem polarSparseCluster_stationIdx : polarSparseCluster stationIdx = !₂[0, 0, 0] := by rfl

/-- Position of satellite `0` in `polarSparseCluster`. -/
@[simp, grind =]
theorem polarSparseCluster_satIdx_zero : polarSparseCluster (satIdx 0) = !₂[1, 0, 0] := by rfl

/-- Position of satellite `1` in `polarSparseCluster`. -/
@[simp, grind =]
theorem polarSparseCluster_satIdx_one : polarSparseCluster (satIdx 1) = !₂[0, 0, 1] := by rfl

/-- Position of satellite `2` in `polarSparseCluster`. -/
@[simp, grind =]
theorem polarSparseCluster_satIdx_two : polarSparseCluster (satIdx 2) = !₂[-1, 0, 1] := by rfl

private def polarTag : ClusterIdx 3 → ℤ := Sum.elim (fun _ : Unit ↦ 0) ![1, -2, -3]

private lemma polarSparseCluster_sep (q : ClusterIdx 3) :
    polarSparseCluster q 0 - 2 * polarSparseCluster q 2 = (polarTag q : ℝ) := by
  rcases q with ⟨⟩ | k
  · simp [polarSparseCluster, polarTag]
  · fin_cases k <;> simp [polarSparseCluster, polarTag]; norm_num

/-- All four bodies in `polarSparseCluster` occupy pairwise distinct positions in `ℝ³`. -/
theorem pairwise_ne_polarSparseCluster :
    Pairwise fun a b ↦ polarSparseCluster a ≠ polarSparseCluster b := by
  have hinj : Function.Injective polarTag := by decide
  intro a b hab heq
  have hval : (polarTag a : ℝ) = (polarTag b : ℝ) := by
    rw [← polarSparseCluster_sep a, ← polarSparseCluster_sep b, heq]
  exact hab (hinj (Int.cast_inj.mp hval))

private lemma lookDir_polarSparseCluster_zero :
    stationLookDir polarSparseCluster 0 = !₂[-1, 0, 0] := by
  rw [stationLookDir_apply, unitDir_eq_sub_of_coord_sq]
  · ext a; fin_cases a <;> simp
  · simp

private lemma lookDir_polarSparseCluster_one :
    stationLookDir polarSparseCluster 1 = !₂[0, 0, -1] := by
  rw [stationLookDir_apply, unitDir_eq_sub_of_coord_sq]
  · ext a; fin_cases a <;> simp
  · simp

private lemma lookDir_polarSparseCluster_coord_one (k : Fin 3) :
    stationLookDir polarSparseCluster k 1 = 0 := by
  rw [stationLookDir_apply, unitDir_apply]; fin_cases k <;> simp

private lemma sat_polarSparseCluster_not_mem_earthTriad (k : Fin 3) :
    polarSparseCluster (satIdx k) ∉ affineSpan ℝ (Set.range earthTriad) := by
  refine not_mem_affineSpan_earthTriad_of_z_ne ?_; fin_cases k <;> simp

/-- The station-to-satellite unit look directions of `polarSparseCluster` span a 2-dimensional
subspace (the polar `x`-`z` plane `y = 0`) in `ℝ³`. -/
theorem finrank_span_lookDir_polarSparseCluster :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir polarSparseCluster))) = 2 := by
  let b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[-1, 0, 0], !₂[0, 0, -1]]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hg0 : g 0 = 0 := by simpa [b] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have hg1 : g 1 = 0 := by simpa [b] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range (stationLookDir polarSparseCluster)) =
      Submodule.span ℝ (Set.range b) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      let v := stationLookDir polarSparseCluster k
      have hv1 : v 1 = 0 := lookDir_polarSparseCluster_coord_one k
      have heq : v = (-v 0) • b 0 + (-v 2) • b 1 := by ext a; fin_cases a <;> simp [b, hv1]
      change v ∈ Submodule.span ℝ (Set.range b)
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · change !₂[-1, 0, 0] ∈ Submodule.span ℝ (Set.range (stationLookDir polarSparseCluster))
        exact lookDir_polarSparseCluster_zero ▸ Submodule.subset_span ⟨0, rfl⟩
      · change !₂[0, 0, -1] ∈ Submodule.span ℝ (Set.range (stationLookDir polarSparseCluster))
        exact lookDir_polarSparseCluster_one ▸ Submodule.subset_span ⟨1, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Cross-track (`y`-axis) unit coordinate functional on the lunar surface station position block
for a three-satellite cluster. -/
def polarCrossTrackDir : PosCoord 3 → ℝ := Pi.single (stationPosEmbed 1) 1

/-- Definitional unfolding of `polarCrossTrackDir`. -/
theorem polarCrossTrackDir_def :
    polarCrossTrackDir = Pi.single (stationPosEmbed (K := 3) 1) (1 : ℝ) := by rfl

private lemma polar_vlbi_closes_lookDir_nullspace (d : EuclideanSpace ℝ (Fin 3))
    (hlook : ∀ k : Fin 3, ⟪stationLookDir polarSparseCluster k, d⟫_ℝ = 0)
    (hvlbi : ∀ b : EarthPairIdx 3,
      ⟪unitDir (polarSparseCluster stationIdx) (earthTriad b.1.1) -
        unitDir (polarSparseCluster stationIdx) (earthTriad b.1.2), d⟫_ℝ = 0) :
    d = 0 := by
  have hd0 : d 0 = 0 := by
    have h0 := hlook 0
    rw [lookDir_polarSparseCluster_zero, inner_eq_coord_sum] at h0; simpa using h0
  have hd2 : d 2 = 0 := by
    have h1 := hlook 1
    rw [lookDir_polarSparseCluster_one, inner_eq_coord_sum] at h1; simpa using h1
  have hb := hvlbi ⟨(0, 2), by decide⟩
  rw [inner_eq_coord_sum, hd0, hd2, mul_zero, mul_zero, add_zero, zero_add] at hb
  have hg1 : (unitDir (polarSparseCluster stationIdx) (earthTriad 0) -
      unitDir (polarSparseCluster stationIdx) (earthTriad 2)) 1 ≠ 0 := by
    rw [PiLp.sub_apply, unitDir_apply, unitDir_apply, polarSparseCluster_stationIdx,
      earthTriad_zero, earthTriad_two]
    have hne : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 1, 10] ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0; simp at hc
    simpa using inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have hd1 : d 1 = 0 := (mul_eq_zero.mp hb).resolve_left hg1
  ext a; fin_cases a <;> assumption

private lemma not_isObservableDir_indirect_polarCrossTrack :
    ¬ IsObservableDir (indirectTieFisher polarSparseCluster earthTriad 1 1) polarCrossTrackDir := by
  rw [not_isObservableDir_iff_exists_ker]
  let u : ClusterPos 3 := Sum.elim (fun _ : Unit ↦ !₂[0, 1, 0]) (fun _ : Fin 3 ↦ 0)
  have hu_st : u stationIdx = !₂[0, 1, 0] := rfl
  refine ⟨posFlatEquiv 3 u, ?_, ?_⟩
  · refine (ker_indirectTieFisher_iff polarSparseCluster u earthTriad
      two_le_finrank_direction_earthTriad sat_polarSparseCluster_not_mem_earthTriad
      (fun _ ↦ one_pos) (fun _ ↦ one_pos)).mpr ⟨fun _ ↦ rfl, fun k ↦ ?_⟩
    rw [hu_st, inner_eq_coord_sum, lookDir_polarSparseCluster_coord_one k]; simp
  · rw [polarCrossTrackDir_def]
    simp [dotProduct, Pi.single_apply, hu_st]

/-- Complete 3-D observability, restoration, weight-degradation divergence, and sub-threshold
witness on `(polarSparseCluster, earthTriad)`: range-only tracking has exact 1-D kernel and leaves
the surface station unobservable for all positive weights; `earthTriad` VLBI restores positive
definiteness and 3-D observability; sending the VLBI weight `w → 0⁺` drives the cross-track
Cramér–Rao bound along `polarCrossTrackDir` to `+∞`; and `1`- or `2`-station subsets fail to
observe the surface station. -/
theorem polar_sparse_restore_and_divergence_witness :
    (∀ (w_int : PairIdx 3 → ℝ) (w_es : EarthSatIdx 3 3 → ℝ),
      (∀ e, 0 < w_int e) → (∀ ek, 0 < w_es ek) →
      Module.finrank ℝ
        (LinearMap.ker (indirectTieFisher polarSparseCluster earthTriad w_int w_es).mulVecLin) =
          1 ∧
      ¬ IsBlockObservable stationPosEmbed
        (indirectTieFisher polarSparseCluster earthTriad w_int w_es)) ∧
    (∀ (w_int : PairIdx 3 → ℝ) (w_es : EarthSatIdx 3 3 → ℝ) (w_vlbi : EarthPairIdx 3 → ℝ),
      (∀ e, 0 < w_int e) → (∀ ek, 0 < w_es ek) → (∀ b, 0 < w_vlbi b) →
      (jointPositionalFisher polarSparseCluster earthTriad w_int w_es w_vlbi).PosDef ∧
      IsBlockObservable stationPosEmbed
        (jointPositionalFisher polarSparseCluster earthTriad w_int w_es w_vlbi)) ∧
    Filter.Tendsto (fun w : ℝ ↦ polarCrossTrackDir ⬝ᵥ
      ((indirectTieFisher polarSparseCluster earthTriad 1 1 +
          w • vlbiFisher polarSparseCluster earthTriad 1).pinv *ᵥ polarCrossTrackDir))
      (𝓝[>] 0) Filter.atTop ∧
    ¬ IsBlockObservable stationPosEmbed
      (jointPositionalFisher polarSparseCluster ![earthTriad 0] 1 1 1) ∧
    ¬ IsBlockObservable stationPosEmbed
      (jointPositionalFisher polarSparseCluster ![earthTriad 0, earthTriad 1] 1 1 1) := by
  have hsparse :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir polarSparseCluster))) < 3 := by
    rw [finrank_span_lookDir_polarSparseCluster]; omega
  have hrest_all :
      ∀ (w_int : PairIdx 3 → ℝ) (w_es : EarthSatIdx 3 3 → ℝ) (w_vlbi : EarthPairIdx 3 → ℝ),
        (∀ e, 0 < w_int e) → (∀ ek, 0 < w_es ek) → (∀ b, 0 < w_vlbi b) →
        (jointPositionalFisher polarSparseCluster earthTriad w_int w_es w_vlbi).PosDef ∧
        IsBlockObservable stationPosEmbed
          (jointPositionalFisher polarSparseCluster earthTriad w_int w_es w_vlbi) :=
    fun _ _ _ hw_int hw_es hw_vlbi ↦ (vlbi_restores_sparse_station polarSparseCluster earthTriad
      two_le_finrank_direction_earthTriad sat_polarSparseCluster_not_mem_earthTriad hsparse
      polar_vlbi_closes_lookDir_nullspace hw_int hw_es hw_vlbi).2
  refine ⟨fun _ _ hw_int hw_es ↦ finrank_ker_indirectTieFisher_of_rank_eq_two polarSparseCluster
    earthTriad two_le_finrank_direction_earthTriad sat_polarSparseCluster_not_mem_earthTriad
    hw_int hw_es finrank_span_lookDir_polarSparseCluster, hrest_all, ?_, ?_, ?_⟩
  · have hpd1 := (hrest_all 1 1 1 (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ one_pos)).1
    rw [jointPositionalFisher_def] at hpd1
    exact tendsto_crlb_append_weight_atTop
      (posSemidef_indirectTieFisher polarSparseCluster earthTriad
        (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one))
      (posSemidef_vlbiFisher polarSparseCluster earthTriad (fun _ ↦ zero_le_one))
      not_isObservableDir_indirect_polarCrossTrack
      (isObservableDir_of_posDef hpd1 polarCrossTrackDir)
  · exact not_isBlockObservable_joint_one_earth polarSparseCluster ![earthTriad 0] (by simp) 1 1 1
  · exact not_isBlockObservable_joint_two_earth polarSparseCluster ![earthTriad 0, earthTriad 1]
      (by simpa using crossVec_earthTriad_origin_ne_zero) 1 1 1

/-! ### 3. Rich Six-Satellite Constellation -/

/-- Octahedral six-satellite lunar constellation centered on the surface station at the origin in
`EuclideanSpace ℝ (Fin 3)`. -/
def richCluster6 : ClusterPos 6 :=
  Sum.elim (fun _ : Unit ↦ !₂[0, 0, 0])
    ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- Definitional unfolding of `richCluster6`. -/
theorem richCluster6_def :
    richCluster6 = Sum.elim (fun _ : Unit ↦ !₂[0, 0, 0])
      ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]] := by rfl

/-- Position of the lunar surface station in `richCluster6`. -/
@[simp, grind =] theorem richCluster6_stationIdx : richCluster6 stationIdx = !₂[0, 0, 0] := by rfl

/-- Position of satellite `0` in `richCluster6`. -/
@[simp, grind =] theorem richCluster6_satIdx_zero : richCluster6 (satIdx 0) = !₂[1, 0, 0] := by rfl

/-- Position of satellite `1` in `richCluster6`. -/
@[simp, grind =] theorem richCluster6_satIdx_one : richCluster6 (satIdx 1) = !₂[-1, 0, 0] := by rfl

/-- Position of satellite `2` in `richCluster6`. -/
@[simp, grind =] theorem richCluster6_satIdx_two : richCluster6 (satIdx 2) = !₂[0, 1, 0] := by rfl

/-- Position of satellite `3` in `richCluster6`. -/
@[simp, grind =]
theorem richCluster6_satIdx_three : richCluster6 (satIdx 3) = !₂[0, -1, 0] := by rfl

/-- Position of satellite `4` in `richCluster6`. -/
@[simp, grind =] theorem richCluster6_satIdx_four : richCluster6 (satIdx 4) = !₂[0, 0, 1] := by rfl

/-- Position of satellite `5` in `richCluster6`. -/
@[simp, grind =]
theorem richCluster6_satIdx_five : richCluster6 (satIdx 5) = !₂[0, 0, -1] := by rfl

private def richTag : ClusterIdx 6 → ℤ := Sum.elim (fun _ : Unit ↦ 0) ![1, -1, 2, -2, 3, -3]

private lemma richCluster6_sep (q : ClusterIdx 6) :
    richCluster6 q 0 + 2 * richCluster6 q 1 + 3 * richCluster6 q 2 = (richTag q : ℝ) := by
  rcases q with ⟨⟩ | k
  · simp [richCluster6, richTag]
  · fin_cases k <;> simp [richCluster6, richTag]

/-- All seven bodies in `richCluster6` occupy pairwise distinct positions in `ℝ³`. -/
theorem pairwise_ne_richCluster6 : Pairwise fun a b ↦ richCluster6 a ≠ richCluster6 b := by
  have hinj : Function.Injective richTag := by decide
  intro a b hab heq
  have hval : (richTag a : ℝ) = (richTag b : ℝ) := by
    rw [← richCluster6_sep a, ← richCluster6_sep b, heq]
  exact hab (hinj (Int.cast_inj.mp hval))

/-- The seven-body configuration `richCluster6` affinely spans all of `ℝ³`. -/
theorem affineSpan_richCluster6 : affineSpan ℝ (Set.range richCluster6) = ⊤ := by
  ext x
  simp only [AffineSubspace.mem_top, iff_true]
  let D := (affineSpan ℝ (Set.range richCluster6)).direction
  have hd (q : ClusterIdx 6) : richCluster6 q -ᵥ richCluster6 stationIdx ∈ D := by
    dsimp only [D]; rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self q) (Set.mem_range_self stationIdx)
  have hmem_dir : x 0 • (richCluster6 (satIdx 0) -ᵥ richCluster6 stationIdx) +
      x 1 • (richCluster6 (satIdx 2) -ᵥ richCluster6 stationIdx) +
      x 2 • (richCluster6 (satIdx 4) -ᵥ richCluster6 stationIdx) ∈ D :=
    D.add_mem (D.add_mem (D.smul_mem (x 0) (hd _)) (D.smul_mem (x 1) (hd _)))
      (D.smul_mem (x 2) (hd _))
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hmem_dir
    (mem_affineSpan ℝ (Set.mem_range_self stationIdx))
  have hEq : (x 0 • (richCluster6 (satIdx 0) -ᵥ richCluster6 stationIdx) +
      x 1 • (richCluster6 (satIdx 2) -ᵥ richCluster6 stationIdx) +
      x 2 • (richCluster6 (satIdx 4) -ᵥ richCluster6 stationIdx)) +ᵥ
      richCluster6 stationIdx = x := by ext a; fin_cases a <;> simp
  rwa [hEq] at hmem

/-- For every point `y` in `ℝ³`, the displacement vectors from `y` to the six satellites of
`richCluster6` span `ℝ³`. -/
theorem span_richCluster6_sub_eq_top (y : EuclideanSpace ℝ (Fin 3)) :
    Submodule.span ℝ (Set.range fun k : Fin 6 ↦ richCluster6 (satIdx k) - y) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  let W := Submodule.span ℝ (Set.range fun k : Fin 6 ↦ richCluster6 (satIdx k) - y)
  have hv (k : Fin 6) : richCluster6 (satIdx k) - y ∈ W :=
    Submodule.subset_span (Set.mem_range_self k)
  have he (i j : Fin 6) :
      (2⁻¹ : ℝ) • ((richCluster6 (satIdx i) - y) - (richCluster6 (satIdx j) - y)) ∈ W :=
    W.smul_mem _ (W.sub_mem (hv i) (hv j))
  have hx := W.add_mem (W.add_mem (W.smul_mem (x 0) (he 0 1)) (W.smul_mem (x 1) (he 2 3)))
    (W.smul_mem (x 2) (he 4 5))
  have hEq :
      x 0 • ((2⁻¹ : ℝ) • ((richCluster6 (satIdx 0) - y) - (richCluster6 (satIdx 1) - y))) +
      x 1 • ((2⁻¹ : ℝ) • ((richCluster6 (satIdx 2) - y) - (richCluster6 (satIdx 3) - y))) +
      x 2 • ((2⁻¹ : ℝ) • ((richCluster6 (satIdx 4) - y) - (richCluster6 (satIdx 5) - y))) = x := by
    ext a; fin_cases a <;> (simp; ring)
  rwa [hEq] at hx

private lemma sat_richCluster6_not_mem_earthTriad (k : Fin 6) :
    richCluster6 (satIdx k) ∉ affineSpan ℝ (Set.range earthTriad) := by
  refine not_mem_affineSpan_earthTriad_of_z_ne ?_
  fin_cases k <;> simp; norm_num

/-- The station-to-satellite unit look directions of `richCluster6` span all of `ℝ³`. -/
theorem span_lookDir_richCluster6_eq_top :
    Submodule.span ℝ (Set.range (stationLookDir richCluster6)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  let W := Submodule.span ℝ (Set.range (stationLookDir richCluster6))
  have hl1 : stationLookDir richCluster6 1 = !₂[1, 0, 0] := by
    rw [stationLookDir_apply, unitDir_eq_sub_of_coord_sq]; · ext a; fin_cases a <;> simp
    · simp
  have hl3 : stationLookDir richCluster6 3 = !₂[0, 1, 0] := by
    rw [stationLookDir_apply, unitDir_eq_sub_of_coord_sq]; · ext a; fin_cases a <;> simp
    · simp
  have hl5 : stationLookDir richCluster6 5 = !₂[0, 0, 1] := by
    rw [stationLookDir_apply, unitDir_eq_sub_of_coord_sq]; · ext a; fin_cases a <;> simp
    · simp
  have hm1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ W := hl1 ▸ Submodule.subset_span ⟨1, rfl⟩
  have hm3 : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ W := hl3 ▸ Submodule.subset_span ⟨3, rfl⟩
  have hm5 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ W := hl5 ▸ Submodule.subset_span ⟨5, rfl⟩
  have hx := W.add_mem (W.add_mem (W.smul_mem (x 0) hm1) (W.smul_mem (x 1) hm3))
    (W.smul_mem (x 2) hm5)
  have hEq : x 0 • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      x 1 • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      x 2 • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = x := by ext a; fin_cases a <;> simp
  rwa [hEq] at hx

/-- Joint non-vacuity witness on `(richCluster6, earthTriad)` for the non-starved six-satellite
network: linear independence of `rigidGen richCluster6` and exact 6-D internal Fisher kernel; all
four steps `6 → 3 → 1 → 0` of the datum-defect ladder across `nE = 0, 1, 2, 3` stations of
`earthTriad`; and range-only positive definiteness, Loewner inverse and 3-D station Cramér–Rao
trace sharpening under VLBI, plus continuous Cramér–Rao variance recovery as `w → 0`. -/
theorem rich_six_sat_complete_witness :
    (LinearIndependent ℝ (rigidGen richCluster6) ∧
      Module.finrank ℝ (LinearMap.ker (internalRangeFisher richCluster6 1).mulVecLin) = 6) ∧
    (Module.finrank ℝ (LinearMap.ker (jointPositionalFisher richCluster6 ![] 1 1 1).mulVecLin) =
        6 ∧
      (Module.finrank ℝ
          (LinearMap.ker (jointPositionalFisher richCluster6 ![earthTriad 0] 1 1 1).mulVecLin) =
            3 ∧
        ¬ IsBlockObservable stationPosEmbed
          (jointPositionalFisher richCluster6 ![earthTriad 0] 1 1 1)) ∧
      (Module.finrank ℝ
          (LinearMap.ker
            (jointPositionalFisher richCluster6 ![earthTriad 0, earthTriad 1] 1 1 1).mulVecLin) =
            1 ∧
        ¬ IsBlockObservable stationPosEmbed
          (jointPositionalFisher richCluster6 ![earthTriad 0, earthTriad 1] 1 1 1)) ∧
      (Module.finrank ℝ
          (LinearMap.ker (jointPositionalFisher richCluster6 earthTriad 1 1 1).mulVecLin) = 0 ∧
        (jointPositionalFisher richCluster6 earthTriad 1 1 1).PosDef ∧
        IsBlockObservable stationPosEmbed (jointPositionalFisher richCluster6 earthTriad 1 1 1))) ∧
    ((indirectTieFisher richCluster6 earthTriad 1 1).PosDef ∧
      IsBlockObservable stationPosEmbed (indirectTieFisher richCluster6 earthTriad 1 1) ∧
      (jointPositionalFisher richCluster6 earthTriad 1 1 1)⁻¹ ≤
        (indirectTieFisher richCluster6 earthTriad 1 1)⁻¹ ∧
      (∑ a : Fin 3, (jointPositionalFisher richCluster6 earthTriad 1 1 1)⁻¹
          (stationPosEmbed a) (stationPosEmbed a) ≤
        ∑ a : Fin 3, (indirectTieFisher richCluster6 earthTriad 1 1)⁻¹
          (stationPosEmbed a) (stationPosEmbed a)) ∧
      ∀ c : PosCoord 6 → ℝ, Filter.Tendsto (fun w : ℝ ↦ c ⬝ᵥ
        ((indirectTieFisher richCluster6 earthTriad 1 1 +
            w • vlbiFisher richCluster6 earthTriad 1)⁻¹ *ᵥ c))
        (𝓝 0) (𝓝 (c ⬝ᵥ ((indirectTieFisher richCluster6 earthTriad 1 1)⁻¹ *ᵥ c)))) := by
  have hnoncol : 1 < Module.finrank ℝ (affineSpan ℝ (Set.range richCluster6)).direction := by
    rw [affineSpan_richCluster6, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin]; omega
  have hsharp := vlbi_sharpens_rich_station richCluster6 earthTriad
    two_le_finrank_direction_earthTriad sat_richCluster6_not_mem_earthTriad
    span_lookDir_richCluster6_eq_top (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one)
  refine ⟨⟨linearIndependent_rigidGen richCluster6 hnoncol,
      finrank_ker_internalRangeFisher richCluster6 affineSpan_richCluster6
        pairwise_ne_richCluster6 (fun _ ↦ one_pos)⟩,
    ⟨finrank_ker_joint_zero_earth richCluster6 ![] affineSpan_richCluster6
        pairwise_ne_richCluster6 (fun _ ↦ one_pos) 1 1,
      ⟨finrank_ker_joint_one_earth richCluster6 ![earthTriad 0] affineSpan_richCluster6
          pairwise_ne_richCluster6 (fun _ ↦ span_richCluster6_sub_eq_top _)
          (fun _ ↦ one_pos) (fun _ ↦ one_pos) 1,
        not_isBlockObservable_joint_one_earth richCluster6 ![earthTriad 0] (by simp) 1 1 1⟩,
      ⟨finrank_ker_joint_two_earth richCluster6 ![earthTriad 0, earthTriad 1] (by simp)
          affineSpan_richCluster6 pairwise_ne_richCluster6 (fun _ ↦ span_richCluster6_sub_eq_top _)
          (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one),
        not_isBlockObservable_joint_two_earth richCluster6 ![earthTriad 0, earthTriad 1]
          (by simpa using crossVec_earthTriad_origin_ne_zero) 1 1 1⟩,
      ⟨finrank_ker_joint_three_earth richCluster6 earthTriad affineIndependent_earthTriad
          affineSpan_richCluster6 pairwise_ne_richCluster6 (fun _ ↦ span_richCluster6_sub_eq_top _)
          (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one),
        posDef_and_isBlockObservable_joint_three_earth richCluster6 earthTriad
          affineIndependent_earthTriad affineSpan_richCluster6 pairwise_ne_richCluster6
          (fun _ ↦ span_richCluster6_sub_eq_top _)
          (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ zero_le_one)⟩⟩,
    ⟨hsharp.1, hsharp.2.1, hsharp.2.2.2.1, hsharp.2.2.2.2,
      fun c ↦ tendsto_crlb_append_weight_posDef hsharp.1 c⟩⟩

/-! ### 4. Far-Field Plane-of-Sky Rank-2 Witness -/

/-- Unit Earth–Moon line-of-sight vector along the positive `z`-axis in `ℝ³`. -/
def losZ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- Definitional unfolding of `losZ`. -/
theorem losZ_def : losZ = !₂[0, 0, 1] := by rfl

/-- First coordinate of `losZ`. -/
@[simp, grind =] theorem losZ_zero : losZ 0 = 0 := by rfl

/-- Second coordinate of `losZ`. -/
@[simp, grind =] theorem losZ_one : losZ 1 = 0 := by rfl

/-- Third coordinate of `losZ`. -/
@[simp, grind =] theorem losZ_two : losZ 2 = 1 := by rfl

/-- The line-of-sight vector `losZ` has unit Euclidean norm. -/
theorem norm_losZ : ‖losZ‖ = 1 := norm_eq_one_of_coord_sq (by simp)

/-- The line-of-sight vector `losZ` is transverse to the affine plane of `earthTriad`. -/
theorem losZ_not_mem_direction_earthTriad :
    losZ ∉ (affineSpan ℝ (Set.range earthTriad)).direction := by
  intro hmem
  have hz := coord_two_eq_zero_of_mem_direction_earthTriad hmem
  simp at hz

/-- Far-field plane-of-sky witness on `(losZ, earthTriad)`: the far-field station VLBI Jacobian has
exact kernel `span {losZ}` and exact plane-of-sky rank `2`. -/
theorem farField_planeOfSky_witness :
    LinearMap.ker (farFieldVlbiStationJacobian losZ earthTriad).mulVecLin =
        Submodule.span ℝ {losZ.ofLp} ∧
      Module.finrank ℝ
        (LinearMap.range (farFieldVlbiStationJacobian losZ earthTriad).mulVecLin) = 2 :=
  ker_farFieldVlbi_eq_span_los_of_three norm_losZ affineIndependent_earthTriad
    losZ_not_mem_direction_earthTriad

end Papers.arxiv_2607_02566
