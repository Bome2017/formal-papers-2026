module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.SmoothObservables
public import PaperLib.Analysis.CompressibleEuler.RadialEquations

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lattice Moment Bounds and Mollified Localization of Smeared Observables

Uniform lattice-ball domination and integrability on `PhaseConfig` under finite `L²` local mass and
energy bounds, together with exact Fubini bump-localization identities preparing Theorem 1.1
(`EulerClosureWitness.lean`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A
Modern Exposition* (`arXiv:2608.10612v1`, Section 1.2) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».integrable_ball_one_plus_cube`,
  `Papers.«arxiv-2608.10612».integrable_twoBody_shortRange`,
  `Papers.«arxiv-2608.10612».integrable_of_isSmoothLocalObservable`:
  uniform spatial moment bounds and integrability of smooth local observables.
* `Papers.«arxiv-2608.10612».local_L2_integrable_and_locFin_of_lintegral`,
  `Papers.«arxiv-2608.10612».isLocalEquilibrium_L2_locFin`:
  `L²(μ)` integrability and almost-sure spatial local finiteness derived from `ℝ≥0∞`
  `lintegral` bounds and `IsLocalEquilibrium`.
* `Papers.«arxiv-2608.10612».chi3`, `Papers.«arxiv-2608.10612».oneBodyObs_mollified_fubini`,
  `Papers.«arxiv-2608.10612».twoBodyObs_mollified_fubini`:
  unit-mass spatial mollifier and micro-to-macro Fubini localization identities.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–378):
  - `(1.10)`–`(1.12)` and localization estimates for Theorem 1.1.
-/

public section

noncomputable section

open Bornology CompressibleEuler Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma abs_coord3_le (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α

private def shiftedLatticeBallCover (y : Space3) (R : ℝ) : Finset (Fin 3 → ℤ) :=
  (latticeBallCover 0 (R + 1)).image (fun δ ↦ nearestLattice3 y + δ)

private lemma ball_subset_biUnion_shiftedLatticeBallCover (y : Space3) (R : ℝ) :
    Metric.ball y R ⊆ ⋃ z ∈ shiftedLatticeBallCover y R, Metric.ball (latticePt3 z) 1 := by
  intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx
  refine mem_biUnion ?_ ?_ (x := nearestLattice3 x)
  · rw [Finset.mem_coe, shiftedLatticeBallCover, Finset.mem_image]
    refine ⟨nearestLattice3 x - nearestLattice3 y, ?_, add_sub_cancel _ _⟩
    rw [latticeBallCover_def, Fintype.mem_piFinset]; intro α; rw [Finset.mem_Icc]
    have htri : ‖x - latticePt3 (nearestLattice3 y)‖ ≤ R + 1 := by
      have h0 := norm_add_le (x - y) (y - latticePt3 (nearestLattice3 y))
      rw [sub_add_sub_cancel] at h0
      linarith [(norm_sub_nearestLattice3_le y).1, (norm_sub_nearestLattice3_le y).2]
    have h1 := abs_coord3_le (x - latticePt3 (nearestLattice3 y)) α
    rw [PiLp.sub_apply, latticePt3_apply] at h1
    have h2 : |((nearestLattice3 x - nearestLattice3 y) α : ℝ)| ≤
        ‖x - latticePt3 (nearestLattice3 y)‖ + 1 / 2 := by
      rw [Pi.sub_apply, Int.cast_sub]
      have hax : |(nearestLattice3 x α : ℝ) - x α| ≤ 1 / 2 := by
        have hfl := Int.floor_le (x α + 1 / 2)
        have hfl1 := Int.lt_floor_add_one (x α + 1 / 2)
        rw [nearestLattice3_apply, abs_le]; constructor <;> linarith
      have ht := abs_add_le ((nearestLattice3 x α : ℝ) - x α) (x α - (nearestLattice3 y α : ℝ))
      rw [show ((nearestLattice3 x α : ℝ) - x α) + (x α - (nearestLattice3 y α : ℝ)) =
        (nearestLattice3 x α : ℝ) - (nearestLattice3 y α : ℝ) by ring] at ht
      linarith
    have hz_abs : |((nearestLattice3 x - nearestLattice3 y) α : ℝ)| ≤
        (⌈‖(0 : Space3)‖ + (R + 1) + 1⌉₊ : ℝ) := by
      rw [norm_zero, zero_add]; exact h2.trans (by linarith [Nat.le_ceil (R + 1 + 1)])
    rw [abs_le] at hz_abs; exact ⟨by exact_mod_cast hz_abs.1, by exact_mod_cast hz_abs.2⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_nearestLattice3_le x).1.trans_lt (norm_sub_nearestLattice3_le x).2

private lemma card_shiftedLatticeBallCover_le (y : Space3) (R : ℝ) :
    (shiftedLatticeBallCover y R).card ≤ (2 * ⌈R + 2⌉₊ + 1) ^ 3 := by
  calc (shiftedLatticeBallCover y R).card ≤ (latticeBallCover 0 (R + 1)).card :=
        Finset.card_image_le
    _ = (2 * ⌈‖(0 : Space3)‖ + (R + 1) + 1⌉₊ + 1) ^ 3 := card_latticeBallCover_eq 0 (R + 1)
    _ = (2 * ⌈R + 2⌉₊ + 1) ^ 3 := by rw [norm_zero, zero_add]; ring_nf

private def localBallPts (ω : PhaseConfig) (Λ : Set Space3) (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) : Finset ω.pts :=
  (Set.Finite.of_finite_image (s := {p : ω.pts | p.1.1 ∈ Λ}) (f := Subtype.val)
    ((isSpatiallyLocallyFinite_iff.mp hω hΛ).subset (by
      rintro _ ⟨p, hpΛ, rfl⟩; exact ⟨p.2, hpΛ, trivial⟩))
    Subtype.val_injective.injOn).toFinset

@[simp] private lemma mem_localBallPts {ω : PhaseConfig} {Λ : Set Space3}
    {hΛ : IsBounded Λ} {hω : IsSpatiallyLocallyFinite ω} {p : ω.pts} :
    p ∈ localBallPts ω Λ hΛ hω ↔ p.1.1 ∈ Λ := by simp [localBallPts]

private lemma sum_indicator_localBall {ω : PhaseConfig} (Λ : Set Space3) (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) (g : Space3 × Space3 → ℝ) :
    (∑' p : ω.pts, Λ.indicator (fun _ ↦ g p.1) p.1.1) =
      ∑ p ∈ localBallPts ω Λ hΛ hω, g p.1 := by
  rw [tsum_eq_sum (s := localBallPts ω Λ hΛ hω)]
  · exact Finset.sum_congr rfl fun p hp ↦ indicator_of_mem (mem_localBallPts.mp hp) _
  · exact fun p hp ↦ indicator_of_notMem (mt mem_localBallPts.mpr hp) _

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    nlinarith [ha j (Finset.mem_insert_self j s),
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi),
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]

private lemma sq_sum_le_card_mul_sum_sq_fin {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) a
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

private lemma sum_biUnion_le_ecw {ι α : Type*} [DecidableEq α] (F : Finset ι)
    (S : ι → Finset α) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ F.biUnion S, g x ≤ ∑ i ∈ F, ∑ x ∈ S i, g x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    linarith [Finset.sum_union_inter (s₁ := S j) (s₂ := F.biUnion S) (f := g),
      Finset.sum_nonneg fun x (_ : x ∈ S j ∩ F.biUnion S) ↦ hg x]

private lemma unit_ball_one_plus_cube_le {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (x : Space3) :
    (∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1) ≤
      8 * (1 + (ballParticleCount x ω).toReal ^ 2 + (ballKineticEnergy x ω).toReal ^ 2) := by
  let S := localBallPts ω (Metric.ball x 1) Metric.isBounded_ball hω
  have hN : (ballParticleCount x ω).toReal = ∑ _p ∈ S, (1 : ℝ) := by
    rw [ballParticleCount_toReal_eq_tsum hω x,
      sum_indicator_localBall (Metric.ball x 1) Metric.isBounded_ball hω (fun _ ↦ (1 : ℝ))]
  have hι : 2 * (ballKineticEnergy x ω).toReal = ∑ p ∈ S, ‖p.1.2‖ ^ 2 := by
    rw [ballKineticEnergy_toReal_eq_tsum hω x,
      sum_indicator_localBall (Metric.ball x 1) Metric.isBounded_ball hω (fun q ↦ ‖q.2‖ ^ 2)]
    ring
  rw [sum_indicator_localBall (Metric.ball x 1) Metric.isBounded_ball hω (fun q ↦ 1 + ‖q.2‖ ^ 3),
    Finset.sum_add_distrib, ← hN]
  have hpow3 : ∑ p ∈ S, ‖p.1.2‖ ^ 3 ≤ ∑ p ∈ S, (1 + ‖p.1.2‖ ^ 4) :=
    Finset.sum_le_sum fun p _ ↦ by
      rcases le_total ‖p.1.2‖ 1 with hv1 | hv1
      · linarith [pow_le_one₀ (n := 3) (norm_nonneg p.1.2) hv1,
          show 0 ≤ ‖p.1.2‖ ^ 4 by positivity]
      · nlinarith [pow_nonneg (norm_nonneg p.1.2) 3]
  have hsq := sum_sq_le_sq_sum_nonneg S (a := fun p : ω.pts ↦ ‖p.1.2‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
  have hpow4 : (∑ p ∈ S, (‖p.1.2‖ ^ 2) ^ 2) = ∑ p ∈ S, ‖p.1.2‖ ^ 4 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpow4, ← hι] at hsq
  rw [Finset.sum_add_distrib, ← hN] at hpow3
  have hN0 : 0 ≤ (ballParticleCount x ω).toReal := ENNReal.toReal_nonneg
  have hι0 : 0 ≤ (ballKineticEnergy x ω).toReal := ENNReal.toReal_nonneg
  nlinarith [hN0, hι0, sq_nonneg ((ballParticleCount x ω).toReal - 1),
    sq_nonneg ((ballKineticEnergy x ω).toReal - 1)]

private lemma ball_oneBody_le_shiftedLatticeBallCover {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (y : Space3) (R : ℝ) :
    (∑' p : ω.pts, (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1) ≤
      8 * ∑ z ∈ shiftedLatticeBallCover y R,
        (1 + (ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2) := by
  classical
  let F := shiftedLatticeBallCover y R
  let S_R := localBallPts ω (Metric.ball y R) Metric.isBounded_ball hω
  let S_z (z : Fin 3 → ℤ) := localBallPts ω (Metric.ball (latticePt3 z) 1) Metric.isBounded_ball hω
  have hcov := ball_subset_biUnion_shiftedLatticeBallCover y R
  have hsub : S_R ⊆ F.biUnion S_z := fun p hp ↦ by
    rcases mem_iUnion₂.mp (hcov (mem_localBallPts.mp hp)) with ⟨z, hzF, hpz⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzF, mem_localBallPts.mpr hpz⟩
  rw [sum_indicator_localBall (Metric.ball y R) Metric.isBounded_ball hω (fun q ↦ 1 + ‖q.2‖ ^ 3)]
  calc ∑ p ∈ S_R, (1 + ‖p.1.2‖ ^ 3)
      ≤ ∑ p ∈ F.biUnion S_z, (1 + ‖p.1.2‖ ^ 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ z ∈ F, ∑ p ∈ S_z z, (1 + ‖p.1.2‖ ^ 3) :=
        sum_biUnion_le_ecw F S_z fun _ ↦ by positivity
    _ = ∑ z ∈ F, ∑' p : ω.pts,
          (Metric.ball (latticePt3 z) 1).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 :=
        Finset.sum_congr rfl fun z _ ↦
          (sum_indicator_localBall (Metric.ball (latticePt3 z) 1) Metric.isBounded_ball hω
            (fun q ↦ 1 + ‖q.2‖ ^ 3)).symm
    _ ≤ ∑ z ∈ F, 8 * (1 + (ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2) :=
        Finset.sum_le_sum fun z _ ↦ unit_ball_one_plus_cube_le hω (latticePt3 z)
    _ = _ := (Finset.mul_sum ..).symm

private lemma unit_ball_card_eq {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω) (x : Space3) :
    ((localBallPts ω (Metric.ball x 1) Metric.isBounded_ball hω).card : ℝ) =
      (ballParticleCount x ω).toReal := by
  rw [ballParticleCount_toReal_eq_tsum hω x,
    sum_indicator_localBall (Metric.ball x 1) Metric.isBounded_ball hω
      (fun _ ↦ (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma unit_ball_vel_sq_sum_eq {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (x : Space3) :
    (∑ p ∈ localBallPts ω (Metric.ball x 1) Metric.isBounded_ball hω, ‖p.1.2‖ ^ 2) =
      2 * (ballKineticEnergy x ω).toReal := by
  rw [ballKineticEnergy_toReal_eq_tsum hω x,
    sum_indicator_localBall (Metric.ball x 1) Metric.isBounded_ball hω
      (fun q ↦ ‖q.2‖ ^ 2)]; ring

private lemma finite_shortRange_pairs {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (y : Space3) (R R₀ : ℝ) :
    {u : distinctTuples 2 ω.pts |
      (u.1 0).1 ∈ Metric.ball y R ∧ ‖(u.1 0).1 - (u.1 1).1‖ < R₀}.Finite := by
  have hfin2 := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω
    (Metric.isBounded_ball (x := y) (r := R + max R₀ 0 + 1)))
  refine Set.Finite.of_finite_image (f := Subtype.val) (hfin2.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨u, ⟨hu0, hd⟩, rfl⟩
  refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
  rintro _ ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl
  · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩,
      Metric.mem_ball.mpr (by rw [Metric.mem_ball] at hu0; linarith [le_max_right R₀ 0]), trivial⟩
  · have hd1 : dist (u.1 1).1 y < R + max R₀ 0 + 1 := by
      rw [Metric.mem_ball] at hu0; rw [dist_eq_norm] at hu0 ⊢
      have ht := norm_add_le ((u.1 1).1 - (u.1 0).1) ((u.1 0).1 - y)
      rw [sub_add_sub_cancel, norm_sub_rev (u.1 1).1 (u.1 0).1] at ht
      linarith [le_max_left R₀ 0]
    exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩, Metric.mem_ball.mpr hd1, trivial⟩

/-- Nonnegative short-range linear velocity envelope `1 + ‖v₁‖ + ‖v₂‖` supported on
`‖q₁ - y‖ < R` and `‖q₁ - q₂‖ < R₀`. -/
def shortRangePairBound (y : Space3) (R R₀ : ℝ) (u : Fin 2 → Space3 × Space3) : ℝ := by
  classical
  exact if (u 0).1 ∈ Metric.ball y R ∧ ‖(u 0).1 - (u 1).1‖ < R₀ then
    1 + ‖(u 0).2‖ + ‖(u 1).2‖ else 0

theorem shortRangePairBound_def (y : Space3) (R R₀ : ℝ) (u : Fin 2 → Space3 × Space3) :
    shortRangePairBound y R R₀ u = by
      classical
      exact if (u 0).1 ∈ Metric.ball y R ∧ ‖(u 0).1 - (u 1).1‖ < R₀ then
        1 + ‖(u 0).2‖ + ‖(u 1).2‖ else 0 := by
  unfold shortRangePairBound; rfl

private lemma shortRangePairBound_nonneg (y : Space3) (R R₀ : ℝ)
    (u : Fin 2 → Space3 × Space3) : 0 ≤ shortRangePairBound y R R₀ u := by
  classical
  rw [shortRangePairBound_def]; split_ifs <;> positivity

private lemma twoBody_shortRange_le_shiftedLatticeBallCover {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (y : Space3) {R R₀ : ℝ} (hR₀ : 0 < R₀) :
    let F := shiftedLatticeBallCover y R
    let K : ℝ := (2 * ⌈R₀ + 3⌉₊ + 1) ^ 3
    (∑' u : distinctTuples 2 ω.pts, shortRangePairBound y R R₀ u.1) ≤
      6 * K * ∑ z ∈ F, ∑ w ∈ shiftedLatticeBallCover (latticePt3 z) (R₀ + 1),
        (1 + (ballParticleCount (latticePt3 w) ω).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2) := by
  classical
  intro F K
  let S_z (z : Fin 3 → ℤ) := localBallPts ω (Metric.ball (latticePt3 z) 1) Metric.isBounded_ball hω
  let B_z (z : Fin 3 → ℤ) :=
    localBallPts ω (Metric.ball (latticePt3 z) (R₀ + 1)) Metric.isBounded_ball hω
  have hsub := finite_shortRange_pairs hω y R R₀
  let T_fin := hsub.toFinset
  let emb : distinctTuples 2 ω.pts ↪ ω.pts × ω.pts :=
    ⟨fun u ↦ (⟨u.1 0, (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩⟩,
      ⟨u.1 1, (mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩⟩),
     fun u v huv ↦ Subtype.ext (funext fun i ↦ by
      fin_cases i
      · exact congrArg (fun p : ω.pts × ω.pts ↦ p.1.1) huv
      · exact congrArg (fun p : ω.pts × ω.pts ↦ p.2.1) huv)⟩
  have hcov_ball := ball_subset_biUnion_shiftedLatticeBallCover y R
  have hmap_sub : T_fin.map emb ⊆ F.biUnion (fun z ↦ B_z z ×ˢ B_z z) := by
    intro pq hpq; rw [Finset.mem_map] at hpq; rcases hpq with ⟨u, hu, rfl⟩
    have hcond := hsub.mem_toFinset.mp hu
    rcases mem_iUnion₂.mp (hcov_ball hcond.1) with ⟨z, hzF, hz0⟩
    have hu0_eq : ((emb u).1).1 = u.1 0 := rfl
    have hu1_eq : ((emb u).2).1 = u.1 1 := rfl
    refine Finset.mem_biUnion.mpr ⟨z, hzF, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · simp only [B_z, mem_localBallPts, Metric.mem_ball, hu0_eq] at hz0 ⊢; linarith
    · simp only [B_z, mem_localBallPts, Metric.mem_ball, dist_eq_norm, hu1_eq]
      have hz0' : ‖(u.1 0).1 - latticePt3 z‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz0
      have ht := norm_add_le ((u.1 1).1 - (u.1 0).1) ((u.1 0).1 - latticePt3 z)
      rw [sub_add_sub_cancel, norm_sub_rev (u.1 1).1 (u.1 0).1] at ht; linarith [hcond.2]
  have htsum_eq : (∑' u : distinctTuples 2 ω.pts, shortRangePairBound y R R₀ u.1) =
      ∑ u ∈ T_fin, (1 + ‖(u.1 0).2‖ + ‖(u.1 1).2‖) := by
    rw [tsum_eq_sum (s := T_fin)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [shortRangePairBound_def]; split_ifs with hcond
      · rfl
      · exact absurd (hsub.mem_toFinset.mp hu) hcond
    · intro u hu; rw [shortRangePairBound_def]; split_ifs with hcond
      · exact absurd (hsub.mem_toFinset.mpr hcond) hu
      · rfl
  have hbound_pairs : (∑' u : distinctTuples 2 ω.pts, shortRangePairBound y R R₀ u.1) ≤
      ∑ z ∈ F, ∑ p ∈ B_z z, ∑ q ∈ B_z z, (1 + ‖p.1.2‖ + ‖q.1.2‖) := by
    rw [htsum_eq]
    calc ∑ u ∈ T_fin, (1 + ‖(u.1 0).2‖ + ‖(u.1 1).2‖)
        = ∑ pq ∈ T_fin.map emb, (1 + ‖pq.1.1.2‖ + ‖pq.2.1.2‖) :=
          (Finset.sum_map T_fin emb fun pq ↦ 1 + ‖pq.1.1.2‖ + ‖pq.2.1.2‖).symm
      _ ≤ ∑ pq ∈ F.biUnion (fun z ↦ B_z z ×ˢ B_z z), (1 + ‖pq.1.1.2‖ + ‖pq.2.1.2‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ z ∈ F, ∑ pq ∈ B_z z ×ˢ B_z z, (1 + ‖pq.1.1.2‖ + ‖pq.2.1.2‖) :=
          sum_biUnion_le_ecw F (fun z ↦ B_z z ×ˢ B_z z) fun _ ↦ by positivity
      _ = ∑ z ∈ F, ∑ p ∈ B_z z, ∑ q ∈ B_z z, (1 + ‖p.1.2‖ + ‖q.1.2‖) :=
          Finset.sum_congr rfl fun z _ ↦ Finset.sum_product' (B_z z) (B_z z)
            (fun p q ↦ 1 + ‖p.1.2‖ + ‖q.1.2‖)
  have hcell : ∀ z : Fin 3 → ℤ,
      ∑ p ∈ B_z z, ∑ q ∈ B_z z, (1 + ‖p.1.2‖ + ‖q.1.2‖) ≤
      6 * K * ∑ w ∈ shiftedLatticeBallCover (latticePt3 z) (R₀ + 1),
        (1 + (ballParticleCount (latticePt3 w) ω).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2) := by
    intro z
    let G := shiftedLatticeBallCover (latticePt3 z) (R₀ + 1)
    let N : ℝ := ((B_z z).card : ℝ)
    let S₁ : ℝ := ∑ p ∈ B_z z, ‖p.1.2‖
    let T : ℝ := ∑ p ∈ B_z z, ‖p.1.2‖ ^ 2
    have hinner : ∑ p ∈ B_z z, ∑ q ∈ B_z z, (1 + ‖p.1.2‖ + ‖q.1.2‖) = N ^ 2 + 2 * N * S₁ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [N, S₁]; ring
    have hS1 : S₁ ≤ (1 / 2 : ℝ) * N + (1 / 2 : ℝ) * T := by
      calc S₁ ≤ ∑ p ∈ B_z z, ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖p.1.2‖ ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ by nlinarith [sq_nonneg (‖p.1.2‖ - 1)]
        _ = (1 / 2 : ℝ) * N + (1 / 2 : ℝ) * T := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            dsimp only [N, T]; ring
    have hcell_NT : N ^ 2 + 2 * N * S₁ ≤ 3 * N ^ 2 + T ^ 2 := by
      have hN0 : 0 ≤ N := Nat.cast_nonneg _
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (N - T)]
    have hcov_z := ball_subset_biUnion_shiftedLatticeBallCover (latticePt3 z) (R₀ + 1)
    have hB_sub : B_z z ⊆ G.biUnion S_z := fun p hp ↦ by
      rcases mem_iUnion₂.mp (hcov_z (mem_localBallPts.mp hp)) with ⟨w, hwG, hpw⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwG, mem_localBallPts.mpr hpw⟩
    have hN_le : N ≤ ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal := by
      dsimp only [N]
      rw [Finset.card_eq_sum_ones]; push_cast
      calc ∑ _p ∈ B_z z, (1 : ℝ) ≤ ∑ _p ∈ G.biUnion S_z, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ zero_le_one
        _ ≤ ∑ w ∈ G, ∑ _p ∈ S_z w, (1 : ℝ) := sum_biUnion_le_ecw G S_z fun _ ↦ zero_le_one
        _ = ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal := Finset.sum_congr rfl fun w _ ↦
            by rw [Finset.sum_const, nsmul_eq_mul, mul_one, unit_ball_card_eq hω]
    have hT_le : T ≤ ∑ w ∈ G, 2 * (ballKineticEnergy (latticePt3 w) ω).toReal := by
      dsimp only [T]
      calc ∑ p ∈ B_z z, ‖p.1.2‖ ^ 2 ≤ ∑ p ∈ G.biUnion S_z, ‖p.1.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ sq_nonneg _
        _ ≤ ∑ w ∈ G, ∑ p ∈ S_z w, ‖p.1.2‖ ^ 2 := sum_biUnion_le_ecw G S_z fun _ ↦ sq_nonneg _
        _ = ∑ w ∈ G, 2 * (ballKineticEnergy (latticePt3 w) ω).toReal :=
            Finset.sum_congr rfl fun w _ ↦ unit_ball_vel_sq_sum_eq hω _
    have hK_card : (G.card : ℝ) ≤ K := by
      have hc := card_shiftedLatticeBallCover_le (latticePt3 z) (R₀ + 1)
      have hc' : (G.card : ℝ) ≤ (2 * ⌈R₀ + 3⌉₊ + 1 : ℝ) ^ 3 := by
        exact_mod_cast hc.trans_eq (by ring_nf)
      simpa [K] using hc'
    have hN_sq : N ^ 2 ≤ K * ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal ^ 2 := by
      calc N ^ 2 ≤ (∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 2
        _ ≤ (G.card : ℝ) * ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal ^ 2 :=
            sq_sum_le_card_mul_sum_sq_fin G _
        _ ≤ K * ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal ^ 2 :=
            mul_le_mul_of_nonneg_right hK_card (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hT_sq : T ^ 2 ≤ 4 * K * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2 := by
      calc T ^ 2 ≤ (∑ w ∈ G, 2 * (ballKineticEnergy (latticePt3 w) ω).toReal) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hT_le 2
        _ ≤ (G.card : ℝ) * ∑ w ∈ G, (2 * (ballKineticEnergy (latticePt3 w) ω).toReal) ^ 2 :=
            sq_sum_le_card_mul_sum_sq_fin G _
        _ = 4 * (G.card : ℝ) * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]; ring
        _ ≤ 4 * K * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_card (by positivity))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hK_nn : 0 ≤ K := by positivity
    have hsum1 : 0 ≤ ∑ _w ∈ G, (1 : ℝ) := Finset.sum_nonneg fun _ _ ↦ zero_le_one
    have hNs : 0 ≤ ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hIs : 0 ≤ ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ p ∈ B_z z, ∑ q ∈ B_z z, (1 + ‖p.1.2‖ + ‖q.1.2‖)
        = N ^ 2 + 2 * N * S₁ := hinner
      _ ≤ 3 * N ^ 2 + T ^ 2 := hcell_NT
      _ ≤ 3 * (K * ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal ^ 2) +
          4 * K * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2 := by linarith
      _ ≤ 6 * K * ((∑ _w ∈ G, (1 : ℝ)) +
            ∑ w ∈ G, (ballParticleCount (latticePt3 w) ω).toReal ^ 2 +
            ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2) := by nlinarith
      _ = 6 * K * ∑ w ∈ G, (1 + (ballParticleCount (latticePt3 w) ω).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
  calc _ ≤ ∑ z ∈ F, ∑ p ∈ B_z z, ∑ q ∈ B_z z, (1 + ‖p.1.2‖ + ‖q.1.2‖) := hbound_pairs
    _ ≤ ∑ z ∈ F, 6 * K * ∑ w ∈ shiftedLatticeBallCover (latticePt3 z) (R₀ + 1),
          (1 + (ballParticleCount (latticePt3 w) ω).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) ω).toReal ^ 2) :=
        Finset.sum_le_sum fun z _ ↦ hcell z
    _ = _ := (Finset.mul_sum ..).symm

private lemma measurable_oneBody_enn {g : Space3 × Space3 → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω : PhaseConfig ↦ ∑' q : ω.pts, g q.1 := by
  let D (n : ℕ) : Set (Space3 × Space3) := Metric.closedBall 0 n
  have hm (n : ℕ) : Measurable fun ω : PhaseConfig ↦ ∑' q : ω.pts, (D n).indicator g q.1 := by
    have hm0 := (ProbabilityTheory.measurable_tsum_window_prod (X := Unit) (D := D n)
      Metric.isBounded_closedBall measurableSet_closedBall (hg.comp measurable_snd)).comp
      ((measurable_const : Measurable fun _ : PhaseConfig ↦ ()).prodMk measurable_id)
    have heq : (fun ω : PhaseConfig ↦ ∑' q : ω.pts, (D n).indicator g q.1) =
        (fun p : Unit × PhaseConfig ↦ ∑' y : ↑(p.2.pts ∩ D n), g y.1) ∘ fun ω ↦ ((), ω) :=
      funext fun ω ↦ by
        dsimp only [Function.comp_apply]
        let e : ↑(ω.pts ∩ D n) ≃ ↑{q : ω.pts | q.1 ∈ D n} :=
          ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun q ↦ ⟨q.1.1, q.1.2, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hind : (fun q : ω.pts ↦ (D n).indicator g q.1) =
            {q : ω.pts | q.1 ∈ D n}.indicator fun q ↦ g q.1 := by
          ext q; by_cases hq : q.1 ∈ D n <;> simp [Set.indicator, hq]
        rw [hind, ← tsum_subtype {q : ω.pts | q.1 ∈ D n} fun q ↦ g q.1, ← e.tsum_eq]
        rfl
    rw [heq]; exact hm0
  have heq : (fun ω : PhaseConfig ↦ ∑' q : ω.pts, g q.1) =
      fun ω ↦ ⨆ n : ℕ, ∑' q : ω.pts, (D n).indicator g q.1 := by
    ext ω
    let _ : MeasurableSpace ω.pts := ⊤
    have hmon : Monotone fun n (q : ω.pts) ↦ (D n).indicator g q.1 :=
      fun m n hmn q ↦ Set.indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) (fun _ ↦ bot_le) q.1
    have hsup (q : ω.pts) : (⨆ n : ℕ, (D n).indicator g q.1) = g q.1 := by
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self (D n) g q.1) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖q.1‖
      exact le_iSup_of_le n (by rw [indicator_of_mem (Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using hn))])
    simp_rw [← MeasureTheory.lintegral_count]
    rw [← MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmon]
    congr 1; ext q; exact (hsup q).symm
  rw [heq]; exact Measurable.iSup hm

private def sigmaErase2 (ω : PhaseConfig) :
    (Σ p : ω.pts, (ω.erasePt p.1).pts) ≃ distinctTuples 2 ω.pts where
  toFun z := ⟨pairTuple z.1.1 z.2.1, mem_distinctTuples_iff.mpr
    ⟨fun i j hij ↦ by
      have hz : z.2.1 ∈ ω.pts \ {z.1.1} := by simpa [PointConfig.pts_erasePt] using z.2.2
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij.symm hz.2
      · rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij hz.2
      · rfl,
     by
      have hz : z.2.1 ∈ ω.pts \ {z.1.1} := by simpa [PointConfig.pts_erasePt] using z.2.2
      rintro _ ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl
      · rw [pairTuple_zero]; exact z.1.2
      · rw [pairTuple_one]; exact hz.1⟩⟩
  invFun u := ⟨⟨u.1 0, (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩⟩,
    ⟨u.1 1, by rw [PointConfig.pts_erasePt]; exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
      fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)⟩⟩⟩
  left_inv z := by
    rcases z with ⟨p, q⟩
    have h0 : pairTuple p.1 q.1 0 = p.1 := pairTuple_zero p.1 q.1
    refine Sigma.ext (Subtype.ext h0) ?_
    rw [Subtype.heq_iff_coe_eq]
    · exact pairTuple_one p.1 q.1
    · intro x; dsimp only; rw [h0]
  right_inv u := Subtype.ext (funext fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · exact pairTuple_zero _ _
    · exact pairTuple_one _ _)

private lemma measurable_twoBody_enn {g : (Space3 × Space3) × (Space3 × Space3) → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable fun ω : PhaseConfig ↦ ∑' u : distinctTuples 2 ω.pts, g (u.1 0, u.1 1) := by
  let row : (Space3 × Space3) × PhaseConfig → ℝ≥0∞ := fun q ↦ ∑' b : q.2.pts, g (q.1, b.1)
  have hrow : Measurable row := by
    let D (n : ℕ) : Set (Space3 × Space3) := Metric.closedBall 0 n
    have hm (n : ℕ) : Measurable fun q : (Space3 × Space3) × PhaseConfig ↦
        ∑' b : q.2.pts, (D n).indicator (fun s ↦ g (q.1, s)) b.1 := by
      have hm0 := ProbabilityTheory.measurable_tsum_window_prod (X := Space3 × Space3) (D := D n)
        Metric.isBounded_closedBall measurableSet_closedBall hg
      have heq : (fun q : (Space3 × Space3) × PhaseConfig ↦
            ∑' b : q.2.pts, (D n).indicator (fun s ↦ g (q.1, s)) b.1) =
          fun q ↦ ∑' y : ↑(q.2.pts ∩ D n), g (q.1, y.1) := funext fun q ↦ by
        let e : ↑(q.2.pts ∩ D n) ≃ ↑{b : q.2.pts | b.1 ∈ D n} :=
          ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun b ↦ ⟨b.1.1, b.1.2, b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hind : (fun b : q.2.pts ↦ (D n).indicator (fun s ↦ g (q.1, s)) b.1) =
            {b : q.2.pts | b.1 ∈ D n}.indicator fun b ↦ g (q.1, b.1) := by
          ext b; by_cases hb : b.1 ∈ D n <;> simp [Set.indicator, hb]
        rw [hind, ← tsum_subtype {b : q.2.pts | b.1 ∈ D n} fun b ↦ g (q.1, b.1), ← e.tsum_eq]
        rfl
      rw [heq]; exact hm0
    have heq : row = fun q ↦ ⨆ n : ℕ, ∑' b : q.2.pts, (D n).indicator (fun s ↦ g (q.1, s)) b.1 := by
      ext ⟨a, ω⟩
      let _ : MeasurableSpace ω.pts := ⊤
      have hmon : Monotone fun n (b : ω.pts) ↦ (D n).indicator (fun s ↦ g (a, s)) b.1 :=
        fun m n hmn b ↦ Set.indicator_le_indicator_of_subset
          (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) (fun _ ↦ bot_le) b.1
      have hsup (b : ω.pts) :
          (⨆ n : ℕ, (D n).indicator (fun s ↦ g (a, s)) b.1) = g (a, b.1) := by
        refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self (D n) (fun s ↦ g (a, s)) b.1) ?_
        obtain ⟨n, hn⟩ := exists_nat_ge ‖b.1‖
        exact le_iSup_of_le n (by rw [indicator_of_mem (Metric.mem_closedBall.mpr
          (by simpa [dist_zero_right] using hn))])
      dsimp only [row]; simp_rw [← MeasureTheory.lintegral_count]
      rw [← MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmon]
      congr 1; ext b; exact (hsup b).symm
    rw [heq]; exact Measurable.iSup hm
  let row' : PhaseConfig × (Space3 × Space3) → ℝ≥0∞ := fun q ↦ row (q.2, q.1.erasePt q.2)
  have hrow' : Measurable row' :=
    hrow.comp (measurable_snd.prodMk (ProbabilityTheory.measurable_erasePt_pair.comp
      (measurable_snd.prodMk measurable_fst)))
  let D (n : ℕ) : Set (Space3 × Space3) := Metric.closedBall 0 n
  have hwin (n : ℕ) : Measurable fun ω : PhaseConfig ↦
      ∑' a : ω.pts, (D n).indicator (fun s ↦ row' (ω, s)) a.1 := by
    have hm0 := (ProbabilityTheory.measurable_tsum_window_prod (X := PhaseConfig) (D := D n)
      Metric.isBounded_closedBall measurableSet_closedBall hrow').comp
      (measurable_id.prodMk measurable_id)
    have heq : (fun ω : PhaseConfig ↦ ∑' a : ω.pts, (D n).indicator (fun s ↦ row' (ω, s)) a.1) =
        (fun p : PhaseConfig × PhaseConfig ↦ ∑' y : ↑(p.2.pts ∩ D n), row' (p.1, y.1)) ∘
          fun ω ↦ (ω, ω) := funext fun ω ↦ by
      dsimp only [Function.comp_apply]
      let e : ↑(ω.pts ∩ D n) ≃ ↑{a : ω.pts | a.1 ∈ D n} :=
        ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun a ↦ ⟨a.1.1, a.1.2, a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hind : (fun a : ω.pts ↦ (D n).indicator (fun s ↦ row' (ω, s)) a.1) =
          {a : ω.pts | a.1 ∈ D n}.indicator fun a ↦ row' (ω, a.1) := by
        ext a; by_cases ha : a.1 ∈ D n <;> simp [Set.indicator, ha]
      rw [hind, ← tsum_subtype {a : ω.pts | a.1 ∈ D n} fun a ↦ row' (ω, a.1), ← e.tsum_eq]
      rfl
    rw [heq]; exact hm0
  have heq : (fun ω : PhaseConfig ↦ ∑' u : distinctTuples 2 ω.pts, g (u.1 0, u.1 1)) =
      fun ω ↦ ⨆ n : ℕ, ∑' a : ω.pts, (D n).indicator (fun s ↦ row' (ω, s)) a.1 := by
    ext ω
    have hsigma : (∑' u : distinctTuples 2 ω.pts, g (u.1 0, u.1 1)) =
        ∑' a : ω.pts, row' (ω, a.1) := by
      rw [← (sigmaErase2 ω).tsum_eq fun u ↦ g (u.1 0, u.1 1), tsum_sigma']
      refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
      have hto : (sigmaErase2 ω ⟨a, b⟩).1 = pairTuple a.1 b.1 := rfl
      dsimp only [row', row]; rw [hto, pairTuple_zero, pairTuple_one]
    rw [hsigma]
    let _ : MeasurableSpace ω.pts := ⊤
    have hmon : Monotone fun n (a : ω.pts) ↦ (D n).indicator (fun s ↦ row' (ω, s)) a.1 :=
      fun m n hmn a ↦ Set.indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) (fun _ ↦ bot_le) a.1
    have hsup (a : ω.pts) :
        (⨆ n : ℕ, (D n).indicator (fun s ↦ row' (ω, s)) a.1) = row' (ω, a.1) := by
      refine le_antisymm
        (iSup_le fun n ↦ Set.indicator_le_self (D n) (fun s ↦ row' (ω, s)) a.1) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖a.1‖
      exact le_iSup_of_le n (by rw [indicator_of_mem (Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using hn))])
    simp_rw [← MeasureTheory.lintegral_count]
    rw [← MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmon]
    congr 1; ext a; exact (hsup a).symm
  rw [heq]; exact Measurable.iSup hwin

private lemma summable_oneBody_bdd {ω : PhaseConfig} {Λ : Set Space3} (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) {f₁ : Space3 × Space3 → ℝ}
    (hf₁ : ∀ q v, q ∉ Λ → f₁ (q, v) = 0) : Summable fun p : ω.pts ↦ f₁ p.1 :=
  summable_of_ne_finset_zero (s := localBallPts ω Λ hΛ hω) fun p hp ↦
    hf₁ p.1.1 p.1.2 (mt mem_localBallPts.mpr hp)

private lemma summable_twoBody_bdd {ω : PhaseConfig} {Λ : Set Space3} (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) {f₂ : (Fin 2 → Space3 × Space3) → ℝ}
    (hf₂ : ∀ u : Fin 2 → Space3 × Space3, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ → f₂ u = 0) :
    Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1 := by
  have hfin := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω hΛ)
  have hsupp_fin : {u : distinctTuples 2 ω.pts | f₂ u.1 ≠ 0}.Finite :=
    Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
      rintro _ ⟨u, hu, rfl⟩
      have hboth : (u.1 0).1 ∈ Λ ∧ (u.1 1).1 ∈ Λ := by
        by_contra hnot; exact hu (hf₂ u.1 (by tauto))
      refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩, hboth.1, trivial⟩
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩, hboth.2, trivial⟩))
      Subtype.val_injective.injOn
  exact summable_of_ne_finset_zero (s := hsupp_fin.toFinset) fun u hu ↦ by
    by_contra hne; exact hu (hsupp_fin.mem_toFinset.mpr hne)

private lemma aesm_oneBody_single {μ : Measure PhaseConfig}
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω))
    {f : Space3 × Space3 → ℝ} (hf : Measurable f)
    (hsum : ∀ ω : PhaseConfig, IsSpatiallyLocallyFinite ω → Summable fun p : ω.pts ↦ f p.1) :
    AEStronglyMeasurable (fun ω ↦ oneBodyObs f (T ω)) μ := by
  have hm_pos := (measurable_oneBody_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hf))).ennreal_toReal
  have hm_neg := (measurable_oneBody_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hf.neg))).ennreal_toReal
  have hF : Measurable fun ω : PhaseConfig ↦
      (∑' q : ω.pts, ENNReal.ofReal (max (0 : ℝ) (f q.1))).toReal -
        (∑' q : ω.pts, ENNReal.ofReal (max (0 : ℝ) (-f q.1))).toReal := hm_pos.sub hm_neg
  refine (hF.comp_aemeasurable hT_meas).aestronglyMeasurable.congr ?_
  filter_upwards [hT_locFin] with ω hω
  have hs := hsum (T ω) hω
  have hsp : Summable fun q : (T ω).pts ↦ max (0 : ℝ) (f q.1) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun q ↦ max_le (abs_nonneg _) (le_abs_self _)
  have hsn : Summable fun q : (T ω).pts ↦ max (0 : ℝ) (-f q.1) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun q ↦ max_le (abs_nonneg _) (neg_le_abs _)
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsp, ENNReal.toReal_ofReal
      (tsum_nonneg fun _ ↦ le_max_left _ _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsn, ENNReal.toReal_ofReal
      (tsum_nonneg fun _ ↦ le_max_left _ _), ← hsp.tsum_sub hsn, oneBodyObs_def]
  exact tsum_congr fun q ↦ by rcases le_total 0 (f q.1) with h | h <;> simp [h]

private lemma aesm_twoBody_single {μ : Measure PhaseConfig}
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω))
    {f₂ : (Fin 2 → Space3 × Space3) → ℝ} (hf₂ : Measurable f₂)
    (hsum : ∀ ω : PhaseConfig, IsSpatiallyLocallyFinite ω →
      Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1) :
    AEStronglyMeasurable (fun ω ↦ twoBodyObs f₂ (T ω)) μ := by
  let g : (Space3 × Space3) × (Space3 × Space3) → ℝ := fun p ↦ f₂ (pairTuple p.1 p.2)
  have hg : Measurable g := hf₂.comp (measurable_pi_iff.mpr fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · rw [show (fun x : (Space3 × Space3) × Space3 × Space3 ↦ pairTuple x.1 x.2 0) = Prod.fst from
        funext fun x ↦ pairTuple_zero _ _]; exact measurable_fst
    · rw [show (fun x : (Space3 × Space3) × Space3 × Space3 ↦ pairTuple x.1 x.2 1) = Prod.snd from
        funext fun x ↦ pairTuple_one _ _]; exact measurable_snd)
  have hm_pos := (measurable_twoBody_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hg))).ennreal_toReal
  have hm_neg := (measurable_twoBody_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hg.neg))).ennreal_toReal
  have hF : Measurable fun ω : PhaseConfig ↦ (1 / 2 : ℝ) *
      ((∑' u : distinctTuples 2 ω.pts, ENNReal.ofReal (max (0 : ℝ) (g (u.1 0, u.1 1)))).toReal -
        (∑' u : distinctTuples 2 ω.pts, ENNReal.ofReal (max (0 : ℝ) (-g (u.1 0, u.1 1)))).toReal) :=
    measurable_const.mul (hm_pos.sub hm_neg)
  refine (hF.comp_aemeasurable hT_meas).aestronglyMeasurable.congr ?_
  filter_upwards [hT_locFin] with ω hω
  have hu_eq : ∀ u : distinctTuples 2 (T ω).pts, g (u.1 0, u.1 1) = f₂ u.1 := fun u ↦ by
    dsimp only [g]; congr 1; refine funext fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · rw [pairTuple_zero]
    · rw [pairTuple_one]
  have hs := (hsum (T ω) hω).congr fun u ↦ (hu_eq u).symm
  have hsp : Summable fun u : distinctTuples 2 (T ω).pts ↦ max (0 : ℝ) (g (u.1 0, u.1 1)) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun u ↦ max_le (abs_nonneg _) (le_abs_self _)
  have hsn : Summable fun u : distinctTuples 2 (T ω).pts ↦ max (0 : ℝ) (-g (u.1 0, u.1 1)) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun u ↦ max_le (abs_nonneg _) (neg_le_abs _)
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsp, ENNReal.toReal_ofReal
      (tsum_nonneg fun _ ↦ le_max_left _ _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsn, ENNReal.toReal_ofReal
      (tsum_nonneg fun _ ↦ le_max_left _ _), ← hsp.tsum_sub hsn, twoBodyObs_def]
  congr 1; refine tsum_congr fun u ↦ ?_
  rw [← hu_eq u]; rcases le_total 0 (g (u.1 0, u.1 1)) with h | h <;> simp [h]

private lemma summable_ball_one_plus_cube {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (y : Space3) (R : ℝ) :
    Summable fun p : ω.pts ↦ (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 :=
  summable_of_ne_finset_zero (s := localBallPts ω (Metric.ball y R) Metric.isBounded_ball hω)
    fun _ hp ↦ indicator_of_notMem (mt mem_localBallPts.mpr hp) _

private lemma summable_twoBody_shortRange {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (y : Space3) (R R₀ : ℝ) :
    Summable fun u : distinctTuples 2 ω.pts ↦ shortRangePairBound y R R₀ u.1 := by
  classical
  have hsub := finite_shortRange_pairs hω y R R₀
  exact summable_of_ne_finset_zero (s := hsub.toFinset) fun u hu ↦ by
    rw [shortRangePairBound_def]; split_ifs with h
    · exact absurd (hsub.mem_toFinset.mpr h) hu
    · rfl

/-- Lattice-cover domination for 1-body cubic velocity moments over `Metric.ball y R`. -/
theorem integrable_ball_one_plus_cube {μ : Measure PhaseConfig} [IsProbabilityMeasure μ]
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω))
    {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
      ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    (y : Space3) (R : ℝ) :
    Integrable (fun ω ↦ ∑' p : (T ω).pts,
      (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1) μ ∧
    ∫ ω, (∑' p : (T ω).pts,
      (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1) ∂μ ≤
      8 * ((2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + C_bd) := by
  let F := shiftedLatticeBallCover y R
  let dom : PhaseConfig → ℝ := fun ω ↦ 8 * ∑ z ∈ F,
    (1 + (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2)
  have hdom_int : Integrable dom μ :=
    (integrable_finsetSum F fun z _ ↦ ((integrable_const (1 : ℝ)).add (hL2_int z)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)).const_mul 8
  have haesm : AEStronglyMeasurable (fun ω ↦ ∑' p : (T ω).pts,
      (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1) μ := by
    have hm1 : Measurable (fun q : Space3 × Space3 ↦
        (Metric.ball y R).indicator (fun _ ↦ 1 + ‖q.2‖ ^ 3) q.1) :=
      (measurable_const.add ((measurable_snd.norm).pow_const 3)).indicator
        (measurableSet_ball.preimage measurable_fst)
    have h_eq : (fun ω ↦ oneBodyObs (fun q ↦ (Metric.ball y R).indicator
        (fun _ ↦ 1 + ‖q.2‖ ^ 3) q.1) (T ω)) = fun ω ↦ ∑' p : (T ω).pts,
        (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 :=
      funext fun ω ↦ oneBodyObs_def _ _
    exact h_eq ▸ aesm_oneBody_single hT_meas hT_locFin hm1
      (fun ω hω ↦ summable_ball_one_plus_cube hω y R)
  have hle : ∀ᵐ ω ∂μ, ‖∑' p : (T ω).pts,
      (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1‖ ≤ dom ω := by
    filter_upwards [hT_locFin] with ω hω
    have hnn : 0 ≤ ∑' p : (T ω).pts,
        (Metric.ball y R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 :=
      tsum_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact ball_oneBody_le_shiftedLatticeBallCover hω y R
  have hint := hdom_int.mono' haesm hle
  refine ⟨hint, (integral_mono_ae hint hdom_int (hle.mono fun _ h ↦
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h))).trans ?_⟩
  dsimp only [dom]
  rw [integral_const_mul, integral_finsetSum F fun z _ ↦
    ((integrable_const (1 : ℝ)).add (hL2_int z)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)]
  have hsum_le : ∑ z ∈ F, ∫ ω, (1 + (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ (F.card : ℝ) * (1 + C_bd) := by
    calc ∑ z ∈ F, ∫ ω, (1 + (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ
        = ∑ z ∈ F, (1 + ∫ ω, ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ) :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [show (fun ω ↦ 1 + (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
                  (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) =
                fun ω ↦ 1 + ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
                  (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) from funext fun _ ↦ by
                ring,
              integral_add (integrable_const 1) (hL2_int z), integral_const]
            simp
      _ ≤ ∑ _z ∈ F, (1 + C_bd) := Finset.sum_le_sum fun z _ ↦ by linarith [hL2_bd z]
      _ = (F.card : ℝ) * (1 + C_bd) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hCnn : 0 ≤ 1 + C_bd := by
    have h0 : 0 ≤ ∫ ω, ((ballParticleCount (latticePt3 0) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 0) (T ω)).toReal ^ 2) ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    linarith [hL2_bd 0]
  have hcard : (F.card : ℝ) ≤ (2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3 := by
    exact_mod_cast card_shiftedLatticeBallCover_le y R
  nlinarith [mul_le_mul_of_nonneg_right hcard hCnn]

/-- Lattice-cover domination for short-range 2-body linear velocity moments over `Metric.ball y R`.
-/
theorem integrable_twoBody_shortRange {μ : Measure PhaseConfig} [IsProbabilityMeasure μ]
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω))
    {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
      ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    (y : Space3) (R : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    let K₀ : ℝ := (2 * ⌈R₀ + 3⌉₊ + 1) ^ 3
    Integrable (fun ω ↦ ∑' u : distinctTuples 2 (T ω).pts,
      shortRangePairBound y R R₀ u.1) μ ∧
    ∫ ω, (∑' u : distinctTuples 2 (T ω).pts, shortRangePairBound y R R₀ u.1) ∂μ ≤
      6 * K₀ ^ 2 * ((2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + C_bd) := by
  classical
  intro K₀
  let F := shiftedLatticeBallCover y R
  let G (z : Fin 3 → ℤ) := shiftedLatticeBallCover (latticePt3 z) (R₀ + 1)
  let dom : PhaseConfig → ℝ := fun ω ↦ 6 * K₀ * ∑ z ∈ F, ∑ w ∈ G z,
    (1 + (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2)
  have hdom_int : Integrable dom μ :=
    (integrable_finsetSum F fun z _ ↦ integrable_finsetSum (G z) fun w _ ↦
      ((integrable_const (1 : ℝ)).add (hL2_int w)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)).const_mul _
  let f₂ : (Fin 2 → Space3 × Space3) → ℝ := shortRangePairBound y R R₀
  have hf₂_m : Measurable f₂ := by
    have hs : MeasurableSet {u : Fin 2 → Space3 × Space3 |
        (u 0).1 ∈ Metric.ball y R ∧ ‖(u 0).1 - (u 1).1‖ < R₀} :=
      (measurableSet_ball.preimage ((measurable_pi_apply 0).fst)).inter
        (measurableSet_lt (((measurable_pi_apply 0).fst.sub (measurable_pi_apply 1).fst).norm)
          measurable_const)
    have hf₂_eq : f₂ = fun u : Fin 2 → Space3 × Space3 ↦
        if (u 0).1 ∈ Metric.ball y R ∧ ‖(u 0).1 - (u 1).1‖ < R₀ then
          1 + ‖(u 0).2‖ + ‖(u 1).2‖ else 0 := funext fun u ↦ shortRangePairBound_def y R R₀ u
    rw [hf₂_eq]
    exact Measurable.ite hs
      ((measurable_const.add ((measurable_pi_apply 0).snd.norm)).add
        ((measurable_pi_apply 1).snd.norm)) measurable_const
  have haesm2 := aesm_twoBody_single hT_meas hT_locFin hf₂_m
    (fun ω hω ↦ summable_twoBody_shortRange hω y R R₀)
  have haesm : AEStronglyMeasurable (fun ω ↦ ∑' u : distinctTuples 2 (T ω).pts, f₂ u.1) μ := by
    have h_eq : (fun ω ↦ 2 * twoBodyObs f₂ (T ω)) =
        fun ω ↦ ∑' u : distinctTuples 2 (T ω).pts, f₂ u.1 := funext fun ω ↦ by
      rw [twoBodyObs_def]; ring
    exact h_eq ▸ haesm2.const_mul 2
  have hle : ∀ᵐ ω ∂μ, ‖∑' u : distinctTuples 2 (T ω).pts, f₂ u.1‖ ≤ dom ω := by
    filter_upwards [hT_locFin] with ω hω
    have hnn : 0 ≤ ∑' u : distinctTuples 2 (T ω).pts, f₂ u.1 :=
      tsum_nonneg fun u ↦ shortRangePairBound_nonneg y R R₀ u.1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact twoBody_shortRange_le_shiftedLatticeBallCover hω y hR₀
  have hint := hdom_int.mono' haesm hle
  refine ⟨hint, (integral_mono_ae hint hdom_int (hle.mono fun _ h ↦
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h))).trans ?_⟩
  have hCnn : 0 ≤ 1 + C_bd := by
    have h0 : 0 ≤ ∫ ω, ((ballParticleCount (latticePt3 0) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 0) (T ω)).toReal ^ 2) ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    linarith [hL2_bd 0]
  dsimp only [dom]
  rw [integral_const_mul, integral_finsetSum F fun z _ ↦ integrable_finsetSum (G z) fun w _ ↦
    ((integrable_const (1 : ℝ)).add (hL2_int w)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)]
  have hsum_le : ∑ z ∈ F, ∫ ω, (∑ w ∈ G z,
      (1 + (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2)) ∂μ ≤
      K₀ * (F.card : ℝ) * (1 + C_bd) := by
    calc ∑ z ∈ F, ∫ ω, (∑ w ∈ G z,
          (1 + (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2)) ∂μ
        = ∑ z ∈ F, ∑ w ∈ G z, (1 + ∫ ω, ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) ∂μ) :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [integral_finsetSum (G z) fun w _ ↦ ((integrable_const (1 : ℝ)).add
              (hL2_int w)).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [show (fun ω ↦ 1 + (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
                  (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) =
                fun ω ↦ 1 + ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
                  (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) from funext fun _ ↦ by
                ring,
              integral_add (integrable_const 1) (hL2_int w), integral_const]; simp
      _ ≤ ∑ z ∈ F, ∑ _w ∈ G z, (1 + C_bd) :=
          Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ by linarith [hL2_bd w]
      _ ≤ ∑ _z ∈ F, K₀ * (1 + C_bd) := Finset.sum_le_sum fun z _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((G z).card : ℝ) ≤ K₀ := by
            have := card_shiftedLatticeBallCover_le (latticePt3 z) (R₀ + 1)
            have heq : (2 * ⌈R₀ + 1 + 2⌉₊ + 1) ^ 3 = (2 * ⌈R₀ + 3⌉₊ + 1) ^ 3 := by
              rw [show R₀ + 1 + 2 = R₀ + 3 by ring]
            dsimp only [K₀]; exact_mod_cast this.trans_eq heq
          exact mul_le_mul_of_nonneg_right hc hCnn
      _ = K₀ * (F.card : ℝ) * (1 + C_bd) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hF_card : (F.card : ℝ) ≤ (2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3 := by
    exact_mod_cast card_shiftedLatticeBallCover_le y R
  have hK₀_nn : 0 ≤ K₀ := by positivity
  calc 6 * K₀ * ∑ z ∈ F, ∫ ω, (∑ w ∈ G z,
          (1 + (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2)) ∂μ
      ≤ 6 * K₀ * (K₀ * (F.card : ℝ) * (1 + C_bd)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 6 * K₀ ^ 2 * (F.card : ℝ) * (1 + C_bd) := by ring
    _ ≤ 6 * K₀ ^ 2 * ((2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + C_bd) := by gcongr

/-- Every smooth local observable `g` satisfies `ω ↦ g (T ω) ∈ L¹(μ)` under uniform local `L²`
mass and kinetic-energy bounds. -/
theorem integrable_of_isSmoothLocalObservable {μ : Measure PhaseConfig}
    [IsProbabilityMeasure μ] {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω))
    {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
      ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    {g : PhaseConfig → ℝ} (hg : IsSmoothLocalObservable g) :
    Integrable (fun ω ↦ g (T ω)) μ := by
  classical
  obtain ⟨f₁, f₂, R, C, rfl, hR, hC, hf1c, hf2c, hf1s, hf2s, hf1b, _, _, hf2b, _⟩ :=
    isSmoothLocalObservable_iff.mp hg
  have h1_meas : AEStronglyMeasurable (fun ω ↦ oneBodyObs f₁ (T ω)) μ :=
    aesm_oneBody_single hT_meas hT_locFin hf1c.continuous.measurable fun ω hω ↦
      summable_oneBody_bdd Metric.isBounded_ball hω
        fun q v hq ↦ hf1s q v (by rw [Metric.mem_ball, dist_zero_right, not_lt] at hq; exact hq)
  have h2_meas : AEStronglyMeasurable (fun ω ↦ twoBodyObs f₂ (T ω)) μ :=
    aesm_twoBody_single hT_meas hT_locFin hf2c.continuous.measurable fun ω hω ↦
      summable_twoBody_bdd Metric.isBounded_ball hω
        fun u hu ↦ hf2s u (hu.imp
          (fun h ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h; exact h)
          (fun h ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h; exact h))
  have h1_dom := (integrable_ball_one_plus_cube hT_meas hT_locFin hL2_int hL2_bd 0 R).1
  have h2_dom := (integrable_twoBody_shortRange hT_meas hT_locFin hL2_int hL2_bd 0 R
    (R₀ := 2 * R + 1) (by positivity)).1
  have h1_int : Integrable (fun ω ↦ oneBodyObs f₁ (T ω)) μ := by
    refine (h1_dom.const_mul C).mono' h1_meas ?_
    filter_upwards [hT_locFin] with ω hω
    rw [oneBodyObs_def, Real.norm_eq_abs]
    have hs1 : Summable fun p : (T ω).pts ↦ f₁ p.1 :=
      summable_oneBody_bdd Metric.isBounded_ball hω
        fun q v hq ↦ hf1s q v (by rw [Metric.mem_ball, dist_zero_right, not_lt] at hq; exact hq)
    calc |∑' p : (T ω).pts, f₁ p.1| ≤ ∑' p : (T ω).pts, |f₁ p.1| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' p : (T ω).pts, C * (Metric.ball 0 R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 := by
          refine Summable.tsum_le_tsum (fun p ↦ ?_) hs1.abs
            ((summable_ball_one_plus_cube hω 0 R).mul_left C)
          by_cases hp : p.1.1 ∈ Metric.ball 0 R
          · rw [indicator_of_mem hp]; exact hf1b p.1.1 p.1.2
          · rw [indicator_of_notMem hp, mul_zero,
              hf1s p.1.1 p.1.2 (by rw [Metric.mem_ball, dist_zero_right, not_lt] at hp; exact hp),
              abs_zero]
      _ = C * ∑' p : (T ω).pts, (Metric.ball 0 R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 :=
          tsum_mul_left
  have h2_int : Integrable (fun ω ↦ twoBodyObs f₂ (T ω)) μ := by
    refine (h2_dom.const_mul ((1 / 2 : ℝ) * C)).mono' h2_meas ?_
    filter_upwards [hT_locFin] with ω hω
    rw [twoBodyObs_def, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hs2 : Summable fun u : distinctTuples 2 (T ω).pts ↦ f₂ u.1 :=
      summable_twoBody_bdd Metric.isBounded_ball hω
        fun u hu ↦ hf2s u (hu.imp
          (fun h ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h; exact h)
          (fun h ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h; exact h))
    have hts : |∑' u : distinctTuples 2 (T ω).pts, f₂ u.1| ≤
        C * ∑' u : distinctTuples 2 (T ω).pts, shortRangePairBound 0 R (2 * R + 1) u.1 := by
      calc |∑' u : distinctTuples 2 (T ω).pts, f₂ u.1|
          ≤ ∑' u : distinctTuples 2 (T ω).pts, |f₂ u.1| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs2.norm
        _ ≤ ∑' u : distinctTuples 2 (T ω).pts, C * shortRangePairBound 0 R (2 * R + 1) u.1 := by
            refine Summable.tsum_le_tsum (fun u ↦ ?_) hs2.abs
              ((summable_twoBody_shortRange hω 0 R (2 * R + 1)).mul_left C)
            by_cases hboth : (u.1 0).1 ∈ Metric.ball 0 R ∧ (u.1 1).1 ∈ Metric.ball 0 R
            · have hd : ‖(u.1 0).1 - (u.1 1).1‖ < 2 * R + 1 := by
                have h0 : ‖(u.1 0).1‖ < R := by
                  simpa [Metric.mem_ball, dist_zero_right] using hboth.1
                have h1 : ‖(u.1 1).1‖ < R := by
                  simpa [Metric.mem_ball, dist_zero_right] using hboth.2
                have ht := norm_sub_le (u.1 0).1 (u.1 1).1; linarith
              rw [shortRangePairBound_def]; simp only [hboth.1, hd, and_self, ↓reduceIte]
              exact hf2b u.1
            · have h_or : R ≤ ‖(u.1 0).1‖ ∨ R ≤ ‖(u.1 1).1‖ := by
                rw [not_and_or, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
                  not_lt, not_lt] at hboth
                exact hboth
              rw [hf2s u.1 h_or, abs_zero]
              exact mul_nonneg hC (shortRangePairBound_nonneg 0 R (2 * R + 1) u.1)
        _ = C * _ := tsum_mul_left
    calc (1 / 2 : ℝ) * |∑' u : distinctTuples 2 (T ω).pts, f₂ u.1|
        ≤ (1 / 2 : ℝ) * (C * _) := mul_le_mul_of_nonneg_left hts (by positivity)
      _ = (1 / 2 : ℝ) * C * _ := by ring
  exact (h1_int.add h2_int).congr (Eventually.of_forall fun ω ↦ (pairLocalObs_def f₁ f₂ (T ω)).symm)

/-- Almost-sure spatial local finiteness, `L¹(μ)` integrability of local `L²` observables, and
real `L²` moment bounds deduced from `ℝ≥0∞` lattice-ball `lintegral` bounds. -/
theorem local_L2_integrable_and_locFin_of_lintegral {μ : Measure PhaseConfig}
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ) {C : ℝ≥0}
    (hL2 : ∀ z : Fin 3 → ℤ, ∫⁻ ω, (ballParticleCount (latticePt3 z) (T ω) ^ 2 +
      ballKineticEnergy (latticePt3 z) (T ω) ^ 2) ∂μ ≤ C) :
    (∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω)) ∧
    (∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ) ∧
    (∀ z : Fin 3 → ℤ, ∫ ω, ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C) := by
  let f (z : Fin 3 → ℤ) (ω : PhaseConfig) : ℝ≥0∞ :=
    ballParticleCount (latticePt3 z) (T ω) ^ 2 + ballKineticEnergy (latticePt3 z) (T ω) ^ 2
  have hf_meas : ∀ z : Fin 3 → ℤ, AEMeasurable (f z) μ := fun z ↦
    (((measurable_ballParticleCount (latticePt3 z)).pow_const 2).add
      ((measurable_ballKineticEnergy (latticePt3 z)).pow_const 2)).comp_aemeasurable hT_meas
  have hf_ne_top : ∀ z : Fin 3 → ℤ, ∫⁻ ω, f z ω ∂μ ≠ ⊤ := fun z ↦
    ((hL2 z).trans_lt ENNReal.coe_lt_top).ne
  have hf_lt_top : ∀ z : Fin 3 → ℤ, ∀ᵐ ω ∂μ, f z ω < ⊤ := fun z ↦
    ae_lt_top' (hf_meas z) (hf_ne_top z)
  have hN_lt_top : ∀ z : Fin 3 → ℤ, ∀ᵐ ω ∂μ, ballParticleCount (latticePt3 z) (T ω) < ⊤ :=
    fun z ↦ (hf_lt_top z).mono fun ω hω ↦
      (ENNReal.pow_lt_top_iff.mp (ENNReal.add_lt_top.mp hω).1).resolve_right (by decide)
  have hlocFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω) :=
    (ae_all_iff.mpr hN_lt_top).mono fun ω hω ↦
      isSpatiallyLocallyFinite_of_forall_lattice_ballParticleCount_lt_top hω
  have hf_toReal : ∀ z : Fin 3 → ℤ, (fun ω ↦ (f z ω).toReal) =ᵐ[μ] fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2 := fun z ↦
    (hf_lt_top z).mono fun ω hω ↦ by
      obtain ⟨hN2, hI2⟩ := ENNReal.add_lt_top.mp hω
      dsimp only [f]
      rw [ENNReal.toReal_add hN2.ne hI2.ne, ENNReal.toReal_pow, ENNReal.toReal_pow]
  refine ⟨hlocFin, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact (integrable_toReal_of_lintegral_ne_top (hf_meas z) (hf_ne_top z)).congr (hf_toReal z)
  · rw [← integral_congr_ae (hf_toReal z), integral_toReal (hf_meas z) (hf_lt_top z)]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hL2 z)).trans_eq (ENNReal.coe_toReal C)

/-- Almost-sure spatial local finiteness, `L¹(μ_ε)` integrability of local `L²` observables,
and uniform finite-horizon `L²` moment bounds deduced from `IsLocalEquilibrium`. -/
theorem isLocalEquilibrium_L2_locFin {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε)) :
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, ∀ᵐ ω ∂(μ ε), IsSpatiallyLocallyFinite (T ε τ ω)) ∧
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) (μ ε)) ∧
    (∀ t > 0, ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : Fin 3 → ℤ, ∀ τ ∈ Icc (0 : ℝ) (ε⁻¹ * t),
      ∫ ω, ((ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) ∂(μ ε) ≤ C) := by
  have h_at : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0,
      (∀ᵐ ω ∂(μ ε), IsSpatiallyLocallyFinite (T ε τ ω)) ∧
      (∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
        (ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) (μ ε)) := by
    intro ε hε τ hτ
    obtain ⟨C, hC⟩ := hLE.2.2.2.2 (ε * (τ + 1)) (mul_pos hε.1 (by linarith))
    have hτ_mem : τ ∈ Icc (0 : ℝ) (ε⁻¹ * (ε * (τ + 1))) :=
      ⟨hτ, by rw [inv_mul_cancel_left₀ hε.1.ne']; linarith⟩
    have hbr := local_L2_integrable_and_locFin_of_lintegral (hT_meas ε hε τ hτ)
      (fun z ↦ by simpa only [← latticePt3_def] using hC ε hε z τ hτ_mem)
    exact ⟨hbr.1, hbr.2.1⟩
  refine ⟨fun ε hε τ hτ ↦ (h_at ε hε τ hτ).1, fun ε hε τ hτ ↦ (h_at ε hε τ hτ).2,
    fun t ht ↦ ?_⟩
  obtain ⟨C, hC⟩ := hLE.2.2.2.2 t ht
  refine ⟨(C : ℝ), fun ε hε z τ hτ ↦ ?_⟩
  exact (local_L2_integrable_and_locFin_of_lintegral (hT_meas ε hε τ hτ.1)
    (fun z' ↦ by simpa only [← latticePt3_def] using hC ε hε z' τ hτ)).2.2 z

private def bump3 : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth radial compactly supported unit-integral bump function `χ ∈ C¹_c(B(0, 2))` on `ℝ³`. -/
def chi3 : Space3 → ℝ := bump3.normed volume

theorem chi3_nonneg (q : Space3) : 0 ≤ chi3 q := bump3.nonneg_normed q
theorem chi3_neg (q : Space3) : chi3 (-q) = chi3 q := bump3.normed_neg q
theorem chi3_contDiff : ContDiff ℝ 1 chi3 := bump3.contDiff_normed
theorem chi3_hasCompactSupport : HasCompactSupport chi3 := bump3.hasCompactSupport_normed
theorem chi3_integral : ∫ q : Space3, chi3 q = 1 := bump3.integral_normed

theorem chi3_zero_outside {q : Space3} (hq : 2 ≤ ‖q‖) : chi3 q = 0 := by
  by_contra hne
  have hm : q ∈ Function.support chi3 := hne
  rw [chi3, bump3.support_normed_eq, Metric.mem_ball, dist_zero_right] at hm
  exact absurd hm (not_lt.mpr hq)

private lemma integral_chi3_rescaled_shift {ε : ℝ} (hε : 0 < ε) (q₀ : Space3) :
    ∫ x : Space3, chi3 (-(q₀ - ε⁻¹ • x)) = ε ^ 3 := by
  have hfn : (fun x : Space3 ↦ chi3 (-(q₀ - ε⁻¹ • x))) =
      fun x ↦ chi3 (ε⁻¹ • (x - ε • q₀)) := funext fun x ↦ by
    congr 1; ext α; simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hε.ne']; ring
  rw [hfn, integral_sub_right_eq_self (fun y : Space3 ↦ chi3 (ε⁻¹ • y)) (ε • q₀),
    MeasureTheory.Measure.integral_comp_smul_of_nonneg volume chi3 ε⁻¹ (hR := (inv_pos.mpr hε).le),
    chi3_integral, smul_eq_mul, mul_one,
    show Module.finrank ℝ Space3 = 3 by simp, inv_pow, inv_inv]

private lemma integrable_chi3_shifted {ε : ℝ} (hε : 0 < ε) (q₀ : Space3) :
    Integrable (fun x : Space3 ↦ chi3 (-(q₀ - ε⁻¹ • x))) volume := by
  have hgc : Continuous fun x : Space3 ↦ chi3 (-(q₀ - ε⁻¹ • x)) :=
    chi3_contDiff.continuous.comp (by fun_prop)
  have hgs : HasCompactSupport fun x : Space3 ↦ chi3 (-(q₀ - ε⁻¹ • x)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (ε • q₀) (2 * ε))
      fun x hx ↦ ?_
    by_contra hx'; rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx'
    have hx2 : 2 ≤ ‖-(q₀ - ε⁻¹ • x)‖ := by
      rw [norm_neg, show q₀ - ε⁻¹ • x = (-ε⁻¹) • (x - ε • q₀) from by
        ext α; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hε.ne']; ring,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hε)]
      exact (le_inv_mul_iff₀ hε).mpr (by linarith)
    exact hx (chi3_zero_outside hx2)
  exact hgc.integrable_of_hasCompactSupport hgs

/-- Micro-to-macro Fubini localization identity for 1-body smeared empirical observables on any
spatially locally finite `ω : PhaseConfig`. -/
theorem oneBodyObs_mollified_fubini {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    {ε : ℝ} (hε : 0 < ε) {a : Space3 × Space3 → ℝ}
    (R : ℝ) (ha_supp : ∀ q v, R ≤ ‖q‖ → a (q, v) = 0) :
    oneBodyObs (fun p ↦ ε ^ 3 * a (ε • p.1, p.2)) ω =
      ∫ x : Space3, oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1, p'.2))
        (phaseConfigShift (ε⁻¹ • x) ω) := by
  let S := localBallPts ω (Metric.ball 0 (R / ε)) Metric.isBounded_ball hω
  have hshift_eq : ∀ x : Space3,
      oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1, p'.2))
        (phaseConfigShift (ε⁻¹ • x) ω) =
      ∑ p ∈ S, chi3 (-(p.1.1 - ε⁻¹ • x)) * a (ε • p.1.1, p.1.2) := fun x ↦ by
    let e : ω.pts ≃ (phaseConfigShift (ε⁻¹ • x) ω).pts :=
      ⟨fun p ↦ ⟨(p.1.1 - ε⁻¹ • x, p.1.2), by
        rw [mem_pts_phaseConfigShift, sub_add_cancel]; exact p.2⟩,
       fun q ↦ ⟨(q.1.1 + ε⁻¹ • x, q.1.2), mem_pts_phaseConfigShift.mp q.2⟩,
       fun p ↦ Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl),
       fun q ↦ Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)⟩
    rw [oneBodyObs_def, ← e.tsum_eq]
    have hpt : (fun p : ω.pts ↦ chi3 (-(e p).1.1) * a (x + ε • (e p).1.1, (e p).1.2)) =
        fun p ↦ chi3 (-(p.1.1 - ε⁻¹ • x)) * a (ε • p.1.1, p.1.2) := funext fun p ↦ by
      have hx : x + ε • (p.1.1 - ε⁻¹ • x) = ε • p.1.1 := by
        ext α; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hε.ne']; ring
      have he1 : (e p).1.1 = p.1.1 - ε⁻¹ • x := rfl
      have he2 : (e p).1.2 = p.1.2 := rfl
      rw [he1, he2, hx]
    rw [hpt]; refine tsum_eq_sum (s := S) fun p hp ↦ ?_
    rw [mem_localBallPts, Metric.mem_ball, dist_zero_right, not_lt] at hp
    rw [ha_supp (ε • p.1.1) p.1.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; exact (div_le_iff₀' hε).mp hp), mul_zero]
  simp_rw [hshift_eq]
  rw [integral_finsetSum S (fun p _ ↦ (integrable_chi3_shifted hε p.1.1).mul_const _),
    oneBodyObs_def, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_mul_const, integral_chi3_rescaled_shift hε p.1.1]
  · intro p hp; rw [mem_localBallPts, Metric.mem_ball, dist_zero_right, not_lt] at hp
    rw [ha_supp (ε • p.1.1) p.1.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; exact (div_le_iff₀' hε).mp hp), mul_zero]

private def shiftDistinct2 (ω : PhaseConfig) (y : Space3) :
    distinctTuples 2 ω.pts ≃ distinctTuples 2 (phaseConfigShift y ω).pts where
  toFun u := ⟨pairTuple ((u.1 0).1 - y, (u.1 0).2) ((u.1 1).1 - y, (u.1 1).2),
    mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ by
      have hne : u.1 0 ≠ u.1 1 := fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · rw [pairTuple_zero, pairTuple_one, Prod.mk.injEq] at hij
        exact absurd (Prod.ext (by
          rw [← sub_add_cancel (u.1 0).1 y, ← sub_add_cancel (u.1 1).1 y, hij.1]) hij.2) hne
      · rw [pairTuple_zero, pairTuple_one, Prod.mk.injEq] at hij
        exact absurd (Prod.ext (by
          rw [← sub_add_cancel (u.1 1).1 y, ← sub_add_cancel (u.1 0).1 y, hij.1]) hij.2) hne.symm
      · rfl,
     by
      rintro _ ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl
      · rw [pairTuple_zero, mem_pts_phaseConfigShift, sub_add_cancel]
        exact (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩
      · rw [pairTuple_one, mem_pts_phaseConfigShift, sub_add_cancel]
        exact (mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩⟩⟩
  invFun v := ⟨pairTuple ((v.1 0).1 + y, (v.1 0).2) ((v.1 1).1 + y, (v.1 1).2),
    mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ by
      have hne : v.1 0 ≠ v.1 1 := fun h ↦ absurd ((mem_distinctTuples_iff.mp v.2).1 h) (by decide)
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · rw [pairTuple_zero, pairTuple_one, Prod.mk.injEq] at hij
        exact absurd (Prod.ext (by
          rw [← add_sub_cancel_right (v.1 0).1 y, ← add_sub_cancel_right (v.1 1).1 y, hij.1])
          hij.2) hne
      · rw [pairTuple_zero, pairTuple_one, Prod.mk.injEq] at hij
        exact absurd (Prod.ext (by
          rw [← add_sub_cancel_right (v.1 1).1 y, ← add_sub_cancel_right (v.1 0).1 y, hij.1])
          hij.2) hne.symm
      · rfl,
     by
      rintro _ ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl
      · rw [pairTuple_zero]
        exact mem_pts_phaseConfigShift.mp ((mem_distinctTuples_iff.mp v.2).2 ⟨0, rfl⟩)
      · rw [pairTuple_one]
        exact mem_pts_phaseConfigShift.mp ((mem_distinctTuples_iff.mp v.2).2 ⟨1, rfl⟩)⟩⟩
  left_inv u := Subtype.ext (funext fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · dsimp only; rw [pairTuple_zero, pairTuple_zero, sub_add_cancel, Prod.mk.eta]
    · dsimp only; rw [pairTuple_one, pairTuple_one, sub_add_cancel, Prod.mk.eta])
  right_inv v := Subtype.ext (funext fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · dsimp only; rw [pairTuple_zero, pairTuple_zero, add_sub_cancel_right, Prod.mk.eta]
    · dsimp only; rw [pairTuple_one, pairTuple_one, add_sub_cancel_right, Prod.mk.eta])

/-- Micro-to-macro Fubini localization identity for 2-body smeared empirical observables on any
spatially locally finite `ω : PhaseConfig`. -/
theorem twoBodyObs_mollified_fubini {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    {ε : ℝ} (hε : 0 < ε) {a : (Fin 2 → Space3 × Space3) → ℝ}
    (R : ℝ) (ha_supp : ∀ u : Fin 2 → Space3 × Space3,
      R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → a u = 0) :
    twoBodyObs (fun u ↦ ε ^ 3 * a u) ω =
      ∫ x : Space3, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) *
        a (pairTuple ((u' 0).1 + ε⁻¹ • x, (u' 0).2) ((u' 1).1 + ε⁻¹ • x, (u' 1).2)))
        (phaseConfigShift (ε⁻¹ • x) ω) := by
  have hsub : {u : distinctTuples 2 ω.pts |
      (u.1 0).1 ∈ Metric.ball 0 R ∧ (u.1 1).1 ∈ Metric.ball 0 R}.Finite := by
    have hfin2 := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω
      (Metric.isBounded_ball (x := (0 : Space3)) (r := R)))
    refine Set.Finite.of_finite_image (f := Subtype.val) (hfin2.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨u, ⟨h0, h1⟩, rfl⟩
    refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
    rintro _ ⟨i, rfl⟩; rcases fin2_cases i with rfl | rfl
    · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩, h0, trivial⟩
    · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩, h1, trivial⟩
  let T_fin := hsub.toFinset
  have hout : ∀ u ∉ T_fin, a u.1 = 0 := fun u hu ↦ by
    have hn : ¬ ((u.1 0).1 ∈ Metric.ball 0 R ∧ (u.1 1).1 ∈ Metric.ball 0 R) :=
      mt hsub.mem_toFinset.mpr hu
    rw [not_and_or, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
      not_lt, not_lt] at hn
    exact ha_supp u.1 hn
  have hshift_eq : ∀ x : Space3,
      twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) *
        a (pairTuple ((u' 0).1 + ε⁻¹ • x, (u' 0).2) ((u' 1).1 + ε⁻¹ • x, (u' 1).2)))
        (phaseConfigShift (ε⁻¹ • x) ω) =
      (1 / 2 : ℝ) * ∑ u ∈ T_fin, chi3 (-((u.1 0).1 - ε⁻¹ • x)) * a u.1 := fun x ↦ by
    let emb := shiftDistinct2 ω (ε⁻¹ • x)
    rw [twoBodyObs_def, ← emb.tsum_eq]
    have hpt : ∀ u : distinctTuples 2 ω.pts,
        chi3 (-((emb u).1 0).1) * a (pairTuple (((emb u).1 0).1 + ε⁻¹ • x, ((emb u).1 0).2)
          (((emb u).1 1).1 + ε⁻¹ • x, ((emb u).1 1).2)) =
        chi3 (-((u.1 0).1 - ε⁻¹ • x)) * a u.1 := fun u ↦ by
      have he_val : (emb u).1 = pairTuple ((u.1 0).1 - ε⁻¹ • x, (u.1 0).2)
          ((u.1 1).1 - ε⁻¹ • x, (u.1 1).2) := rfl
      have he0 : ((emb u).1 0).1 = (u.1 0).1 - ε⁻¹ • x := by
        rw [he_val, pairTuple_zero]
      have hpair : pairTuple (((emb u).1 0).1 + ε⁻¹ • x, ((emb u).1 0).2)
          (((emb u).1 1).1 + ε⁻¹ • x, ((emb u).1 1).2) = u.1 := by
        refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl
        · rw [he_val, pairTuple_zero, pairTuple_zero, sub_add_cancel, Prod.mk.eta]
        · rw [he_val, pairTuple_one, pairTuple_one, sub_add_cancel, Prod.mk.eta]
      rw [hpair, he0]
    simp_rw [hpt]
    have htsum : (∑' u : distinctTuples 2 ω.pts, chi3 (-((u.1 0).1 - ε⁻¹ • x)) * a u.1) =
        ∑ u ∈ T_fin, chi3 (-((u.1 0).1 - ε⁻¹ • x)) * a u.1 :=
      tsum_eq_sum (s := T_fin) fun u hu ↦ by rw [hout u hu, mul_zero]
    rw [htsum]
  simp_rw [hshift_eq]
  rw [integral_const_mul, integral_finsetSum T_fin (fun u _ ↦
    (integrable_chi3_shifted hε (u.1 0).1).mul_const _), twoBodyObs_def, tsum_eq_sum (s := T_fin)]
  · congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_mul_const, integral_chi3_rescaled_shift hε (u.1 0).1]
  · intro u hu; rw [hout u hu, mul_zero]

end Papers.arxiv_2608_10612
