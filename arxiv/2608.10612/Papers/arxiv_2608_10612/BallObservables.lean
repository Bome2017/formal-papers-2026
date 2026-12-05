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

public import Papers.arxiv_2608_10612.Defs
public import PaperLib.Probability.PointProcess.EuclideanPointConfig

/-!
# Microscopic Phase Configurations, Spatial Shifts, and Unit-Ball Observables

Formalization of the spatially locally finite microscopic phase space (`PhaseConfig`) and the
`ℝ≥0∞`-valued unit-ball particle count and kinetic energy observables (`(1.12)`) from Section 1.2
(`\label{subsec:motivation}`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics:
A Modern Exposition* (`arXiv:2608.10612v1`) under standard Lean axioms. Giry measurability and
lattice unit-ball moment domination continue in `BallMeasurability.lean` and
`BallLatticeBounds.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».PhaseConfig`, `Papers.«arxiv-2608.10612».IsSpatiallyLocallyFinite`,
  `Papers.«arxiv-2608.10612».phaseConfigShift`:
  locally finite microscopic phase configurations and spatial translations.
* `Papers.«arxiv-2608.10612».ballParticleCount`, `Papers.«arxiv-2608.10612».ballKineticEnergy`:
  `ℝ≥0∞`-valued unit-ball particle count and kinetic energy observables, finiteness on spatially
  locally finite configurations, blowup on locally infinite balls, and `.toReal` sum identities.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–354):
  `PhaseConfig`, `IsSpatiallyLocallyFinite`, `phaseConfigShift`, `ballParticleCount`, and
  `ballKineticEnergy` (`(1.12)`).
-/

public section

noncomputable section

open Bornology MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2608_10612

/-! ### 1. Microscopic Phase Space and Spatial Shifts -/

/-- Locally finite microscopic particle configuration space `PointConfig (Space3 × Space3)`. -/
abbrev PhaseConfig : Type := PointConfig (Space3 × Space3)

/-- Spatial local finiteness: every bounded `Λ ⊆ ℝ³` contains finitely many particles. -/
def IsSpatiallyLocallyFinite (ω : PhaseConfig) : Prop :=
  ∀ ⦃Λ : Set Space3⦄, IsBounded Λ → (ω.pts ∩ (Λ ×ˢ univ)).Finite

@[simp, grind =]
theorem isSpatiallyLocallyFinite_iff {ω : PhaseConfig} :
    IsSpatiallyLocallyFinite ω ↔
      ∀ ⦃Λ : Set Space3⦄, IsBounded Λ → (ω.pts ∩ (Λ ×ˢ univ)).Finite := by rfl

/-- Spatial shift translating each particle `(q, v) ∈ ω.pts` to `(q - y, v)`. -/
def phaseConfigShift (y : Space3) (ω : PhaseConfig) : PhaseConfig :=
  PointConfig.shift (y, 0) ω

theorem phaseConfigShift_def (y : Space3) (ω : PhaseConfig) :
    phaseConfigShift y ω = PointConfig.shift (y, 0) ω := by rfl

@[grind =]
theorem pts_phaseConfigShift (y : Space3) (ω : PhaseConfig) :
    (phaseConfigShift y ω).pts = (fun p : Space3 × Space3 ↦ (p.1 - y, p.2)) '' ω.pts := by
  rw [phaseConfigShift_def, PointConfig.pts_shift]; ext ⟨q, v⟩
  simp only [mem_image, Prod.exists, Prod.mk_sub_mk, sub_zero]

@[simp, grind =]
theorem mem_pts_phaseConfigShift {y : Space3} {ω : PhaseConfig} {p : Space3 × Space3} :
    p ∈ (phaseConfigShift y ω).pts ↔ (p.1 + y, p.2) ∈ ω.pts := by
  rcases p with ⟨q, v⟩; rw [phaseConfigShift_def, PointConfig.mem_pts_shift]
  simp only [Prod.mk_add_mk, add_zero]

@[simp, grind =]
theorem phaseConfigShift_zero (ω : PhaseConfig) : phaseConfigShift 0 ω = ω := by
  ext ⟨q, v⟩; simp

@[simp, grind =]
theorem phaseConfigShift_add (y₁ y₂ : Space3) (ω : PhaseConfig) :
    phaseConfigShift (y₁ + y₂) ω = phaseConfigShift y₂ (phaseConfigShift y₁ ω) := by
  ext ⟨q, v⟩; simp only [mem_pts_phaseConfigShift]; rw [add_assoc, add_comm y₂ y₁]

theorem phaseConfigShift_phaseConfigShift (y₁ y₂ : Space3) (ω : PhaseConfig) :
    phaseConfigShift y₂ (phaseConfigShift y₁ ω) = phaseConfigShift (y₁ + y₂) ω :=
  (phaseConfigShift_add y₁ y₂ ω).symm

@[fun_prop]
theorem measurable_phaseConfigShift (y : Space3) : Measurable (phaseConfigShift y) :=
  PointConfig.measurable_shift (y, (0 : Space3))

/-- Spatial shifts preserve `IsSpatiallyLocallyFinite`. -/
theorem isSpatiallyLocallyFinite_phaseConfigShift {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (y : Space3) :
    IsSpatiallyLocallyFinite (phaseConfigShift y ω) := fun Λ hΛ ↦ by
  refine ((hω (isBounded_vadd y hΛ)).image (fun p : Space3 × Space3 ↦ (p.1 - y, p.2))).subset ?_
  rintro ⟨q, v⟩ ⟨hqv, hqΛ, -⟩
  exact ⟨(q + y, v), ⟨mem_pts_phaseConfigShift.mp hqv, ⟨q, hqΛ, add_comm y q⟩, trivial⟩, by simp⟩

/-! ### 2. Unit-Ball Particle Count and Kinetic Energy in `ℝ≥0∞` -/

/-- Unit-ball particle count `∑_{(q, v) ∈ ω, q ∈ B(x, 1)} 1` centered at `x ∈ ℝ³` in `ℝ≥0∞`. -/
def ballParticleCount (x : Space3) (ω : PhaseConfig) : ℝ≥0∞ :=
  ∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1.1

theorem ballParticleCount_def (x : Space3) (ω : PhaseConfig) :
    ballParticleCount x ω =
      ∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1.1 := by
  unfold ballParticleCount; rfl

/-- Unit-ball kinetic energy `(1 / 2) ∑_{(q, v) ∈ ω, q ∈ B(x, 1)} ‖v‖²` centered at `x ∈ ℝ³`
in `ℝ≥0∞`. -/
def ballKineticEnergy (x : Space3) (ω : PhaseConfig) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∑' p : ω.pts,
    (Metric.ball x 1).indicator (fun _ ↦ ENNReal.ofReal (‖p.1.2‖ ^ 2)) p.1.1

theorem ballKineticEnergy_def (x : Space3) (ω : PhaseConfig) :
    ballKineticEnergy x ω =
      (1 / 2 : ℝ≥0∞) * ∑' p : ω.pts,
        (Metric.ball x 1).indicator (fun _ ↦ ENNReal.ofReal (‖p.1.2‖ ^ 2)) p.1.1 := by
  unfold ballKineticEnergy; rfl

/-- If infinitely many particles lie in `Metric.ball x 1`, `ballParticleCount x ω = ⊤`. -/
theorem ballParticleCount_eq_top_of_infinite (x : Space3) (ω : PhaseConfig)
    (hinf : (ω.pts ∩ (Metric.ball x 1 ×ˢ univ)).Infinite) : ballParticleCount x ω = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq n
  have hs_pts : ∀ p ∈ s, p ∈ ω.pts := fun p hp ↦ (hs_sub hp).1
  let s' : Finset ω.pts := s.attach.map
    ⟨fun p ↦ ⟨p.1, hs_pts p.1 p.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hs'_card : s'.card = n := by
    rw [Finset.card_map, Finset.card_attach, hs_card]
  have hs'_sum : (n : ℝ≥0∞) =
      ∑ p ∈ s', (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1.1 := by
    calc (n : ℝ≥0∞) = (s'.card : ℝ≥0∞) := by rw [hs'_card]
      _ = ∑ _p ∈ s', (1 : ℝ≥0∞) := by simp
      _ = ∑ p ∈ s', (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1.1 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rcases Finset.mem_map.mp hp with ⟨⟨q, hq⟩, _, rfl⟩
          exact (Set.indicator_of_mem (hs_sub hq).2.1 (fun _ ↦ (1 : ℝ≥0∞))).symm
  have hle : (n : ℝ≥0∞) ≤ ballParticleCount x ω := by
    rw [hs'_sum, ballParticleCount_def]
    exact sum_le_tsum s'
  exact absurd (hle.trans_lt hn) (lt_irrefl _)

private def finSpatiallyBoundedPts (ω : PhaseConfig) (Λ : Set Space3)
    (hΛ : IsBounded Λ) (hω : IsSpatiallyLocallyFinite ω) : Finset ω.pts :=
  (Set.Finite.of_finite_image (s := {p : ω.pts | p.1.1 ∈ Λ}) (f := Subtype.val)
    ((hω hΛ).subset (by rintro _ ⟨p, hpΛ, rfl⟩; exact ⟨p.2, hpΛ, trivial⟩))
    Subtype.val_injective.injOn).toFinset

private lemma mem_finSpatiallyBoundedPts_iff {ω : PhaseConfig} {Λ : Set Space3}
    {hΛ : IsBounded Λ} {hω : IsSpatiallyLocallyFinite ω} {p : ω.pts} :
    p ∈ finSpatiallyBoundedPts ω Λ hΛ hω ↔ p.1.1 ∈ Λ := by simp [finSpatiallyBoundedPts]

private lemma tsum_indicator_bounded_eq_sum {ω : PhaseConfig} (Λ : Set Space3)
    (hΛ : IsBounded Λ) (hω : IsSpatiallyLocallyFinite ω) (f : Space3 × Space3 → ℝ) :
    (∑' p : ω.pts, Λ.indicator (fun _ ↦ f p.1) p.1.1) =
      ∑ p ∈ finSpatiallyBoundedPts ω Λ hΛ hω, f p.1 := by
  rw [tsum_eq_sum (s := finSpatiallyBoundedPts ω Λ hΛ hω)]
  · exact Finset.sum_congr rfl fun p hp ↦ indicator_of_mem (mem_finSpatiallyBoundedPts_iff.mp hp) _
  · exact fun p hp ↦ indicator_of_notMem (mt mem_finSpatiallyBoundedPts_iff.mpr hp) _

private lemma tsum_indicator_bounded_eq_sum_ennreal {ω : PhaseConfig} (Λ : Set Space3)
    (hΛ : IsBounded Λ) (hω : IsSpatiallyLocallyFinite ω) (f : Space3 × Space3 → ℝ≥0∞) :
    (∑' p : ω.pts, Λ.indicator (fun _ ↦ f p.1) p.1.1) =
      ∑ p ∈ finSpatiallyBoundedPts ω Λ hΛ hω, f p.1 := by
  rw [tsum_eq_sum (s := finSpatiallyBoundedPts ω Λ hΛ hω)]
  · exact Finset.sum_congr rfl fun p hp ↦ indicator_of_mem (mem_finSpatiallyBoundedPts_iff.mp hp) _
  · exact fun p hp ↦ indicator_of_notMem (mt mem_finSpatiallyBoundedPts_iff.mpr hp) _

/-- On any spatially locally finite configuration `ω`, `ballParticleCount x ω < ⊤`. -/
theorem ballParticleCount_lt_top_of_isSpatiallyLocallyFinite {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (x : Space3) : ballParticleCount x ω < ⊤ := by
  rw [ballParticleCount_def,
    tsum_indicator_bounded_eq_sum_ennreal (Metric.ball x 1) Metric.isBounded_ball hω
      (fun _ ↦ (1 : ℝ≥0∞)),
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.natCast_lt_top _

/-- On any spatially locally finite configuration `ω`, `ballKineticEnergy x ω < ⊤`. -/
theorem ballKineticEnergy_lt_top_of_isSpatiallyLocallyFinite {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (x : Space3) : ballKineticEnergy x ω < ⊤ := by
  rw [ballKineticEnergy_def,
    tsum_indicator_bounded_eq_sum_ennreal (Metric.ball x 1) Metric.isBounded_ball hω
      (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ 2))]
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.one_ne_top (by simp))
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)

/-- On any spatially locally finite configuration `ω`, `(ballParticleCount x ω).toReal` equals
the real indicator sum over `Metric.ball x 1`. -/
theorem ballParticleCount_toReal_eq_tsum {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (x : Space3) :
    (ballParticleCount x ω).toReal =
      ∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ)) p.1.1 := by
  rw [ballParticleCount_def,
    tsum_indicator_bounded_eq_sum_ennreal (Metric.ball x 1) Metric.isBounded_ball hω
      (fun _ ↦ (1 : ℝ≥0∞)),
    tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω (fun _ ↦ (1 : ℝ)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_one,
    ENNReal.toReal_natCast]

/-- On any spatially locally finite configuration `ω`, `(ballKineticEnergy x ω).toReal` equals
the real `(1 / 2) ∑ ‖v‖²` indicator sum over `Metric.ball x 1`. -/
theorem ballKineticEnergy_toReal_eq_tsum {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (x : Space3) :
    (ballKineticEnergy x ω).toReal =
      (1 / 2 : ℝ) * ∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ ‖p.1.2‖ ^ 2) p.1.1 := by
  rw [ballKineticEnergy_def, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat,
    tsum_indicator_bounded_eq_sum_ennreal (Metric.ball x 1) Metric.isBounded_ball hω
      (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ 2)),
    tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω (fun q ↦ ‖q.2‖ ^ 2),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)

end Papers.arxiv_2608_10612
