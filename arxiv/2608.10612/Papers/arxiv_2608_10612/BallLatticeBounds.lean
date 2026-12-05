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

public import Papers.arxiv_2608_10612.BallObservables

/-!
# Cubic Lattice Unit-Ball Covering and Velocity-Moment Domination

Formalization of the cubic lattice unit-ball covering (`latticePt3`, `latticeBallCover`), spatial
local finiteness criterion from finite lattice-ball particle counts, and the quadratic unit-ball
domination of local particle and velocity moments up to order three (`(1.12)`) from Section 1.2
(`\label{subsec:motivation}`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics:
A Modern Exposition* (`arXiv:2608.10612v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».latticePt3`, `Papers.«arxiv-2608.10612».nearestLattice3`,
  `Papers.«arxiv-2608.10612».latticeBallCover`:
  cubic integer lattice embedding, nearest lattice point (`≤ √3 / 2 < 1`), and finite box cover.
* `Papers.«arxiv-2608.10612».isSpatiallyLocallyFinite_of_forall_lattice_ballParticleCount_lt_top`:
  spatial local finiteness deduced from finite `ballParticleCount` across all lattice centers.
* `Papers.«arxiv-2608.10612».sum_velocity_moments_le_ball_squares`:
  domination of local empirical sums of `1`, `‖v‖`, `‖v‖²`, and `‖v‖³` on `Metric.ball y R` by
  squared unit-ball counts and kinetic energies over `latticeBallCover y R`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–354):
  cubic lattice unit-ball covering and quadratic moment bound `(1.12)`.
-/

public section

noncomputable section

open Bornology Metric Real Set
open scoped ENNReal

namespace Papers.arxiv_2608_10612

private def finSpatiallyBoundedPts (ω : PhaseConfig) (Λ : Set Space3)
    (hΛ : IsBounded Λ) (hω : IsSpatiallyLocallyFinite ω) : Finset ω.pts :=
  (Set.Finite.of_finite_image (s := {p : ω.pts | p.1.1 ∈ Λ}) (f := Subtype.val)
    (((isSpatiallyLocallyFinite_iff.mp hω) hΛ).subset
      (by rintro _ ⟨p, hpΛ, rfl⟩; exact ⟨p.2, hpΛ, trivial⟩))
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

/-- Embedding `ℤ³ → ℝ³` of the cubic integer lattice into `Space3`. -/
def latticePt3 (z : Fin 3 → ℤ) : Space3 := WithLp.toLp 2 (fun α ↦ (z α : ℝ))

theorem latticePt3_def (z : Fin 3 → ℤ) : latticePt3 z = WithLp.toLp 2 (fun α ↦ (z α : ℝ)) := by
  unfold latticePt3; rfl

@[simp, grind =]
theorem latticePt3_apply (z : Fin 3 → ℤ) (α : Fin 3) : latticePt3 z α = (z α : ℝ) := by
  unfold latticePt3; rfl

@[simp] theorem latticePt3_zero : latticePt3 0 = 0 := by ext α; simp

theorem latticePt3_add (z₁ z₂ : Fin 3 → ℤ) :
    latticePt3 (z₁ + z₂) = latticePt3 z₁ + latticePt3 z₂ := by ext α; simp

/-- Nearest integer lattice point `(⌊y₀ + 1/2⌋, ⌊y₁ + 1/2⌋, ⌊y₂ + 1/2⌋)` to `y ∈ ℝ³`. -/
def nearestLattice3 (y : Space3) : Fin 3 → ℤ := fun α ↦ ⌊y α + 1 / 2⌋

@[simp] theorem nearestLattice3_apply (y : Space3) (α : Fin 3) :
    nearestLattice3 y α = ⌊y α + 1 / 2⌋ := by unfold nearestLattice3; rfl

private lemma abs_sub_nearestLattice3_le (y : Space3) (α : Fin 3) :
    |y α - (nearestLattice3 y α : ℝ)| ≤ 1 / 2 := by
  have h1 : (⌊y α + 1 / 2⌋ : ℝ) ≤ y α + 1 / 2 := Int.floor_le (y α + 1 / 2)
  have h2 : y α + 1 / 2 < (⌊y α + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (y α + 1 / 2)
  rw [nearestLattice3_apply, abs_le]; constructor <;> linarith

/-- Every point `y ∈ ℝ³` lies within distance `√3 / 2 < 1` of `nearestLattice3 y`. -/
theorem norm_sub_nearestLattice3_le (y : Space3) :
    ‖y - latticePt3 (nearestLattice3 y)‖ ≤ Real.sqrt 3 / 2 ∧ Real.sqrt 3 / 2 < 1 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)]⟩
  rw [← Real.sqrt_sq (norm_nonneg (y - latticePt3 (nearestLattice3 y))), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ α : Fin 3, ‖(y - latticePt3 (nearestLattice3 y)) α‖ ^ 2 ≤ 3 / 4 :=
    (Finset.sum_le_sum fun α _ ↦ show _ ≤ (1 / 4 : ℝ) by
      rw [PiLp.sub_apply, latticePt3_apply, Real.norm_eq_abs]
      nlinarith [abs_sub_nearestLattice3_le y α,
        abs_nonneg (y α - (nearestLattice3 y α : ℝ))]).trans_eq (by norm_num)
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_div (by norm_num), h4])

/-- Every point `y ∈ ℝ³` admits an integer lattice point at distance at most `√3 / 2 < 1`. -/
theorem exists_latticePt3_dist_le (y : Space3) :
    ∃ z : Fin 3 → ℤ, ‖y - latticePt3 z‖ ≤ Real.sqrt 3 / 2 ∧ Real.sqrt 3 / 2 < 1 :=
  ⟨nearestLattice3 y, norm_sub_nearestLattice3_le y⟩

/-- Finite integer lattice box covering `Metric.ball y R` by unit balls. -/
def latticeBallCover (y : Space3) (R : ℝ) : Finset (Fin 3 → ℤ) :=
  let M : ℤ := (⌈‖y‖ + R + 1⌉₊ : ℤ)
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-M) M

theorem latticeBallCover_def (y : Space3) (R : ℝ) :
    latticeBallCover y R =
      Fintype.piFinset fun _ : Fin 3 ↦
        Finset.Icc (-(⌈‖y‖ + R + 1⌉₊ : ℤ)) (⌈‖y‖ + R + 1⌉₊ : ℤ) := by rfl

/-- Every open ball `Metric.ball y R` is covered by unit balls over `latticeBallCover y R`. -/
theorem ball_subset_biUnion_latticeBallCover (y : Space3) (R : ℝ) :
    Metric.ball y R ⊆ ⋃ z ∈ latticeBallCover y R, Metric.ball (latticePt3 z) 1 := by
  intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx
  refine mem_biUnion ?_ ?_ (x := nearestLattice3 x)
  · rw [Finset.mem_coe, latticeBallCover_def, Fintype.mem_piFinset]; intro α; rw [Finset.mem_Icc]
    have htri := norm_add_le (x - y) y; rw [sub_add_cancel] at htri
    have hx_coord : |x α| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x α
    have h1 := abs_sub_abs_le_abs_sub (nearestLattice3 x α : ℝ) (x α); rw [abs_sub_comm] at h1
    have hz_abs : |(nearestLattice3 x α : ℝ)| ≤ (⌈‖y‖ + R + 1⌉₊ : ℝ) := by
      linarith [abs_sub_nearestLattice3_le x α, Nat.le_ceil (‖y‖ + R + 1)]
    rw [abs_le] at hz_abs; exact ⟨by exact_mod_cast hz_abs.1, by exact_mod_cast hz_abs.2⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_nearestLattice3_le x).1.trans_lt (norm_sub_nearestLattice3_le x).2

/-- Exact cardinality `(2 ⌈‖y‖ + R + 1⌉₊ + 1)³` of `latticeBallCover y R`. -/
theorem card_latticeBallCover_eq (y : Space3) (R : ℝ) :
    (latticeBallCover y R).card = (2 * ⌈‖y‖ + R + 1⌉₊ + 1) ^ 3 := by
  rw [latticeBallCover_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; congr 1; rw [Int.card_Icc]; omega

/-- Finiteness of `ballParticleCount (latticePt3 z) ω` across all `z : ℤ³` implies
`IsSpatiallyLocallyFinite ω`. -/
theorem isSpatiallyLocallyFinite_of_forall_lattice_ballParticleCount_lt_top {ω : PhaseConfig}
    (h : ∀ z : Fin 3 → ℤ, ballParticleCount (latticePt3 z) ω < ⊤) :
    IsSpatiallyLocallyFinite ω := by
  rw [isSpatiallyLocallyFinite_iff]; intro Λ hΛ
  obtain ⟨r, hr⟩ := hΛ.subset_closedBall (0 : Space3)
  have hfin_z : ∀ z : Fin 3 → ℤ, (ω.pts ∩ (Metric.ball (latticePt3 z) 1 ×ˢ univ)).Finite := by
    intro z; by_contra hinf
    exact (h z).ne (ballParticleCount_eq_top_of_infinite (latticePt3 z) ω hinf)
  refine ((latticeBallCover 0 (r + 1)).finite_toSet.biUnion fun z _ ↦ hfin_z z).subset ?_
  rintro ⟨q, v⟩ ⟨hqv, hqΛ, -⟩
  have hq_ball : q ∈ Metric.ball (0 : Space3) (r + 1) :=
    Metric.closedBall_subset_ball (lt_add_one r) (hr hqΛ)
  rcases mem_iUnion₂.mp (ball_subset_biUnion_latticeBallCover 0 (r + 1) hq_ball) with
    ⟨z, hz, hqz⟩
  exact mem_biUnion (Finset.mem_coe.mpr hz) ⟨hqv, hqz, trivial⟩

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    nlinarith [ha j (Finset.mem_insert_self j s),
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi),
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (F : Finset ι)
    (S : ι → Finset α) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ F.biUnion S, g x ≤ ∑ i ∈ F, ∑ x ∈ S i, g x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    linarith [Finset.sum_union_inter (s₁ := S j) (s₂ := F.biUnion S) (f := g),
      Finset.sum_nonneg fun x (_ : x ∈ S j ∩ F.biUnion S) ↦ hg x]

private lemma unit_ball_moments_le_squares {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (x : Space3) :
    let N := (ballParticleCount x ω).toReal
    let ι := (ballKineticEnergy x ω).toReal
    (∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ)) p.1.1) ≤
      4 * (1 + N ^ 2 + ι ^ 2) ∧
    (∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ ‖p.1.2‖) p.1.1) ≤
      4 * (1 + N ^ 2 + ι ^ 2) ∧
    (∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ ‖p.1.2‖ ^ 2) p.1.1) ≤
      4 * (1 + N ^ 2 + ι ^ 2) ∧
    (∑' p : ω.pts, (Metric.ball x 1).indicator (fun _ ↦ ‖p.1.2‖ ^ 3) p.1.1) ≤
      4 * (1 + N ^ 2 + ι ^ 2) := by
  intro N ι
  let S := finSpatiallyBoundedPts ω (Metric.ball x 1) Metric.isBounded_ball hω
  have hN : N = ∑ _p ∈ S, (1 : ℝ) := by
    dsimp only [N]
    rw [ballParticleCount_toReal_eq_tsum hω x,
      tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω fun _ ↦ 1]
  have hι : 2 * ι = ∑ p ∈ S, ‖p.1.2‖ ^ 2 := by
    dsimp only [ι]
    rw [ballKineticEnergy_toReal_eq_tsum hω x,
      tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω fun q ↦ ‖q.2‖ ^ 2]
    ring
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hι0 : 0 ≤ ι := ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ballParticleCount_toReal_eq_tsum hω x]
    change N ≤ 4 * (1 + N ^ 2 + ι ^ 2)
    nlinarith [sq_nonneg (N - 1), sq_nonneg ι]
  · rw [tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω (fun q ↦ ‖q.2‖)]
    have h1 : ∑ p ∈ S, ‖p.1.2‖ ≤ ∑ p ∈ S, ((1 + ‖p.1.2‖ ^ 2) / 2) :=
      Finset.sum_le_sum fun p _ ↦ by nlinarith [sq_nonneg (‖p.1.2‖ - 1)]
    have h2 : ∑ p ∈ S, ((1 + ‖p.1.2‖ ^ 2) / 2) = (1 / 2) * N + ι := by
      rw [show ∑ p ∈ S, ((1 + ‖p.1.2‖ ^ 2) / 2) =
          (1 / 2) * (∑ _p ∈ S, (1 : ℝ)) + (1 / 2) * ∑ p ∈ S, ‖p.1.2‖ ^ 2 by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← hN, ← hι]; ring
    nlinarith [sq_nonneg (N - 1), sq_nonneg (ι - 1)]
  · rw [tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω
      (fun q ↦ ‖q.2‖ ^ 2), ← hι]; nlinarith [sq_nonneg N, sq_nonneg (ι - 1)]
  · rw [tsum_indicator_bounded_eq_sum (Metric.ball x 1) Metric.isBounded_ball hω
      (fun q ↦ ‖q.2‖ ^ 3)]
    have hpow3 : ∑ p ∈ S, ‖p.1.2‖ ^ 3 ≤ ∑ p ∈ S, (1 + ‖p.1.2‖ ^ 4) :=
      Finset.sum_le_sum fun p _ ↦ by
        rcases le_total ‖p.1.2‖ 1 with hv1 | hv1
        · linarith [pow_le_one₀ (n := 3) (norm_nonneg p.1.2) hv1,
            show 0 ≤ ‖p.1.2‖ ^ 4 by positivity]
        · nlinarith [pow_nonneg (norm_nonneg p.1.2) 3]
    have hsq := sum_sq_le_sq_sum_of_nonneg S (a := fun p : ω.pts ↦ ‖p.1.2‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _)
    rw [show (∑ p ∈ S, (‖p.1.2‖ ^ 2) ^ 2) = ∑ p ∈ S, ‖p.1.2‖ ^ 4 from
      Finset.sum_congr rfl fun _ _ ↦ by ring, ← hι] at hsq
    rw [Finset.sum_add_distrib, ← hN] at hpow3; nlinarith [sq_nonneg (N - 1)]

/-- On any spatially locally finite configuration `ω`, empirical sums of `1`, `‖v‖`, `‖v‖²`, and
`‖v‖³` over `Metric.ball y R` (`R > 0`) are dominated by squared unit-ball counts and kinetic
energies over `latticeBallCover y R`. -/
theorem sum_velocity_moments_le_ball_squares {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    (y : Space3) {R : ℝ} (hR : 0 < R) :
    let F := latticeBallCover y R
    let C_R : ℝ := 4 * max 1 (F.card : ℝ)
    let M_F : ℝ := 1 + ∑ z ∈ F,
      ((ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2)
    0 < R ∧ 0 < C_R ∧
    (∑' p : ω.pts, (Metric.ball y R).indicator (fun _ ↦ (1 : ℝ)) p.1.1) ≤ C_R * M_F ∧
    (∑' p : ω.pts, (Metric.ball y R).indicator (fun _ ↦ ‖p.1.2‖) p.1.1) ≤ C_R * M_F ∧
    (∑' p : ω.pts, (Metric.ball y R).indicator (fun _ ↦ ‖p.1.2‖ ^ 2) p.1.1) ≤ C_R * M_F ∧
    (∑' p : ω.pts, (Metric.ball y R).indicator (fun _ ↦ ‖p.1.2‖ ^ 3) p.1.1) ≤ C_R * M_F := by
  intro F C_R M_F
  have hcov := ball_subset_biUnion_latticeBallCover y R
  have hdom : ∀ (g : Space3 × Space3 → ℝ), (∀ q, 0 ≤ g q) →
      (∀ z ∈ F, (∑' p : ω.pts, (Metric.ball (latticePt3 z) 1).indicator (fun _ ↦ g p.1) p.1.1) ≤
        4 * (1 + (ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2)) →
      (∑' p : ω.pts, (Metric.ball y R).indicator (fun _ ↦ g p.1) p.1.1) ≤ C_R * M_F := by
    intro g hg hunit; classical
    rw [tsum_indicator_bounded_eq_sum (Metric.ball y R) Metric.isBounded_ball hω g]
    let S_R := finSpatiallyBoundedPts ω (Metric.ball y R) Metric.isBounded_ball hω
    let S_z (z : Fin 3 → ℤ) :=
      finSpatiallyBoundedPts ω (Metric.ball (latticePt3 z) 1) Metric.isBounded_ball hω
    have hsub : S_R ⊆ F.biUnion S_z := fun p hp ↦ by
      rcases mem_iUnion₂.mp (hcov (mem_finSpatiallyBoundedPts_iff.mp hp)) with ⟨z, hzF, hpz⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzF, mem_finSpatiallyBoundedPts_iff.mpr hpz⟩
    calc ∑ p ∈ S_R, g p.1
        ≤ ∑ p ∈ F.biUnion S_z, g p.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg p.1
      _ ≤ ∑ z ∈ F, ∑ p ∈ S_z z, g p.1 := sum_biUnion_le_of_nonneg F S_z fun p ↦ hg p.1
      _ = ∑ z ∈ F,
            (∑' p : ω.pts, (Metric.ball (latticePt3 z) 1).indicator (fun _ ↦ g p.1) p.1.1) :=
          Finset.sum_congr rfl fun z _ ↦ (tsum_indicator_bounded_eq_sum
            (Metric.ball (latticePt3 z) 1) Metric.isBounded_ball hω g).symm
      _ ≤ ∑ z ∈ F, 4 * (1 + (ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2) := Finset.sum_le_sum hunit
      _ ≤ C_R * M_F := by
          rw [← Finset.mul_sum]
          have h1 : (∑ z ∈ F, (1 + (ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
              (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2)) = (F.card : ℝ) +
              ∑ z ∈ F, ((ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
                (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2) := by
            simp_rw [add_assoc]
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1]
          have hsum0 : 0 ≤ ∑ z ∈ F, ((ballParticleCount (latticePt3 z) ω).toReal ^ 2 +
              (ballKineticEnergy (latticePt3 z) ω).toReal ^ 2) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          dsimp only [C_R, M_F]
          nlinarith [le_max_left (1 : ℝ) (F.card : ℝ), le_max_right (1 : ℝ) (F.card : ℝ)]
  exact ⟨hR, by positivity,
    hdom (fun _ ↦ 1) (fun _ ↦ zero_le_one) fun z _ ↦
      (unit_ball_moments_le_squares hω (latticePt3 z)).1,
    hdom (fun q ↦ ‖q.2‖) (fun _ ↦ norm_nonneg _) fun z _ ↦
      (unit_ball_moments_le_squares hω (latticePt3 z)).2.1,
    hdom (fun q ↦ ‖q.2‖ ^ 2) (fun _ ↦ sq_nonneg _) fun z _ ↦
      (unit_ball_moments_le_squares hω (latticePt3 z)).2.2.1,
    hdom (fun q ↦ ‖q.2‖ ^ 3) (fun _ ↦ by positivity) fun z _ ↦
      (unit_ball_moments_le_squares hω (latticePt3 z)).2.2.2⟩

end Papers.arxiv_2608_10612
