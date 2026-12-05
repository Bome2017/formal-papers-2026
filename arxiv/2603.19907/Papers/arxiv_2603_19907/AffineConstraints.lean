module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Papers.arxiv_2603_19907.Basic
public import Papers.arxiv_2603_19907.VarianceDecomposition

/-!
# Affine Constraint Families, Modified Ray Distances, and Sample Regularity

This module formalizes finite affine constraint families `maxAffineConstraint a b`, the inside and
outside shifted-center index partitions (`insideConstraintSet`, `outsideConstraintSet`), modified
ray distances (`modRayEntryDist`, `modRayExitDist`), the modified estimator representation
(Lemma 3.1), the sample regularity assumption (Assumption 3.2), and the rank-2 constraint
qualification criteria for Section 3.3 of `arXiv:2603.19907v1`.

## Main declarations

- **Affine constraints and index sets**:
  `affineConstraint`, `maxAffineConstraint`, `insideConstraintSet`, `outsideConstraintSet`,
  `modRayEntryDist`, `modRayExitDist`, `rayEntryDist_affineConstraint_of_neg`,
  `rayExitDist_affineConstraint_of_neg`, `rayEntryDist_affineConstraint_of_pos`,
  `rayExitDist_affineConstraint_of_pos`, `rayEntryDist_affineConstraint_eq_rayExitDist_neg`.
- **Modified estimator identity**:
  `max_extendedChiCDF_maxAffine_eq_mod`, `hiSRDEstimator_maxAffine_eq_mod`.
- **Sample regularity and attaining indices**:
  `IsRegularHiSRDPair`, `IsRegularHiSRDSample`, `union_inside_outside_eq_univ_iff`,
  `modEntryIdx`, `modExitIdx`, `modEntryIdx_spec`, `modExitIdx_spec`.
- **Rank-2 constraint qualification**:
  `SatisfiesPullbackR2CQ`, `SatisfiesAmbientR2CQ`.

## Source correspondence

- `\eqref{Eq:neg_gj}`, `\eqref{Eq:rhoModified}`:
  `affineConstraint`, `maxAffineConstraint`, `insideConstraintSet`, `outsideConstraintSet`,
  `modRayEntryDist`, `modRayExitDist`.
- `\label{Eq:phi_u_dis2}` (Lemma 3.1): `hiSRDEstimator_maxAffine_eq_mod`.
- `\label{Ass:sample}`, `\ref{Ass:index}`, `\ref{Ass:inout}`, `\ref{Ass:unique}` (Assumption 3.2):
  `IsRegularHiSRDPair`, `IsRegularHiSRDSample`.
- `\label{Eq:R2CQ}` (Proposition 3.4): `SatisfiesPullbackR2CQ`, `SatisfiesAmbientR2CQ`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

/-! ### 1. Affine Constraint Families, Index Partition, and Modified Ray Distances -/

section AffineConstraints

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single affine constraint `g_j(u, ξ) = a u ξ + b u` parameterized by `u : U`. -/
def affineConstraint (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) (ξ : H) : ℝ :=
  a u ξ + b u

theorem affineConstraint_def (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) (ξ : H) :
    affineConstraint a b u ξ = a u ξ + b u := by rfl

@[simp, grind =] theorem affineConstraint_apply (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) (ξ : H) :
    affineConstraint a b u ξ = a u ξ + b u := by rfl

/-- Each affine constraint `affineConstraint a b u` is convex on `H`. -/
theorem convexOn_affineConstraint (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) :
    ConvexOn ℝ univ (affineConstraint a b u) := by
  refine ⟨convex_univ, fun x _ y _ α β _ _ hαβ ↦ ?_⟩
  simp only [affineConstraint_apply, map_add, map_smul, smul_eq_mul]
  have heq : α * a u x + β * a u y + b u =
      α * (a u x + b u) + β * (a u y + b u) := by
    calc α * a u x + β * a u y + b u
        = α * a u x + β * a u y + (α + β) * b u := by rw [hαβ, one_mul]
      _ = α * (a u x + b u) + β * (a u y + b u) := by ring
  exact heq.le

/-- Each affine constraint `affineConstraint a b u` is continuous on `H`. -/
theorem continuous_affineConstraint (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) :
    Continuous (affineConstraint a b u) :=
  (a u).continuous.add continuous_const

/-- The sublevel set `{ξ | affineConstraint a b u ξ ≤ 0}` is Borel measurable. -/
theorem measurableSet_sublevel_affineConstraint [MeasurableSpace H] [BorelSpace H]
    (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) :
    MeasurableSet {ξ : H | affineConstraint a b u ξ ≤ 0} :=
  (isClosed_le (continuous_affineConstraint a b u) continuous_const).measurableSet

/-- Finite maximum `g(u, ξ) = ⨆ j : Fin M, g_j(u, ξ)` of a family of affine constraints. -/
noncomputable def maxAffineConstraint {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (u : U) (ξ : H) : ℝ :=
  ⨆ j : Fin M, affineConstraint (a j) (b j) u ξ

theorem maxAffineConstraint_def {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (u : U) (ξ : H) :
    maxAffineConstraint a b u ξ = ⨆ j : Fin M, affineConstraint (a j) (b j) u ξ := by rfl

@[simp, grind =] theorem maxAffineConstraint_apply {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (u : U) (ξ : H) :
    maxAffineConstraint a b u ξ = ⨆ j : Fin M, affineConstraint (a j) (b j) u ξ := by rfl

/-- For `1 ≤ M` (`[NeZero M]`), `maxAffineConstraint a b u ξ ≤ c` holds iff every component
constraint satisfies `affineConstraint (a j) (b j) u ξ ≤ c`. -/
theorem maxAffineConstraint_le_iff {M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (u : U) (ξ : H) (c : ℝ) :
    maxAffineConstraint a b u ξ ≤ c ↔ ∀ j : Fin M, affineConstraint (a j) (b j) u ξ ≤ c := by
  rw [maxAffineConstraint_def, ciSup_le_iff (Finite.bddAbove_range _)]

/-- For `[NeZero M]`, `maxAffineConstraint a b u` is convex on `H`. -/
theorem convexOn_maxAffineConstraint {M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (u : U) : ConvexOn ℝ univ (maxAffineConstraint a b u) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  rw [maxAffineConstraint_le_iff]
  intro j
  have hj := (convexOn_affineConstraint (a j) (b j) u).2 (mem_univ x) (mem_univ y) hα hβ hαβ
  have hle1 : affineConstraint (a j) (b j) u x ≤ maxAffineConstraint a b u x := by
    rw [maxAffineConstraint_def]
    exact le_ciSup (f := fun j ↦ affineConstraint (a j) (b j) u x) (Finite.bddAbove_range _) j
  have hle2 : affineConstraint (a j) (b j) u y ≤ maxAffineConstraint a b u y := by
    rw [maxAffineConstraint_def]
    exact le_ciSup (f := fun j ↦ affineConstraint (a j) (b j) u y) (Finite.bddAbove_range _) j
  simp only [smul_eq_mul] at hj ⊢
  nlinarith

/-- For `[NeZero M]`, `maxAffineConstraint a b u` is continuous on `H`. -/
theorem continuous_maxAffineConstraint {M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (u : U) : Continuous (maxAffineConstraint a b u) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont (j : Fin M) := Metric.continuousAt_iff.1
    ((continuous_affineConstraint (a j) (b j) u).continuousAt (x := ξ₀)) ε hε
  choose δ hδ_pos hδ using hcont
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ j₀, hδ_pos j₀, fun {ξ} hdist ↦ ?_⟩
  have hdist_j (j : Fin M) : dist ξ ξ₀ < δ j := hdist.trans_le (hj₀ j (Finset.mem_univ j))
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image Finset.univ
      (fun j ↦ affineConstraint (a j) (b j) u ξ₀) Finset.univ_nonempty
    have hmax₀ : maxAffineConstraint a b u ξ₀ = affineConstraint (a j₁) (b j₁) u ξ₀ := by
      rw [maxAffineConstraint_def]
      exact le_antisymm (ciSup_le fun j ↦ hj₁ j (Finset.mem_univ j))
        (le_ciSup (f := fun j ↦ affineConstraint (a j) (b j) u ξ₀) (Finite.bddAbove_range _) j₁)
    have hle₁ : affineConstraint (a j₁) (b j₁) u ξ ≤ maxAffineConstraint a b u ξ := by
      rw [maxAffineConstraint_def]
      exact le_ciSup (f := fun j ↦ affineConstraint (a j) (b j) u ξ) (Finite.bddAbove_range _) j₁
    have hclose := (abs_lt.1 (Real.dist_eq _ _ ▸ hδ j₁ (hdist_j j₁))).1
    linarith
  · obtain ⟨j₂, -, hj₂⟩ := Finset.exists_max_image Finset.univ
      (fun j ↦ affineConstraint (a j) (b j) u ξ) Finset.univ_nonempty
    have hmax : maxAffineConstraint a b u ξ = affineConstraint (a j₂) (b j₂) u ξ := by
      rw [maxAffineConstraint_def]
      exact le_antisymm (ciSup_le fun j ↦ hj₂ j (Finset.mem_univ j))
        (le_ciSup (f := fun j ↦ affineConstraint (a j) (b j) u ξ) (Finite.bddAbove_range _) j₂)
    have hle₂ : affineConstraint (a j₂) (b j₂) u ξ₀ ≤ maxAffineConstraint a b u ξ₀ := by
      rw [maxAffineConstraint_def]
      exact le_ciSup (f := fun j ↦ affineConstraint (a j) (b j) u ξ₀) (Finite.bddAbove_range _) j₂
    have hclose := (abs_lt.1 (Real.dist_eq _ _ ▸ hδ j₂ (hdist_j j₂))).2
    linarith

/-- For `[NeZero M]`, `{ξ | maxAffineConstraint a b u ξ ≤ 0}` is Borel measurable. -/
theorem measurableSet_sublevel_maxAffineConstraint {M : ℕ} [NeZero M] [MeasurableSpace H]
    [BorelSpace H] (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (u : U) :
    MeasurableSet {ξ : H | maxAffineConstraint a b u ξ ≤ 0} :=
  (isClosed_le (continuous_maxAffineConstraint a b u) continuous_const).measurableSet

/-- Index set `J_i = {j | g_j(u, ξ_bar + z) < 0}` of constraints strictly satisfied at the
shifted center `ξ_bar + z`. -/
def insideConstraintSet {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (u : U) (z : H) : Set (Fin M) :=
  {j | affineConstraint (a j) (b j) u (ξ_bar + z) < 0}

theorem insideConstraintSet_def {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (u : U) (z : H) :
    insideConstraintSet a b ξ_bar u z = {j | affineConstraint (a j) (b j) u (ξ_bar + z) < 0} := by
  rfl

@[simp, grind =] theorem mem_insideConstraintSet_iff {M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {ξ_bar : H} {u : U} {z : H} {j : Fin M} :
    j ∈ insideConstraintSet a b ξ_bar u z ↔ affineConstraint (a j) (b j) u (ξ_bar + z) < 0 :=
  Iff.rfl

/-- Index set `J_o = {j | 0 < g_j(u, ξ_bar + z)}` of constraints strictly violated at the
shifted center `ξ_bar + z`. -/
def outsideConstraintSet {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (u : U) (z : H) : Set (Fin M) :=
  {j | 0 < affineConstraint (a j) (b j) u (ξ_bar + z)}

theorem outsideConstraintSet_def {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (u : U) (z : H) :
    outsideConstraintSet a b ξ_bar u z = {j | 0 < affineConstraint (a j) (b j) u (ξ_bar + z)} := by
  rfl

@[simp, grind =] theorem mem_outsideConstraintSet_iff {M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {ξ_bar : H} {u : U} {z : H} {j : Fin M} :
    j ∈ outsideConstraintSet a b ξ_bar u z ↔ 0 < affineConstraint (a j) (b j) u (ξ_bar + z) :=
  Iff.rfl

/-- Modified entry distance `ρ̃_in(u, v, z) = ⨆ j ∈ J_o, ρ_{j,in}(u, v, z)` in `[0, ∞]`. -/
noncomputable def modRayEntryDist {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) : ℝ≥0∞ :=
  ⨆ j ∈ outsideConstraintSet a b ξ_bar u z,
    rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v z

theorem modRayEntryDist_def {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    modRayEntryDist a b ξ_bar L_K u v z =
      ⨆ j ∈ outsideConstraintSet a b ξ_bar u z,
        rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v z := by rfl

/-- Modified exit distance `ρ̃_out(u, v, z) = ⨅ j ∈ J_i, ρ_{j,out}(u, v, z)` in `[0, ∞]`. -/
noncomputable def modRayExitDist {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) : ℝ≥0∞ :=
  ⨅ j ∈ insideConstraintSet a b ξ_bar u z,
    rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v z

theorem modRayExitDist_def {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H) :
    modRayExitDist a b ξ_bar L_K u v z =
      ⨅ j ∈ insideConstraintSet a b ξ_bar u z,
        rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v z := by rfl

/-- Affine evaluation along ray `ξ₀ + r • w`. -/
theorem affineConstraint_ray_eval (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (u : U) (ξ₀ w : H) (r : ℝ) :
    affineConstraint a b u (ξ₀ + r • w) = affineConstraint a b u ξ₀ + r * a u w := by
  simp only [affineConstraint_apply, map_add, map_smul, smul_eq_mul]; ring

/-- When `g_j(u, ξ_bar + z) < 0`, the single-constraint entry distance is `0`. -/
theorem rayEntryDist_affineConstraint_of_neg {K : ℕ} (a : U → H →L[ℝ] ℝ) (b : U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : affineConstraint a b u (ξ_bar + z) < 0) :
    rayEntryDist (affineConstraint a b) ξ_bar L_K u v z = 0 := by
  rw [rayEntryDist_def]
  refine le_antisymm (sInf_le ⟨ENNReal.zero_ne_top, ?_⟩) zero_le
  simpa using hg₀.le

/-- When `g_j(u, ξ_bar + z) < 0`, the single-constraint exit distance equals
`ENNReal.ofReal (-g_j(u, ξ_bar + z) / a u (L_K v.1))` if `0 < a u (L_K v.1)` and `⊤` otherwise. -/
theorem rayExitDist_affineConstraint_of_neg {K : ℕ} (a : U → H →L[ℝ] ℝ) (b : U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : affineConstraint a b u (ξ_bar + z) < 0) :
    rayExitDist (affineConstraint a b) ξ_bar L_K u v z =
      if 0 < a u (L_K v.1) then
        ENNReal.ofReal (-affineConstraint a b u (ξ_bar + z) / a u (L_K v.1))
      else ⊤ := by
  set g₀ := affineConstraint a b u (ξ_bar + z)
  set s := a u (L_K v.1)
  rw [rayExitDist_def]
  split_ifs with hs
  · set r₀ := -g₀ / s
    have hr₀_pos : 0 < r₀ := div_pos (neg_pos.2 hg₀) hs
    have hset : {r : ℝ≥0∞ | r ≠ ⊤ ∧ affineConstraint a b u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0} =
        Iic (ENNReal.ofReal r₀) := by
      ext r
      simp only [mem_Iic, affineConstraint_ray_eval]
      refine ⟨fun ⟨hr_ne, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
      · have hto : r.toReal ≤ r₀ := by
          rw [le_div_iff₀ hs]; linarith
        exact (ENNReal.le_ofReal_iff_toReal_le hr_ne hr₀_pos.le).2 hto
      · have hr_ne : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        have hto : r.toReal ≤ r₀ := (ENNReal.le_ofReal_iff_toReal_le hr_ne hr₀_pos.le).1 hle
        refine ⟨hr_ne, ?_⟩
        rw [le_div_iff₀ hs] at hto; linarith
    rw [hset]
    exact le_antisymm (sSup_le fun _ h ↦ h) (le_sSup (mem_Iic.2 le_rfl))
  · push Not at hs
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
    have hmem : (n : ℝ≥0∞) ∈
        {t : ℝ≥0∞ | t ≠ ⊤ ∧ affineConstraint a b u (ξ_bar + z + t.toReal • L_K v.1) ≤ 0} := by
      refine ⟨ENNReal.natCast_ne_top n, ?_⟩
      rw [affineConstraint_ray_eval, ENNReal.toReal_natCast]
      have hmul : (n : ℝ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hs
      linarith
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn.le
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
      _ ≤ sSup _ := le_sSup hmem

/-- When `0 < g_j(u, ξ_bar + z)`, the single-constraint entry distance equals
`ENNReal.ofReal (-g_j(u, ξ_bar + z) / a u (L_K v.1))` if `a u (L_K v.1) < 0` and `⊤` otherwise. -/
theorem rayEntryDist_affineConstraint_of_pos {K : ℕ} (a : U → H →L[ℝ] ℝ) (b : U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : 0 < affineConstraint a b u (ξ_bar + z)) :
    rayEntryDist (affineConstraint a b) ξ_bar L_K u v z =
      if a u (L_K v.1) < 0 then
        ENNReal.ofReal (-affineConstraint a b u (ξ_bar + z) / a u (L_K v.1))
      else ⊤ := by
  set g₀ := affineConstraint a b u (ξ_bar + z)
  set s := a u (L_K v.1)
  split_ifs with hs
  · rw [rayEntryDist_def]
    set r₀ := -g₀ / s
    have hr₀_pos : 0 < r₀ := div_pos_of_neg_of_neg (neg_lt_zero.2 hg₀) hs
    have hset : {r : ℝ≥0∞ | r ≠ ⊤ ∧ affineConstraint a b u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0} =
        Ico (ENNReal.ofReal r₀) ⊤ := by
      ext r
      simp only [mem_Ico, lt_top_iff_ne_top, and_comm, affineConstraint_ray_eval]
      refine and_congr_right fun hr_ne ↦ ?_
      rw [ENNReal.ofReal_le_iff_le_toReal hr_ne, div_le_iff_of_neg hs]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine le_antisymm (sInf_le ⟨le_rfl, ENNReal.ofReal_lt_top⟩) (le_sInf fun r hr ↦ hr.1)
  · push Not at hs
    refine rayEntryDist_eq_top_of_pos fun r hr ↦ ?_
    rw [affineConstraint_ray_eval]
    have hmul : 0 ≤ r * s := mul_nonneg hr hs
    linarith

/-- When `0 < g_j(u, ξ_bar + z)`, the single-constraint exit distance equals `⊤` if
`a u (L_K v.1) < 0` and `0` otherwise. -/
theorem rayExitDist_affineConstraint_of_pos {K : ℕ} (a : U → H →L[ℝ] ℝ) (b : U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : 0 < affineConstraint a b u (ξ_bar + z)) :
    rayExitDist (affineConstraint a b) ξ_bar L_K u v z =
      if a u (L_K v.1) < 0 then ⊤ else 0 := by
  set g₀ := affineConstraint a b u (ξ_bar + z)
  set s := a u (L_K v.1)
  split_ifs with hs
  · rw [rayExitDist_def]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (r : ℝ) (-g₀ / s))
    have hn_r : (r : ℝ) < n := (le_max_left _ _).trans_lt hn
    have hn_r₀ : -g₀ / s < n := (le_max_right _ _).trans_lt hn
    have hmem : (n : ℝ≥0∞) ∈
        {t : ℝ≥0∞ | t ≠ ⊤ ∧ affineConstraint a b u (ξ_bar + z + t.toReal • L_K v.1) ≤ 0} := by
      refine ⟨ENNReal.natCast_ne_top n, ?_⟩
      rw [affineConstraint_ray_eval, ENNReal.toReal_natCast]
      rw [div_lt_iff_of_neg hs] at hn_r₀
      linarith
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn_r.le
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
      _ ≤ sSup _ := le_sSup hmem
  · push Not at hs
    refine rayExitDist_eq_zero_of_pos fun r hr ↦ ?_
    rw [affineConstraint_ray_eval]
    have hmul : 0 ≤ r * s := mul_nonneg hr hs
    linarith

/-- For `0 < g_j(u, ξ_bar + z)`, the entry distance for `(a, b)` coincides identically with the
exit distance for the negated affine constraint `(-a, -b)`. -/
theorem rayEntryDist_affineConstraint_eq_rayExitDist_neg {K : ℕ} (a : U → H →L[ℝ] ℝ) (b : U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : 0 < affineConstraint a b u (ξ_bar + z)) :
    rayEntryDist (affineConstraint a b) ξ_bar L_K u v z =
      rayExitDist (affineConstraint (-a) (-b)) ξ_bar L_K u v z := by
  have hneg : affineConstraint (-a) (-b) u (ξ_bar + z) < 0 := by
    simp only [affineConstraint_apply, Pi.neg_apply, neg_apply] at hg₀ ⊢
    linarith
  rw [rayEntryDist_affineConstraint_of_pos a b ξ_bar L_K u v z hg₀,
    rayExitDist_affineConstraint_of_neg (-a) (-b) ξ_bar L_K u v z hneg]
  simp only [affineConstraint_apply, Pi.neg_apply, neg_apply, Left.neg_pos_iff, neg_div_neg_eq]
  split_ifs with hs
  · congr 2; ring
  · rfl

end AffineConstraints

/-! ### 2. Equivalent Modified Representation of `hiSRDEstimator` (Lemma 3.1) -/

section Lemma31

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma mem_raySublevel_affineConstraint_iff_of_neg {K : ℕ} (a : U → H →L[ℝ] ℝ)
    (b : U → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : affineConstraint a b u (ξ_bar + z) < 0) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    affineConstraint a b u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0 ↔
      r ≤ rayExitDist (affineConstraint a b) ξ_bar L_K u v z := by
  rw [rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u v z hg₀, affineConstraint_ray_eval]
  split_ifs with hs
  · have hr₀_nn : 0 ≤ -affineConstraint a b u (ξ_bar + z) / a u (L_K v.1) :=
      div_nonneg (neg_nonneg.2 hg₀.le) hs.le
    rw [ENNReal.le_ofReal_iff_toReal_le hr hr₀_nn, le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  · push Not at hs
    simp only [le_top, iff_true]
    have hmul : r.toReal * a u (L_K v.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hs
    linarith

private lemma mem_raySublevel_affineConstraint_iff_of_pos {K : ℕ} (a : U → H →L[ℝ] ℝ)
    (b : U → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (hg₀ : 0 < affineConstraint a b u (ξ_bar + z)) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    affineConstraint a b u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0 ↔
      rayEntryDist (affineConstraint a b) ξ_bar L_K u v z ≤ r := by
  rw [rayEntryDist_affineConstraint_of_pos a b ξ_bar L_K u v z hg₀, affineConstraint_ray_eval]
  split_ifs with hs
  · rw [ENNReal.ofReal_le_iff_le_toReal hr, div_le_iff_of_neg hs]
    constructor <;> intro h <;> linarith
  · push Not at hs
    simp only [top_le_iff, hr, iff_false]
    have hmul : 0 ≤ r.toReal * a u (L_K v.1) := mul_nonneg ENNReal.toReal_nonneg hs
    linarith

/-- **Single-sample ray CDF difference identity for finite affine families.** When `[NeZero M]`
and no component constraint vanishes at `ξ_bar + z` (`J_i ∪ J_o = univ`), the raw ray CDF
difference for `maxAffineConstraint a b` equals the modified ray CDF difference using
`modRayExitDist` and `modRayEntryDist`. -/
theorem max_extendedChiCDF_maxAffine_eq_mod {K M : ℕ} [NeZero M]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : H)
    (h_ne : ∀ j : Fin M, affineConstraint (a j) (b j) u (ξ_bar + z) ≠ 0) :
    max 0 (extendedChiCDF K (rayExitDist (maxAffineConstraint a b) ξ_bar L_K u v z) -
      extendedChiCDF K (rayEntryDist (maxAffineConstraint a b) ξ_bar L_K u v z)) =
    max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u v z) -
      extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u v z)) := by
  set r_in := modRayEntryDist a b ξ_bar L_K u v z
  set r_out := modRayExitDist a b ξ_bar L_K u v z
  set S : Set ℝ≥0∞ :=
    {r : ℝ≥0∞ | r ≠ ⊤ ∧ maxAffineConstraint a b u (ξ_bar + z + r.toReal • L_K v.1) ≤ 0}
  have hS : S = {r : ℝ≥0∞ | r ≠ ⊤ ∧ r_in ≤ r ∧ r ≤ r_out} := by
    ext r
    simp only [S, maxAffineConstraint_le_iff]
    refine and_congr_right fun hr ↦ ?_
    simp only [r_in, r_out, modRayEntryDist_def, modRayExitDist_def, iSup_le_iff, le_iInf_iff,
      mem_outsideConstraintSet_iff, mem_insideConstraintSet_iff]
    constructor
    · intro hall
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · exact (mem_raySublevel_affineConstraint_iff_of_pos (a j) (b j) ξ_bar L_K u v z hj hr).1
          (hall j)
      · exact (mem_raySublevel_affineConstraint_iff_of_neg (a j) (b j) ξ_bar L_K u v z hj hr).1
          (hall j)
    · rintro ⟨hin, hout⟩ j
      rcases lt_or_gt_of_ne (h_ne j) with hj_neg | hj_pos
      · exact (mem_raySublevel_affineConstraint_iff_of_neg (a j) (b j) ξ_bar L_K u v z hj_neg hr).2
          (hout j hj_neg)
      · exact (mem_raySublevel_affineConstraint_iff_of_pos (a j) (b j) ξ_bar L_K u v z hj_pos hr).2
          (hin j hj_pos)
  rw [rayExitDist_def, rayEntryDist_def]
  change max 0 (extendedChiCDF K (sSup S) - extendedChiCDF K (sInf S)) =
    max 0 (extendedChiCDF K r_out - extendedChiCDF K r_in)
  by_cases hle : r_in ≤ r_out
  · by_cases hrin_top : r_in = ⊤
    · have hS_empty : S = ∅ := by
        rw [hS]; exact eq_empty_of_forall_notMem fun r hr ↦ hr.1 (top_le_iff.1 (hrin_top ▸ hr.2.1))
      have hrout_top : r_out = ⊤ := top_le_iff.1 (hrin_top ▸ hle)
      rw [hS_empty, sSup_empty, bot_eq_zero, sInf_empty, hrin_top, hrout_top, sub_self,
        max_eq_left le_rfl]
      exact max_eq_left (sub_nonpos.2 (monotone_extendedChiCDF K bot_le))
    · have hrin_mem : r_in ∈ S := by rw [hS]; exact ⟨hrin_top, le_rfl, hle⟩
      have hsInf : sInf S = r_in := by
        refine le_antisymm (sInf_le hrin_mem) (le_sInf fun r hr ↦ ?_)
        rw [hS] at hr; exact hr.2.1
      have hsSup : sSup S = r_out := by
        by_cases hrout_top : r_out = ⊤
        · rw [hrout_top]
          refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (max (r : ℝ) r_in.toReal)
          have hn_r : (r : ℝ) < n := (le_max_left _ _).trans_lt hn
          have hn_rin : r_in.toReal < n := (le_max_right _ _).trans_lt hn
          have hmem : (n : ℝ≥0∞) ∈ S := by
            rw [hS, hrout_top]
            refine ⟨ENNReal.natCast_ne_top n, ?_, le_top⟩
            calc r_in = ENNReal.ofReal r_in.toReal := (ENNReal.ofReal_toReal hrin_top).symm
              _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn_rin.le
              _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
          calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
            _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn_r.le
            _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
            _ ≤ sSup S := le_sSup hmem
        · have hrout_mem : r_out ∈ S := by rw [hS]; exact ⟨hrout_top, hle, le_rfl⟩
          refine le_antisymm (sSup_le fun r hr ↦ ?_) (le_sSup hrout_mem)
          rw [hS] at hr; exact hr.2.2
      rw [hsSup, hsInf]
  · push Not at hle
    have hS_empty : S = ∅ := by
      rw [hS]
      exact eq_empty_of_forall_notMem fun r hr ↦ hle.not_ge (hr.2.1.trans hr.2.2)
    rw [hS_empty, sSup_empty, bot_eq_zero, sInf_empty,
      max_eq_left (sub_nonpos.2 (monotone_extendedChiCDF K zero_le)),
      max_eq_left (sub_nonpos.2 (monotone_extendedChiCDF K hle.le))]

/-- **Lemma 3.1 (`\eqref{Eq:phi_u_dis2}`): Modified-distance representation of `hiSRDEstimator`.**
For a finite family of affine constraints (`[NeZero M]`), if no component constraint vanishes at
any shifted sample center `ξ_bar + z i`, then `hiSRDEstimator (maxAffineConstraint a b)` equals
`N⁻¹ * ∑ i, max 0 (extendedChiCDF K (modRayExitDist ...) - extendedChiCDF K (modRayEntryDist ...))`.
-/
theorem hiSRDEstimator_maxAffine_eq_mod {K M : ℕ} [NeZero M]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U)
    (h_ne : ∀ (i : Fin N) (j : Fin M), affineConstraint (a j) (b j) u (ξ_bar + z i) ≠ 0) :
    hiSRDEstimator (maxAffineConstraint a b) ξ_bar L_K N v z u =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u (v i) (z i)) -
          extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u (v i) (z i))) := by
  rw [hiSRDEstimator_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    max_extendedChiCDF_maxAffine_eq_mod a b ξ_bar L_K u (v i) (z i) (h_ne i)

end Lemma31

/-! ### 3. Sample Regularity Assumption (Assumption 3.2) and Attaining Indices -/

section SampleRegularity

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single-sample regularity predicate for a direction-remainder pair `(v₀, z₀)` at `u`:
1. `J_i ∪ J_o = univ` (no constraint vanishes at `ξ_bar + z₀`),
2. `ρ̃_in ≠ ρ̃_out` whenever at least one of `ρ̃_in, ρ̃_out` is finite,
3. uniqueness of the attaining constraint index whenever `0 < ρ̃_in < ⊤` or `ρ̃_out < ⊤`. -/
def IsRegularHiSRDPair {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H) : Prop :=
  (insideConstraintSet a b ξ_bar u z₀ ∪ outsideConstraintSet a b ξ_bar u z₀ = univ) ∧
  ((modRayEntryDist a b ξ_bar L_K u v₀ z₀ < ⊤ ∨ modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤) →
    modRayEntryDist a b ξ_bar L_K u v₀ z₀ ≠ modRayExitDist a b ξ_bar L_K u v₀ z₀) ∧
  ((0 < modRayEntryDist a b ξ_bar L_K u v₀ z₀ ∧ modRayEntryDist a b ξ_bar L_K u v₀ z₀ < ⊤) →
    {j ∈ outsideConstraintSet a b ξ_bar u z₀ |
      modRayEntryDist a b ξ_bar L_K u v₀ z₀ =
        rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}.ncard = 1) ∧
  (modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤ →
    {j ∈ insideConstraintSet a b ξ_bar u z₀ |
      modRayExitDist a b ξ_bar L_K u v₀ z₀ =
        rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}.ncard = 1)

theorem isRegularHiSRDPair_def {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H) :
    IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀ =
      ((insideConstraintSet a b ξ_bar u z₀ ∪ outsideConstraintSet a b ξ_bar u z₀ = univ) ∧
        ((modRayEntryDist a b ξ_bar L_K u v₀ z₀ < ⊤ ∨ modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤) →
          modRayEntryDist a b ξ_bar L_K u v₀ z₀ ≠ modRayExitDist a b ξ_bar L_K u v₀ z₀) ∧
        ((0 < modRayEntryDist a b ξ_bar L_K u v₀ z₀ ∧ modRayEntryDist a b ξ_bar L_K u v₀ z₀ < ⊤) →
          {j ∈ outsideConstraintSet a b ξ_bar u z₀ |
            modRayEntryDist a b ξ_bar L_K u v₀ z₀ =
              rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}.ncard = 1) ∧
        (modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤ →
          {j ∈ insideConstraintSet a b ξ_bar u z₀ |
            modRayExitDist a b ξ_bar L_K u v₀ z₀ =
              rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}.ncard = 1)) := by rfl

@[simp, grind =] theorem isRegularHiSRDPair_iff {K M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {ξ_bar : H} {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {u : U}
    {v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z₀ : H} :
    IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀ ↔
      (insideConstraintSet a b ξ_bar u z₀ ∪ outsideConstraintSet a b ξ_bar u z₀ = univ) ∧
      ((modRayEntryDist a b ξ_bar L_K u v₀ z₀ < ⊤ ∨ modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤) →
        modRayEntryDist a b ξ_bar L_K u v₀ z₀ ≠ modRayExitDist a b ξ_bar L_K u v₀ z₀) ∧
      ((0 < modRayEntryDist a b ξ_bar L_K u v₀ z₀ ∧ modRayEntryDist a b ξ_bar L_K u v₀ z₀ < ⊤) →
        {j ∈ outsideConstraintSet a b ξ_bar u z₀ |
          modRayEntryDist a b ξ_bar L_K u v₀ z₀ =
            rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}.ncard = 1) ∧
      (modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤ →
        {j ∈ insideConstraintSet a b ξ_bar u z₀ |
          modRayExitDist a b ξ_bar L_K u v₀ z₀ =
            rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}.ncard = 1) := Iff.rfl

/-- **Assumption 3.2 (`\label{Ass:sample}`).** Sample-wide regularity requiring
`IsRegularHiSRDPair` for every sample index `i : Fin N`. -/
def IsRegularHiSRDSample {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U) : Prop :=
  ∀ i : Fin N, IsRegularHiSRDPair a b ξ_bar L_K u (v i) (z i)

theorem isRegularHiSRDSample_def {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U) :
    IsRegularHiSRDSample a b ξ_bar L_K N v z u =
      ∀ i : Fin N, IsRegularHiSRDPair a b ξ_bar L_K u (v i) (z i) := by rfl

@[simp, grind =] theorem isRegularHiSRDSample_iff {K M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {ξ_bar : H} {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {N : ℕ}
    {v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : Fin N → H} {u : U} :
    IsRegularHiSRDSample a b ξ_bar L_K N v z u ↔
      ∀ i : Fin N, IsRegularHiSRDPair a b ξ_bar L_K u (v i) (z i) := Iff.rfl

/-- Equivalence between `insideConstraintSet ∪ outsideConstraintSet = univ` and pointwise
nonvanishing `g_j(u, ξ_bar + z₀) ≠ 0`. -/
theorem union_inside_outside_eq_univ_iff {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (ξ_bar : H) (u : U) (z₀ : H) :
    insideConstraintSet a b ξ_bar u z₀ ∪ outsideConstraintSet a b ξ_bar u z₀ = univ ↔
      ∀ j : Fin M, affineConstraint (a j) (b j) u (ξ_bar + z₀) ≠ 0 := by
  rw [eq_univ_iff_forall]
  refine forall_congr' fun j ↦ ?_
  simp only [mem_union, mem_insideConstraintSet_iff, mem_outsideConstraintSet_iff]
  exact ne_iff_lt_or_gt.symm

/-- Canonical active entry constraint index `j₁ ∈ J_o` attaining `modRayEntryDist` when
`0 < modRayEntryDist` (defaulting to `⟨0, NeZero.pos M⟩` otherwise). -/
noncomputable def modEntryIdx {K M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H) : Fin M := by
  classical
  exact if h : ∃ j ∈ outsideConstraintSet a b ξ_bar u z₀,
      rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ =
        modRayEntryDist a b ξ_bar L_K u v₀ z₀ then
    Classical.choose h
  else
    ⟨0, NeZero.pos M⟩

/-- Canonical active exit constraint index `j₂ ∈ J_i` attaining `modRayExitDist` when
`modRayExitDist < ⊤` (defaulting to `⟨0, NeZero.pos M⟩` otherwise). -/
noncomputable def modExitIdx {K M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H) : Fin M := by
  classical
  exact if h : ∃ j ∈ insideConstraintSet a b ξ_bar u z₀,
      rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ =
        modRayExitDist a b ξ_bar L_K u v₀ z₀ then
    Classical.choose h
  else
    ⟨0, NeZero.pos M⟩

/-- Whenever `0 < modRayEntryDist`, `modEntryIdx` lies in `outsideConstraintSet` and attains
`modRayEntryDist`. -/
theorem modEntryIdx_spec {K M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (h_pos : 0 < modRayEntryDist a b ξ_bar L_K u v₀ z₀) :
    modEntryIdx a b ξ_bar L_K u v₀ z₀ ∈ outsideConstraintSet a b ξ_bar u z₀ ∧
      rayEntryDist (affineConstraint (a (modEntryIdx a b ξ_bar L_K u v₀ z₀))
        (b (modEntryIdx a b ξ_bar L_K u v₀ z₀))) ξ_bar L_K u v₀ z₀ =
        modRayEntryDist a b ξ_bar L_K u v₀ z₀ := by
  classical
  have hne : (outsideConstraintSet a b ξ_bar u z₀).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [modRayEntryDist_def, hempty, iSup_emptyset, bot_eq_zero] at h_pos
    exact lt_irrefl 0 h_pos
  have hex : ∃ j ∈ outsideConstraintSet a b ξ_bar u z₀,
      rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ =
        modRayEntryDist a b ξ_bar L_K u v₀ z₀ := by
    obtain ⟨j₀, hj₀_mem, hmax⟩ := Finset.exists_max_image
      (Set.toFinite (outsideConstraintSet a b ξ_bar u z₀)).toFinset
      (fun j ↦ rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀)
      ((Set.Finite.toFinset_nonempty _).2 hne)
    have hj₀ : j₀ ∈ outsideConstraintSet a b ξ_bar u z₀ := (Set.Finite.mem_toFinset _).1 hj₀_mem
    refine ⟨j₀, hj₀, le_antisymm ?_ ?_⟩
    · exact le_iSup₂ (f := fun j (_ : j ∈ outsideConstraintSet a b ξ_bar u z₀) ↦
        rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀) j₀ hj₀
    · rw [modRayEntryDist_def, iSup₂_le_iff]
      intro j hj
      exact hmax j ((Set.Finite.mem_toFinset _).2 hj)
  rw [modEntryIdx]
  split_ifs
  exact Classical.choose_spec hex

/-- Whenever `modRayExitDist < ⊤`, `modExitIdx` lies in `insideConstraintSet` and attains
`modRayExitDist`. -/
theorem modExitIdx_spec {K M : ℕ} [NeZero M] (a : Fin M → U → H →L[ℝ] ℝ)
    (b : Fin M → U → ℝ) (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (h_lt : modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤) :
    modExitIdx a b ξ_bar L_K u v₀ z₀ ∈ insideConstraintSet a b ξ_bar u z₀ ∧
      rayExitDist (affineConstraint (a (modExitIdx a b ξ_bar L_K u v₀ z₀))
        (b (modExitIdx a b ξ_bar L_K u v₀ z₀))) ξ_bar L_K u v₀ z₀ =
        modRayExitDist a b ξ_bar L_K u v₀ z₀ := by
  classical
  have hne : (insideConstraintSet a b ξ_bar u z₀).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [modRayExitDist_def, hempty, iInf_emptyset] at h_lt
    exact lt_irrefl ⊤ h_lt
  have hex : ∃ j ∈ insideConstraintSet a b ξ_bar u z₀,
      rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ =
        modRayExitDist a b ξ_bar L_K u v₀ z₀ := by
    obtain ⟨j₀, hj₀_mem, hmin⟩ := Finset.exists_min_image
      (Set.toFinite (insideConstraintSet a b ξ_bar u z₀)).toFinset
      (fun j ↦ rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀)
      ((Set.Finite.toFinset_nonempty _).2 hne)
    have hj₀ : j₀ ∈ insideConstraintSet a b ξ_bar u z₀ := (Set.Finite.mem_toFinset _).1 hj₀_mem
    refine ⟨j₀, hj₀, le_antisymm ?_ ?_⟩
    · rw [modRayExitDist_def, le_iInf₂_iff]
      intro j hj
      exact hmin j ((Set.Finite.mem_toFinset _).2 hj)
    · exact iInf₂_le (f := fun j (_ : j ∈ insideConstraintSet a b ξ_bar u z₀) ↦
        rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀) j₀ hj₀
  rw [modExitIdx]
  split_ifs
  exact Classical.choose_spec hex

end SampleRegularity

/-! ### 4. Rank-2 Constraint Qualification Predicates -/

section R2CQDefs

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Pullback Rank-2 Constraint Qualification (`\eqref{Eq:R2CQ}` on `ran L_K`).**
Whenever two distinct active constraints `i ≠ j` vanish simultaneously at some `ξ : H`,
their linear functional pullbacks `(a i u).comp L_K` and `(a j u).comp L_K` onto
`EuclideanSpace ℝ (Fin K)` are linearly independent over `ℝ`. -/
def SatisfiesPullbackR2CQ {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) : Prop :=
  ∀ ⦃i j : Fin M⦄, i ≠ j →
    (∃ ξ : H, affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0) →
    LinearIndependent ℝ ![(a i u).comp L_K, (a j u).comp L_K]

theorem satisfiesPullbackR2CQ_def {K M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) :
    SatisfiesPullbackR2CQ a b L_K u =
      ∀ ⦃i j : Fin M⦄, i ≠ j →
        (∃ ξ : H, affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0) →
        LinearIndependent ℝ ![(a i u).comp L_K, (a j u).comp L_K] := by rfl

@[simp, grind =] theorem satisfiesPullbackR2CQ_iff {K M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} {u : U} :
    SatisfiesPullbackR2CQ a b L_K u ↔
      ∀ ⦃i j : Fin M⦄, i ≠ j →
        (∃ ξ : H, affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0) →
        LinearIndependent ℝ ![(a i u).comp L_K, (a j u).comp L_K] := Iff.rfl

/-- **Ambient Rank-2 Constraint Qualification (`\eqref{Eq:R2CQ}` on `H`).**
Whenever two distinct constraints `i ≠ j` vanish simultaneously at some `ξ : H`, their gradients
`a i u` and `a j u` in `H →L[ℝ] ℝ` are linearly independent over `ℝ`. -/
def SatisfiesAmbientR2CQ {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (u : U) : Prop :=
  ∀ ⦃i j : Fin M⦄, i ≠ j →
    (∃ ξ : H, affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0) →
    LinearIndependent ℝ ![a i u, a j u]

theorem satisfiesAmbientR2CQ_def {M : ℕ} (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (u : U) :
    SatisfiesAmbientR2CQ a b u =
      ∀ ⦃i j : Fin M⦄, i ≠ j →
        (∃ ξ : H, affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0) →
        LinearIndependent ℝ ![a i u, a j u] := by rfl

@[simp, grind =] theorem satisfiesAmbientR2CQ_iff {M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {u : U} :
    SatisfiesAmbientR2CQ a b u ↔
      ∀ ⦃i j : Fin M⦄, i ≠ j →
        (∃ ξ : H, affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0) →
        LinearIndependent ℝ ![a i u, a j u] := Iff.rfl

/-- `SatisfiesAmbientR2CQ` implies `SatisfiesPullbackR2CQ` whenever `L_K` has dense range. -/
theorem SatisfiesAmbientR2CQ.pullback_of_denseRange {K M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {u : U} (h_amb : SatisfiesAmbientR2CQ a b u)
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} (h_dense : DenseRange L_K) :
    SatisfiesPullbackR2CQ a b L_K u := by
  intro i j hij h_inter
  have hli := h_amb hij h_inter
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have h_eq : c 0 • a i u + c 1 • a j u = 0 := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have hfun : (c 0 • a i u + c 1 • a j u) ∘ L_K = fun _ ↦ (0 : ℝ) := by
      ext x
      have hx := DFunLike.congr_fun hc x
      simpa [Fin.sum_univ_two] using hx
    have hmem : ξ ∈ closure (range L_K) := h_dense ξ
    have hclosed : IsClosed {y : H | (c 0 • a i u + c 1 • a j u) y = 0} :=
      isClosed_eq (c 0 • a i u + c 1 • a j u).continuous continuous_const
    exact hclosed.closure_subset_iff.2 (range_subset_iff.2 fun x ↦ congrFun hfun x) hmem
  refine hli c ?_
  simpa [Fin.sum_univ_two] using h_eq

/-- `SatisfiesAmbientR2CQ` implies `SatisfiesPullbackR2CQ` whenever `L_K` is surjective. -/
theorem SatisfiesAmbientR2CQ.pullback_of_surjective {K M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {u : U} (h_amb : SatisfiesAmbientR2CQ a b u)
    {L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H} (h_surj : Function.Surjective L_K) :
    SatisfiesPullbackR2CQ a b L_K u :=
  h_amb.pullback_of_denseRange h_surj.denseRange

end R2CQDefs

end Papers.arxiv_2603_19907
