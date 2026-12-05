module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.FirstOrder.DifferenceOfConvex
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Problem Description and Standing Assumptions for Markovian Mirror Descent

This module formalizes the stochastic mirror descent problem formulation, primal/dual norm
geometry on `EuclideanSpace ℝ (Fin n)`, Bregman divergence, constrained convex subdifferentials,
iterate updates, weighted ergodic averages, and standing assumptions under standard Lean axioms.

## Source correspondence

- Equation, lines 148–150: `mmdStepObj`, `mmdStep`, `mmdIterates`
- Equation, lines 153–156: `bregmanDivergence`, `TauCeti.IsStronglyConvexWrt`,
  `IsMirrorDescentRegular.bregmanDivergence_ge`
- Equation, lines 170–172: `stationaryObj`, `stationarySubgrad`,
  `subdifferentialOn`, `IsMirrorDescentRegular.stationaryObj_sub_ge`
- Equation, lines 196–198: `IsPoissonRegular`
- Equation, lines 235–237: `IsMirrorDescentRegular.first_order_optimality`
- Equation, lines 240–244: `IsMirrorDescentRegular.p_mmdStep_sub_le`
- Assumption 3.1 (lines 157–158): `IsUniqueStationary`
- Assumption 3.2 (lines 160–178): `IsMirrorDescentRegular`
- Assumption 3.3 (lines 182–190): `IsSubgradDecomposableBounded`
- Assumption 3.4 (lines 194–205): `IsPoissonRegular`
- Assumption 3.5 (lines 210–218): `HasCrossMomentBoundsAt`, `HasCrossMomentBounds`
- Theorem 4.1 average iterate (line 226): `ergodicAvgIterate`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace Gradient BigOperators ENNReal Topology

namespace Papers.arxiv_2610_34433

/-! ### Primal and dual norms on finite-dimensional Euclidean space -/

/-- A seminorm on `EuclideanSpace ℝ (Fin n)` is a genuine norm when only zero has zero value. -/
@[expose] def IsNormSeminorm {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃x⦄, p x = 0 → x = 0

/-- Unapplied definitional equality for `IsNormSeminorm`. -/
theorem isNormSeminorm_def {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    IsNormSeminorm p = ∀ ⦃x⦄, p x = 0 → x = 0 := rfl

/-- Characterization of `IsNormSeminorm`. -/
@[simp]
theorem isNormSeminorm_iff {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    IsNormSeminorm p ↔ ∀ ⦃x⦄, p x = 0 → x = 0 := Iff.rfl

/-- Under `IsNormSeminorm`, `p x = 0` holds if and only if `x = 0`. -/
theorem IsNormSeminorm.eq_zero_iff {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) {x : EuclideanSpace ℝ (Fin n)} :
    p x = 0 ↔ x = 0 :=
  ⟨fun h ↦ hp h, fun h ↦ by simp [h]⟩

/-- Under `IsNormSeminorm`, nonzero vectors have strictly positive norm. -/
theorem IsNormSeminorm.pos_of_ne_zero {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < p x :=
  lt_of_le_of_ne (apply_nonneg p x) (Ne.symm (mt (fun h ↦ hp h) hx))

/-- Every real seminorm on `EuclideanSpace ℝ (Fin n)` is bounded above by a positive multiple of
the Euclidean norm. -/
theorem exists_seminorm_le_mul_norm {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ C > 0, ∀ x, p x ≤ C * ‖x‖ := by
  refine ⟨1 + ∑ i : Fin n, p (EuclideanSpace.single i 1), ?_, ?_⟩
  · have hsum : 0 ≤ ∑ i : Fin n, p (EuclideanSpace.single i 1) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg p _
    linarith
  · intro x
    have hx : x = ∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
    have hsum_le :
        ∀ s : Finset (Fin n),
          p (∑ i ∈ s, x.ofLp i • EuclideanSpace.single i (1 : ℝ)) ≤
            ∑ i ∈ s, p (x.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
    calc
      p x = p (∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by rw [← hx]
      _ ≤ ∑ i : Fin n, p (x.ofLp i • EuclideanSpace.single i (1 : ℝ)) := hsum_le Finset.univ
      _ = ∑ i : Fin n, |x.ofLp i| * p (EuclideanSpace.single i (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, ‖x‖ * p (EuclideanSpace.single i (1 : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (apply_nonneg p _)
      _ = (∑ i : Fin n, p (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]
      _ ≤ (1 + ∑ i : Fin n, p (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ := by
        have hnorm : 0 ≤ ‖x‖ := norm_nonneg x
        nlinarith

/-- Every real seminorm on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_seminorm {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    Continuous p := by
  obtain ⟨C, hC, hbound⟩ := exists_seminorm_le_mul_norm p
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc
    |p x - p y| = ‖p x - p y‖ := (Real.norm_eq_abs _).symm
    _ ≤ p (x - y) := Seminorm.norm_sub_map_le_sub p x y
    _ ≤ C * ‖x - y‖ := hbound (x - y)

/-- A norm seminorm on `EuclideanSpace ℝ (Fin n)` dominates a positive multiple of the Euclidean
norm. -/
theorem exists_pos_le_seminorm_of_isNormSeminorm {n : ℕ}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : IsNormSeminorm p) :
    ∃ c > 0, ∀ x, c * ‖x‖ ≤ p x := by
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exfalso
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      rw [hemp] at hmem
      exact hmem
  · obtain ⟨u, hu_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hne
        (continuous_seminorm p).continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem
    have hu_ne : u ≠ 0 := by
      intro h0
      simp [h0] at hu_norm
    refine ⟨p u, hp.pos_of_ne_zero hu_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hle : p u ≤ p (‖x‖⁻¹ • x) := hu_min hmem
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)] at hle
      rw [mul_comm]
      exact (le_inv_mul_iff₀ hx_pos).mp hle

/-- The dual norm associated with a seminorm `p` on `EuclideanSpace ℝ (Fin n)`, defined as
`sup_{p z ≤ 1} ⟪y, z⟫_ℝ`. -/
@[expose] noncomputable def dualNorm {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun z ↦ ⟪y, z⟫_ℝ) '' {z | p z ≤ 1})

/-- Definitional formula for `dualNorm`. -/
theorem dualNorm_def {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    dualNorm p y = sSup ((fun z ↦ ⟪y, z⟫_ℝ) '' {z | p z ≤ 1}) := rfl

/-- The dual norm of the zero vector vanishes. -/
@[simp]
theorem dualNorm_zero {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    dualNorm p 0 = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ {z | p z ≤ 1} := by simp
  have himg : ((fun z ↦ ⟪(0 : EuclideanSpace ℝ (Fin n)), z⟫_ℝ) '' {z | p z ≤ 1}) = {0} := by
    ext r
    constructor
    · rintro ⟨z, -, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, h0, by simp⟩
  rw [dualNorm_def, himg, csSup_singleton]

/-- The dual norm is nonnegative everywhere. -/
theorem dualNorm_nonneg {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dualNorm p y := by
  classical
  rw [dualNorm_def]
  by_cases hbdd : BddAbove ((fun z ↦ ⟪y, z⟫_ℝ) '' {z | p z ≤ 1})
  · exact le_csSup hbdd ⟨0, by simp, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- When `p` is a norm seminorm, the dual-norm supremum set is bounded above. -/
theorem bddAbove_dualNorm_image {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) (y : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun z ↦ ⟪y, z⟫_ℝ) '' {z | p z ≤ 1}) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_seminorm_of_isNormSeminorm hp
  refine ⟨‖y‖ / c, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hznorm : ‖z‖ ≤ 1 / c := by
    rw [le_div_iff₀ hc]
    linarith [hle z, Set.mem_ofPred.mp hz]
  calc
    ⟪y, z⟫_ℝ ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
    _ ≤ ‖y‖ * (1 / c) := mul_le_mul_of_nonneg_left hznorm (norm_nonneg y)
    _ = ‖y‖ / c := by ring

/-- Generalized Cauchy–Schwarz / Fenchel–Young pairing inequality for `dualNorm` and `p`. -/
theorem inner_le_dualNorm_mul {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) (y z : EuclideanSpace ℝ (Fin n)) :
    ⟪y, z⟫_ℝ ≤ dualNorm p y * p z := by
  by_cases hz : p z = 0
  · rw [hp hz]
    simp
  · have hpz : 0 < p z := lt_of_le_of_ne (apply_nonneg p z) (Ne.symm hz)
    have hmem : (p z)⁻¹ • z ∈ {w | p w ≤ 1} := by
      simp [map_smul_eq_mul, inv_mul_cancel₀ hpz.ne']
    have hsup : ⟪y, (p z)⁻¹ • z⟫_ℝ ≤ dualNorm p y :=
      le_csSup (bddAbove_dualNorm_image hp y) ⟨(p z)⁻¹ • z, hmem, rfl⟩
    rw [real_inner_smul_right] at hsup
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hpz).mp hsup

/-- Two-sided pairing bound `|⟪y, z⟫_ℝ| ≤ dualNorm p y * p z`. -/
theorem abs_inner_le_dualNorm_mul {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) (y z : EuclideanSpace ℝ (Fin n)) :
    |⟪y, z⟫_ℝ| ≤ dualNorm p y * p z := by
  refine abs_le.mpr ⟨?_, inner_le_dualNorm_mul hp y z⟩
  have hneg := inner_le_dualNorm_mul hp y (-z)
  rw [inner_neg_right, map_neg_eq_map] at hneg
  linarith

/-- Symmetry of `dualNorm` under negation. -/
@[simp]
theorem dualNorm_neg {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    dualNorm p (-y) = dualNorm p y := by
  rw [dualNorm_def, dualNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-z, ?_, ?_⟩
    · simpa [map_neg_eq_map] using hz
    · simp
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-z, ?_, ?_⟩
    · simpa [map_neg_eq_map] using hz
    · simp

/-- Subadditivity of `dualNorm`. -/
theorem dualNorm_add_le {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    dualNorm p (y₁ + y₂) ≤ dualNorm p y₁ + dualNorm p y₂ := by
  rw [dualNorm_def]
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  have h1 := inner_le_dualNorm_mul hp y₁ z
  have h2 := inner_le_dualNorm_mul hp y₂ z
  have h1' : dualNorm p y₁ * p z ≤ dualNorm p y₁ :=
    mul_le_of_le_one_right (dualNorm_nonneg p y₁) hz
  have h2' : dualNorm p y₂ * p z ≤ dualNorm p y₂ :=
    mul_le_of_le_one_right (dualNorm_nonneg p y₂) hz
  rw [inner_add_left]
  linarith

/-- Absolute homogeneity of `dualNorm`. -/
theorem dualNorm_smul {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    dualNorm p (a • y) = |a| * dualNorm p y := by
  have hle_pos : ∀ {b : ℝ}, 0 < b → ∀ w, dualNorm p (b • w) ≤ b * dualNorm p w := by
    intro b hb w
    rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [real_inner_smul_left]
    have h1 := inner_le_dualNorm_mul hp w z
    have h2 : dualNorm p w * p z ≤ dualNorm p w :=
      mul_le_of_le_one_right (dualNorm_nonneg p w) hz
    nlinarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hpos : 0 < -a := neg_pos.mpr ha
    have h1 := hle_pos hpos y
    have h2 := hle_pos (inv_pos.mpr hpos) ((-a) • y)
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2
    have heq : dualNorm p ((-a) • y) = (-a) * dualNorm p y := by
      refine le_antisymm h1 ?_
      exact (le_inv_mul_iff₀ hpos).mp h2
    rw [abs_of_neg ha, ← heq, neg_smul, dualNorm_neg]
  · simp
  · have h1 := hle_pos ha y
    have h2 := hle_pos (inv_pos.mpr ha) (a • y)
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h2
    rw [abs_of_pos ha]
    exact le_antisymm h1 ((le_inv_mul_iff₀ ha).mp h2)

/-- Norm equivalence bounds between `dualNorm p` and the Euclidean norm. -/
theorem exists_dualNorm_bounds {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) :
    ∃ c > 0, ∃ C > 0, ∀ y, c * ‖y‖ ≤ dualNorm p y ∧ dualNorm p y ≤ C * ‖y‖ := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_le_seminorm_of_isNormSeminorm hp
  obtain ⟨C₁, hC₁, hhigh⟩ := exists_seminorm_le_mul_norm p
  refine ⟨C₁⁻¹, inv_pos.mpr hC₁, c₁⁻¹, inv_pos.mpr hc₁, fun y ↦ ⟨?_, ?_⟩⟩
  · by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hpos : 0 < C₁ * ‖y‖ := mul_pos hC₁ hy_pos
      let z := (C₁ * ‖y‖)⁻¹ • y
      have hz_mem : z ∈ {w | p w ≤ 1} := by
        change p z ≤ 1
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        exact (inv_mul_le_iff₀ hpos).mpr (by simpa [mul_one] using hhigh y)
      have hsup : ⟪y, z⟫_ℝ ≤ dualNorm p y :=
        le_csSup (bddAbove_dualNorm_image hp y) ⟨z, hz_mem, rfl⟩
      have hinner : ⟪y, z⟫_ℝ = C₁⁻¹ * ‖y‖ := by
        simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hC₁.ne', hy_pos.ne']
      linarith
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hznorm : ‖z‖ ≤ c₁⁻¹ := by
      have h1 : c₁ * ‖z‖ ≤ 1 := (hlow z).trans hz
      have h2 : ‖z‖ ≤ c₁⁻¹ * 1 := (le_inv_mul_iff₀ hc₁).mpr h1
      rwa [mul_one] at h2
    calc
      ⟪y, z⟫_ℝ ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
      _ ≤ ‖y‖ * c₁⁻¹ := mul_le_mul_of_nonneg_left hznorm (norm_nonneg y)
      _ = c₁⁻¹ * ‖y‖ := mul_comm _ _

/-- Definiteness of `dualNorm p` when `p` is a norm seminorm. -/
theorem dualNorm_eq_zero_iff {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) {y : EuclideanSpace ℝ (Fin n)} :
    dualNorm p y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨c, hc, _, _, hbounds⟩ := exists_dualNorm_bounds hp
  have hle : c * ‖y‖ ≤ 0 := by linarith [(hbounds y).1]
  have hnorm0 : ‖y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
  exact norm_le_zero_iff.mp hnorm0

/-- Continuity of `dualNorm p` when `p` is a norm seminorm. -/
theorem continuous_dualNorm {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : IsNormSeminorm p) :
    Continuous (dualNorm p) := by
  obtain ⟨_, _, C, hC, hbounds⟩ := exists_dualNorm_bounds hp
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun y₁ y₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : dualNorm p y₁ - dualNorm p y₂ ≤ dualNorm p (y₁ - y₂) := by
    have := dualNorm_add_le hp (y₁ - y₂) y₂
    rw [sub_add_cancel] at this
    linarith
  have h2 : dualNorm p y₂ - dualNorm p y₁ ≤ dualNorm p (y₁ - y₂) := by
    have := dualNorm_add_le hp (y₂ - y₁) y₁
    rw [sub_add_cancel] at this
    have hsymm : dualNorm p (y₂ - y₁) = dualNorm p (y₁ - y₂) := by
      rw [← neg_sub y₁ y₂, dualNorm_neg]
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hbounds (y₁ - y₂)).2

/-! ### Stationary objective, stationary subgradient, and constrained subdifferential -/

/-- Stationary objective `f̄(θ) = ∫ x, f θ x ∂π`. -/
@[expose] noncomputable def stationaryObj {n : ℕ} {X : Type*} [MeasurableSpace X]
    (π : Measure X) (f : EuclideanSpace ℝ (Fin n) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, f θ x ∂π

/-- Unapplied definitional equality for `stationaryObj`. -/
theorem stationaryObj_def {n : ℕ} {X : Type*} [MeasurableSpace X] (π : Measure X)
    (f : EuclideanSpace ℝ (Fin n) → X → ℝ) :
    stationaryObj π f = fun θ ↦ ∫ x, f θ x ∂π := rfl

/-- Pointwise evaluation of `stationaryObj`. -/
@[simp]
theorem stationaryObj_apply {n : ℕ} {X : Type*} [MeasurableSpace X] (π : Measure X)
    (f : EuclideanSpace ℝ (Fin n) → X → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    stationaryObj π f θ = ∫ x, f θ x ∂π := rfl

/-- Stationary stochastic subgradient expectation `ḡ(θ) = ∫ x, g θ x ∂π`. -/
@[expose] noncomputable def stationarySubgrad {n : ℕ} {X : Type*} [MeasurableSpace X]
    (π : Measure X) (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ x, g θ x ∂π

/-- Unapplied definitional equality for `stationarySubgrad`. -/
theorem stationarySubgrad_def {n : ℕ} {X : Type*} [MeasurableSpace X] (π : Measure X)
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)) :
    stationarySubgrad π g = fun θ ↦ ∫ x, g θ x ∂π := rfl

/-- Pointwise evaluation of `stationarySubgrad`. -/
@[simp]
theorem stationarySubgrad_apply {n : ℕ} {X : Type*} [MeasurableSpace X] (π : Measure X)
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) :
    stationarySubgrad π g θ = ∫ x, g θ x ∂π := rfl

/-- Extended-real extension of `φ` equal to `(φ θ : EReal)` on `Θ` and `⊤` outside `Θ`. -/
@[expose] noncomputable def indicatorEReal {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : EReal :=
  by classical exact if θ ∈ Θ then (φ θ : EReal) else ⊤

/-- Unapplied definitional equality for `indicatorEReal`. -/
theorem indicatorEReal_def {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    indicatorEReal Θ φ =
      fun θ ↦ by classical exact if θ ∈ Θ then (φ θ : EReal) else ⊤ := rfl

/-- Pointwise evaluation of `indicatorEReal`. -/
@[simp]
theorem indicatorEReal_apply {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    indicatorEReal Θ φ θ =
      by classical exact if θ ∈ Θ then (φ θ : EReal) else ⊤ := rfl

/-- Constrained convex subdifferential of `φ` over `Θ` at `θ`, defined via
`TauCeti.subdifferential` applied to `indicatorEReal Θ φ` under the Euclidean inner-product
pairing. -/
@[expose] noncomputable def subdifferentialOn {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (indicatorEReal Θ φ) θ

/-- Unapplied definitional equality for `subdifferentialOn`. -/
theorem subdifferentialOn_def {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    subdifferentialOn Θ φ = fun θ ↦
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (indicatorEReal Θ φ) θ := rfl

/-- Pointwise evaluation of `subdifferentialOn`. -/
theorem subdifferentialOn_apply {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    subdifferentialOn Θ φ θ =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (indicatorEReal Θ φ) θ := rfl

/-- Characterization of constrained subgradients at `θ ∈ Θ`. -/
@[simp]
theorem mem_subdifferentialOn_iff {n : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ subdifferentialOn Θ φ θ ↔ ∀ θ' ∈ Θ, φ θ + ⟪v, θ' - θ⟫_ℝ ≤ φ θ' := by
  classical
  rw [subdifferentialOn_apply, indicatorEReal_def]
  have hmem :
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ if z ∈ Θ then (φ z : EReal) else ⊤) θ ↔
        ∀ θ' ∈ Θ, φ θ + ((innerₗ (EuclideanSpace ℝ (Fin n))) (θ' - θ)) v ≤ φ θ' :=
    TauCeti.mem_subdifferential_ite_iff (B := innerₗ (EuclideanSpace ℝ (Fin n))) hθ
  convert hmem using 1
  refine forall₂_congr fun θ' _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-! ### Mirror descent step, trajectory iterates, and weighted ergodic average -/

/-- Single-step mirror descent objective
`θ ↦ ⟪gVec, θ⟫_ℝ + (1 / ε) * bregmanDivergence h θ θCurr`. -/
@[expose] noncomputable def mmdStepObj {n : ℕ} (gVec : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (θCurr θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gVec, θ⟫_ℝ + (1 / ε) * bregmanDivergence h θ θCurr

/-- Unapplied definitional equality for `mmdStepObj`. -/
theorem mmdStepObj_def {n : ℕ} (gVec : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (θCurr : EuclideanSpace ℝ (Fin n)) :
    mmdStepObj gVec h ε θCurr =
      fun θ ↦ ⟪gVec, θ⟫_ℝ + (1 / ε) * bregmanDivergence h θ θCurr := rfl

/-- Pointwise evaluation of `mmdStepObj`. -/
@[simp]
theorem mmdStepObj_apply {n : ℕ} (gVec : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (θCurr θ : EuclideanSpace ℝ (Fin n)) :
    mmdStepObj gVec h ε θCurr θ = ⟪gVec, θ⟫_ℝ + (1 / ε) * bregmanDivergence h θ θCurr := rfl

/-- Mirror descent proximal step selecting a minimizer of `mmdStepObj gVec h ε θCurr` over `Θ`
when one exists, and returning `θCurr` otherwise. -/
@[expose] noncomputable def mmdStep {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (gVec : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (θCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  by
    classical
    exact if hex : ∃ θ ∈ Θ, IsMinOn (mmdStepObj gVec h ε θCurr) Θ θ then hex.choose else θCurr

/-- Unapplied definitional equality for `mmdStep`. -/
theorem mmdStep_def {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (gVec : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    mmdStep Θ gVec h ε = fun θCurr ↦ by
      classical
      exact if hex : ∃ θ ∈ Θ, IsMinOn (mmdStepObj gVec h ε θCurr) Θ θ then
        hex.choose else θCurr := rfl

/-- Pointwise definitional formula for `mmdStep`. -/
theorem mmdStep_apply {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (gVec : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (θCurr : EuclideanSpace ℝ (Fin n)) :
    mmdStep Θ gVec h ε θCurr = by
      classical
      exact if hex : ∃ θ ∈ Θ, IsMinOn (mmdStepObj gVec h ε θCurr) Θ θ then
        hex.choose else θCurr := rfl

/-- Markovian mirror descent iterate sequence along a sample path `ω : ℕ → X`. -/
@[expose] noncomputable def mmdIterates {n : ℕ} {X : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (ω : ℕ → X) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => θ₀
  | t + 1 => mmdStep Θ (g (mmdIterates Θ g h ε θ₀ ω t) (ω t)) h (ε t)
      (mmdIterates Θ g h ε θ₀ ω t)

/-- Initial value of `mmdIterates`. -/
@[simp]
theorem mmdIterates_zero {n : ℕ} {X : Type*} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (ω : ℕ → X) :
    mmdIterates Θ g h ε θ₀ ω 0 = θ₀ := rfl

/-- One-step recursion for `mmdIterates`. -/
@[simp]
theorem mmdIterates_succ {n : ℕ} {X : Type*} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (ω : ℕ → X) (t : ℕ) :
    mmdIterates Θ g h ε θ₀ ω (t + 1) =
      mmdStep Θ (g (mmdIterates Θ g h ε θ₀ ω t) (ω t)) h (ε t)
        (mmdIterates Θ g h ε θ₀ ω t) := rfl

/-- Finite-prefix representation of `mmdIterates` depending only on the first `t` sample states
`Fin t → X`. -/
@[expose] noncomputable def mmdPrefixIterates {n : ℕ} {X : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    (t : ℕ) → (Fin t → X) → EuclideanSpace ℝ (Fin n)
  | 0, _ => θ₀
  | t + 1, w =>
    let θCurr := mmdPrefixIterates Θ g h ε θ₀ t (fun i : Fin t ↦ w i.castSucc)
    mmdStep Θ (g θCurr (w (Fin.last t))) h (ε t) θCurr

/-- Initial value of `mmdPrefixIterates`. -/
@[simp]
theorem mmdPrefixIterates_zero {n : ℕ} {X : Type*} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (w : Fin 0 → X) :
    mmdPrefixIterates Θ g h ε θ₀ 0 w = θ₀ := rfl

/-- One-step recursion for `mmdPrefixIterates`. -/
@[simp]
theorem mmdPrefixIterates_succ {n : ℕ} {X : Type*} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (t : ℕ) (w : Fin (t + 1) → X) :
    mmdPrefixIterates Θ g h ε θ₀ (t + 1) w =
      let θCurr := mmdPrefixIterates Θ g h ε θ₀ t (fun i : Fin t ↦ w i.castSucc)
      mmdStep Θ (g θCurr (w (Fin.last t))) h (ε t) θCurr := rfl

/-- The `t`-th mirror descent iterate depends only on `(ω 0, …, ω (t - 1))`. -/
theorem mmdIterates_eq_mmdPrefixIterates {n : ℕ} {X : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (ω : ℕ → X) (t : ℕ) :
    mmdIterates Θ g h ε θ₀ ω t = mmdPrefixIterates Θ g h ε θ₀ t (fun i : Fin t ↦ ω i.1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mmdIterates_succ, mmdPrefixIterates_succ, Fin.val_castSucc, Fin.val_last, ih]

/-- Step-size-weighted ergodic average iterate `(∑_{t=0}^T ε_t)⁻¹ • ∑_{t=0}^T ε_t • θ_t`. -/
@[expose] noncomputable def ergodicAvgIterate {n : ℕ} {X : Type*}
    (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : ℕ → X) : EuclideanSpace ℝ (Fin n) :=
  (∑ t ∈ Finset.range (T + 1), ε t)⁻¹ •
    ∑ t ∈ Finset.range (T + 1), ε t • mmdIterates Θ g h ε θ₀ ω t

/-- Unapplied definitional equality for `ergodicAvgIterate`. -/
theorem ergodicAvgIterate_def {n : ℕ} {X : Type*} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    ergodicAvgIterate Θ g h ε θ₀ T = fun ω ↦
      (∑ t ∈ Finset.range (T + 1), ε t)⁻¹ •
        ∑ t ∈ Finset.range (T + 1), ε t • mmdIterates Θ g h ε θ₀ ω t := rfl

/-- Pointwise evaluation of `ergodicAvgIterate`. -/
@[simp]
theorem ergodicAvgIterate_apply {n : ℕ} {X : Type*} (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : ℕ → X) :
    ergodicAvgIterate Θ g h ε θ₀ T ω =
      (∑ t ∈ Finset.range (T + 1), ε t)⁻¹ •
        ∑ t ∈ Finset.range (T + 1), ε t • mmdIterates Θ g h ε θ₀ ω t := rfl

/-- When all step sizes are positive and all iterates lie in a convex set `Θ`, the weighted
average iterate also belongs to `Θ`. -/
theorem ergodicAvgIterate_mem_of_convex {n : ℕ} {X : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℕ → ℝ} {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hΘ : Convex ℝ Θ) (hε : ∀ t, 0 < ε t) {T : ℕ} {ω : ℕ → X}
    (hmem : ∀ t, mmdIterates Θ g h ε θ₀ ω t ∈ Θ) :
    ergodicAvgIterate Θ g h ε θ₀ T ω ∈ Θ := by
  let S : ℝ := ∑ t ∈ Finset.range (T + 1), ε t
  have hS : 0 < S := Finset.sum_pos (fun t _ ↦ hε t) Finset.nonempty_range_add_one
  rw [ergodicAvgIterate_apply, Finset.smul_sum]
  have hweights : ∑ t ∈ Finset.range (T + 1), S⁻¹ * ε t = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  convert hΘ.sum_mem (t := Finset.range (T + 1))
    (w := fun t ↦ S⁻¹ * ε t) (z := fun t ↦ mmdIterates Θ g h ε θ₀ ω t)
    (fun t _ ↦ mul_nonneg (inv_nonneg.mpr hS.le) (hε t).le) hweights (fun t _ ↦ hmem t) using 2
  ext t
  rw [smul_smul]

/-! ### Standing assumptions and structural consequences -/

/-- Existence and uniqueness of the stationary probability measure `π` of a Markov transition
kernel `κ`. -/
structure IsUniqueStationary {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) (π : Measure X) : Prop where
  isProb : IsProbabilityMeasure π
  invariant : κ.Invariant π
  unique : ∀ ⦃μ : Measure X⦄, IsProbabilityMeasure μ → κ.Invariant μ → μ = π

/-- Mirror descent regularity conditions on the constraint set `Θ`, iterate domain `θTilde`,
primal norm `p`, objective `f`, stochastic subgradient `g`, prox-function `h`, stationary measure
`π`, parameters `μ, R, RStar, M`, initial iterate `θ₀`, and minimizer `θStar`. -/
structure IsMirrorDescentRegular {n : ℕ} {X : Type*} [MeasurableSpace X]
    (Θ θTilde : Set (EuclideanSpace ℝ (Fin n)))
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → X → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (π : Measure X) (μ R RStar M : ℝ)
    (θ₀ θStar : EuclideanSpace ℝ (Fin n)) : Prop where
  convex_Θ : Convex ℝ Θ
  compact_Θ : IsCompact Θ
  norm_p : IsNormSeminorm p
  pos_R : 0 < R
  pos_RStar : 0 < RStar
  diam_primal : ∀ ⦃θ₁⦄, θ₁ ∈ Θ → ∀ ⦃θ₂⦄, θ₂ ∈ Θ → p (θ₂ - θ₁) ≤ R
  diam_dual : ∀ ⦃θ₁⦄, θ₁ ∈ Θ → ∀ ⦃θ₂⦄, θ₂ ∈ Θ → dualNorm p (θ₂ - θ₁) ≤ RStar
  measurable_f : Measurable (Function.uncurry f)
  measurable_g : Measurable (Function.uncurry g)
  pos_μ : 0 < μ
  strongConvex_h : TauCeti.IsStronglyConvexWrt Θ p μ h
  relint_subset : intrinsicInterior ℝ Θ ⊆ θTilde
  θTilde_subset : θTilde ⊆ Θ
  diffAt_h : ∀ ⦃θ⦄, θ ∈ θTilde → DifferentiableAt ℝ h θ
  integrable_f : ∀ ⦃θ⦄, θ ∈ Θ → Integrable (f θ) π
  integrable_g : ∀ ⦃θ⦄, θ ∈ θTilde → Integrable (g θ) π
  convex_fBar : ConvexOn ℝ Θ (stationaryObj π f)
  subgrad_gBar : ∀ ⦃θ⦄, θ ∈ θTilde →
    stationarySubgrad π g θ ∈ subdifferentialOn Θ (stationaryObj π f) θ
  θStar_mem : θStar ∈ Θ
  isMinOn_θStar : IsMinOn (stationaryObj π f) Θ θStar
  exists_step_mem : ∀ ⦃θCurr⦄, θCurr ∈ θTilde → ∀ (x : X) ⦃ε : ℝ⦄, 0 < ε →
    ∃ θNext ∈ θTilde, IsMinOn (mmdStepObj (g θCurr x) h ε θCurr) Θ θNext
  θ₀_mem : θ₀ ∈ θTilde
  pos_M : 0 < M
  bregman_θ₀_le : ∀ ⦃θ⦄, θ ∈ Θ → bregmanDivergence h θ θ₀ ≤ M

/-- Quadratic lower bound on `bregmanDivergence h θ₁ θ₂` for `θ₁ ∈ Θ` and `θ₂ ∈ θTilde`. -/
theorem IsMirrorDescentRegular.bregmanDivergence_ge {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar) :
    ∀ ⦃θ₁⦄, θ₁ ∈ Θ → ∀ ⦃θ₂⦄, θ₂ ∈ θTilde →
      (μ / 2) * p (θ₁ - θ₂) ^ 2 ≤ bregmanDivergence h θ₁ θ₂ :=
  fun _ hθ₁ _ hθ₂ ↦
    hr.strongConvex_h.bregmanDivergence_ge (fun v ↦ map_neg_eq_map p v) hθ₁
      (hr.θTilde_subset hθ₂) (hr.diffAt_h hθ₂)

/-- Nonnegativity of `bregmanDivergence h θ₁ θ₂` for `θ₁ ∈ Θ` and `θ₂ ∈ θTilde`. -/
theorem IsMirrorDescentRegular.bregmanDivergence_nonneg {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ θTilde) :
    0 ≤ bregmanDivergence h θ₁ θ₂ := by
  have hle := hr.bregmanDivergence_ge hθ₁ hθ₂
  have hpos : 0 ≤ (μ / 2) * p (θ₁ - θ₂) ^ 2 := by
    have := hr.pos_μ
    positivity
  linarith

/-- Stationary subgradient inequality `⟪ḡ(θ₁), θ₂ - θ₁⟫_ℝ ≤ f̄(θ₂) - f̄(θ₁)`. -/
theorem IsMirrorDescentRegular.stationaryObj_sub_ge {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar) :
    ∀ ⦃θ₁⦄, θ₁ ∈ θTilde → ∀ ⦃θ₂⦄, θ₂ ∈ Θ →
      ⟪stationarySubgrad π g θ₁, θ₂ - θ₁⟫_ℝ ≤ stationaryObj π f θ₂ - stationaryObj π f θ₁ := by
  intro θ₁ hθ₁ θ₂ hθ₂
  have hsub := (mem_subdifferentialOn_iff (hr.θTilde_subset hθ₁)).mp (hr.subgrad_gBar hθ₁) θ₂ hθ₂
  linarith

/-- Integrability of `x ↦ dualNorm p (g θ x)` under `π` for every `θ ∈ θTilde`. -/
theorem IsMirrorDescentRegular.integrable_dualNorm_g {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar) :
    ∀ ⦃θ⦄, θ ∈ θTilde → Integrable (fun x ↦ dualNorm p (g θ x)) π := by
  intro θ hθ
  obtain ⟨_, _, C, _, hbounds⟩ := exists_dualNorm_bounds hr.norm_p
  have hg := hr.integrable_g hθ
  refine (hg.norm.const_mul C).mono' ?_ ?_
  · exact (continuous_dualNorm hr.norm_p).comp_aestronglyMeasurable hg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (dualNorm_nonneg p (g θ x))]
      exact (hbounds (g θ x)).2

/-- Measurability of the stationary objective `stationaryObj π f`. -/
theorem IsMirrorDescentRegular.measurable_stationaryObj {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} [SFinite π] {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar) :
    Measurable (stationaryObj π f) :=
  hr.measurable_f.stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of the stationary subgradient `stationarySubgrad π g`. -/
theorem IsMirrorDescentRegular.measurable_stationarySubgrad {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} [SFinite π] {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar) :
    Measurable (stationarySubgrad π g) :=
  hr.measurable_g.stronglyMeasurable.integral_prod_right.measurable

/-- Uniqueness of minimizers of the tilted prox-objective `θ ↦ ⟪w, θ⟫_ℝ + h θ` over `Θ`. -/
private theorem eq_of_isMinOn_tilted {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {w θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hmin₁ : IsMinOn (fun θ ↦ ⟪w, θ⟫_ℝ + h θ) Θ θ₁)
    (hmin₂ : IsMinOn (fun θ ↦ ⟪w, θ⟫_ℝ + h θ) Θ θ₂) :
    θ₁ = θ₂ := by
  let θMid := (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂
  have hMid : θMid ∈ Θ := hr.convex_Θ hθ₁ hθ₂ (by norm_num) (by norm_num) (by norm_num)
  have h1 : ⟪w, θ₁⟫_ℝ + h θ₁ ≤ ⟪w, θMid⟫_ℝ + h θMid := hmin₁ hMid
  have h2 : ⟪w, θ₂⟫_ℝ + h θ₂ ≤ ⟪w, θMid⟫_ℝ + h θMid := hmin₂ hMid
  have hsc : h θMid ≤
      (1 / 2 : ℝ) * h θ₁ + (1 / 2 : ℝ) * h θ₂ - (μ / 8) * p (θ₁ - θ₂) ^ 2 := by
    have ⟨_, hsc_ineq⟩ := TauCeti.isStronglyConvexWrt_iff.mp hr.strongConvex_h
    have hsc_raw := hsc_ineq hθ₁ hθ₂ (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    change h θMid ≤ _ at hsc_raw
    linarith
  have hinner : ⟪w, θMid⟫_ℝ = (1 / 2) * ⟪w, θ₁⟫_ℝ + (1 / 2) * ⟪w, θ₂⟫_ℝ := by
    simp [θMid, inner_add_right, real_inner_smul_right]
  have hp_sq_nonpos : (μ / 8) * p (θ₁ - θ₂) ^ 2 ≤ 0 := by linarith
  have hμ8 : 0 < μ / 8 := by linarith [hr.pos_μ]
  have hsq0 : p (θ₁ - θ₂) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hp_sq_nonpos hμ8
  have hp0 : p (θ₁ - θ₂) = 0 := by
    have hnn : 0 ≤ p (θ₁ - θ₂) := apply_nonneg p _
    nlinarith
  exact sub_eq_zero.mp (hr.norm_p hp0)

/-- Equivalence between minimizing `mmdStepObj v h ε θCurr` and minimizing
`θ ↦ ⟪ε • v - ∇ h θCurr, θ⟫_ℝ + h θ` over `Θ` for `ε > 0`. -/
private theorem isMinOn_mmdStepObj_iff_tilted {n : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {v θCurr θNext : EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (mmdStepObj v h ε θCurr) Θ θNext ↔
      IsMinOn (fun θ ↦ ⟪ε • v - ∇ h θCurr, θ⟫_ℝ + h θ) Θ θNext := by
  have hident : ∀ θ, mmdStepObj v h ε θCurr θ =
      (1 / ε) * (⟪ε • v - ∇ h θCurr, θ⟫_ℝ + h θ) +
        (1 / ε) * (⟪∇ h θCurr, θCurr⟫_ℝ - h θCurr) := by
    intro θ
    have hfd : fderiv ℝ h θCurr (θ - θCurr) = ⟪∇ h θCurr, θ - θCurr⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [mmdStepObj_apply, bregmanDivergence_def, hfd, inner_sub_left, real_inner_smul_left,
      inner_sub_right]
    field_simp [hε.ne']
    ring
  have hpos : 0 < 1 / ε := div_pos zero_lt_one hε
  refine ⟨fun hmin θ hθ ↦ ?_, fun hmin θ hθ ↦ ?_⟩
  · have hle : mmdStepObj v h ε θCurr θNext ≤ mmdStepObj v h ε θCurr θ := hmin hθ
    rw [hident θNext, hident θ] at hle
    exact le_of_mul_le_mul_left (by linarith) hpos
  · have hle : ⟪ε • v - ∇ h θCurr, θNext⟫_ℝ + h θNext ≤ ⟪ε • v - ∇ h θCurr, θ⟫_ℝ + h θ := hmin hθ
    change mmdStepObj v h ε θCurr θNext ≤ mmdStepObj v h ε θCurr θ
    rw [hident θNext, hident θ]
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    linarith

/-- Uniqueness of minimizers of `mmdStepObj v h ε θCurr` over `Θ` when `0 < ε`. -/
theorem IsMirrorDescentRegular.eq_of_isMinOn_mmdStepObj {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {v θCurr θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hmin₁ : IsMinOn (mmdStepObj v h ε θCurr) Θ θ₁)
    (hmin₂ : IsMinOn (mmdStepObj v h ε θCurr) Θ θ₂) :
    θ₁ = θ₂ :=
  eq_of_isMinOn_tilted hr hθ₁ hθ₂
    ((isMinOn_mmdStepObj_iff_tilted hε).mp hmin₁)
    ((isMinOn_mmdStepObj_iff_tilted hε).mp hmin₂)

/-- If `θNext ∈ Θ` minimizes `mmdStepObj v h ε θCurr` over `Θ` for `0 < ε`, then
`mmdStep Θ v h ε θCurr = θNext`. -/
theorem IsMirrorDescentRegular.mmdStep_eq_of_isMinOn {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {v θCurr θNext : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hθNext : θNext ∈ Θ) (hmin : IsMinOn (mmdStepObj v h ε θCurr) Θ θNext) :
    mmdStep Θ v h ε θCurr = θNext := by
  classical
  have hex : ∃ θ ∈ Θ, IsMinOn (mmdStepObj v h ε θCurr) Θ θ := ⟨θNext, hθNext, hmin⟩
  rw [mmdStep_apply, dite_eq_left hex]
  exact hr.eq_of_isMinOn_mmdStepObj hε hex.choose_spec.1 hθNext hex.choose_spec.2 hmin

/-- Invariance of `θTilde` under `mmdStep` for `0 < ε`. -/
theorem IsMirrorDescentRegular.mmdStep_mem_θTilde {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {θCurr : EuclideanSpace ℝ (Fin n)} (hθCurr : θCurr ∈ θTilde) (x : X) {ε : ℝ} (hε : 0 < ε) :
    mmdStep Θ (g θCurr x) h ε θCurr ∈ θTilde := by
  obtain ⟨θNext, hθNext, hmin⟩ := hr.exists_step_mem hθCurr x hε
  rwa [hr.mmdStep_eq_of_isMinOn hε (hr.θTilde_subset hθNext) hmin]

/-- Optimality of `mmdStep` on `Θ` for `θCurr ∈ θTilde` and `0 < ε`. -/
theorem IsMirrorDescentRegular.isMinOn_mmdStep {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {θCurr : EuclideanSpace ℝ (Fin n)} (hθCurr : θCurr ∈ θTilde) (x : X) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (mmdStepObj (g θCurr x) h ε θCurr) Θ (mmdStep Θ (g θCurr x) h ε θCurr) := by
  obtain ⟨θNext, hθNext, hmin⟩ := hr.exists_step_mem hθCurr x hε
  rwa [hr.mmdStep_eq_of_isMinOn hε (hr.θTilde_subset hθNext) hmin]

/-- All prefix iterates remain in `θTilde` when `∀ t, 0 < ε t`. -/
theorem IsMirrorDescentRegular.mmdPrefixIterates_mem_θTilde {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) :
    ∀ (t : ℕ) (w : Fin t → X), mmdPrefixIterates Θ g h ε θ₀ t w ∈ θTilde
  | 0, _ => hr.θ₀_mem
  | t + 1, w =>
    hr.mmdStep_mem_θTilde
      (hr.mmdPrefixIterates_mem_θTilde hε t (fun i : Fin t ↦ w i.castSucc))
      (w (Fin.last t)) (hε t)

/-- All trajectory iterates remain in `θTilde` when `∀ t, 0 < ε t`. -/
theorem IsMirrorDescentRegular.mmdIterates_mem_θTilde {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (ω : ℕ → X) (t : ℕ) :
    mmdIterates Θ g h ε θ₀ ω t ∈ θTilde := by
  rw [mmdIterates_eq_mmdPrefixIterates]
  exact hr.mmdPrefixIterates_mem_θTilde hε t _

/-- All trajectory iterates remain in `Θ` when `∀ t, 0 < ε t`. -/
theorem IsMirrorDescentRegular.mmdIterates_mem_Θ {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (ω : ℕ → X) (t : ℕ) :
    mmdIterates Θ g h ε θ₀ ω t ∈ Θ :=
  hr.θTilde_subset (hr.mmdIterates_mem_θTilde hε ω t)

/-- First-order variational inequality for minimizers of `θ ↦ ⟪w, θ⟫_ℝ + h θ` lying in `θTilde`. -/
private theorem first_order_tilted {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {w θNext θ : EuclideanSpace ℝ (Fin n)} (hθNext : θNext ∈ θTilde) (hθ : θ ∈ Θ)
    (hmin : IsMinOn (fun z ↦ ⟪w, z⟫_ℝ + h z) Θ θNext) :
    0 ≤ ⟪w + ∇ h θNext, θ - θNext⟫_ℝ := by
  let ψ : ℝ → ℝ := fun t ↦ ⟪w, θNext + t • (θ - θNext)⟫_ℝ + h (θNext + t • (θ - θNext))
  have hline : HasDerivAt (fun t : ℝ ↦ θNext + t • (θ - θNext)) (θ - θNext) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (θ - θNext)).const_add θNext
  have hlin_deriv :
      HasDerivAt (fun t : ℝ ↦ ⟪w, θNext + t • (θ - θNext)⟫_ℝ) ⟪w, θ - θNext⟫_ℝ 0 := by
    have hf : HasFDerivAt (fun z ↦ ⟪w, z⟫_ℝ) (innerSL ℝ w) (θNext + (0 : ℝ) • (θ - θNext)) :=
      (innerSL ℝ w).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 hf hline
  have hh_deriv :
      HasDerivAt (fun t : ℝ ↦ h (θNext + t • (θ - θNext))) ⟪∇ h θNext, θ - θNext⟫_ℝ 0 := by
    have hgrad : HasGradientAt h (∇ h θNext) (θNext + (0 : ℝ) • (θ - θNext)) := by
      simpa using (hr.diffAt_h hθNext).hasGradientAt
    have hf : HasFDerivAt h (innerSL ℝ (∇ h θNext)) (θNext + (0 : ℝ) • (θ - θNext)) :=
      (hasGradientAt_iff_hasFDerivAt.mp hgrad).congr_fderiv (by ext u; simp)
    exact HasFDerivAt.comp_hasDerivAt 0 hf hline
  have hψ_deriv : HasDerivAt ψ ⟪w + ∇ h θNext, θ - θNext⟫_ℝ 0 := by
    rw [inner_add_left]
    exact hlin_deriv.add hh_deriv
  have hslope :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ t - ψ 0)) (𝓝[>] 0) (𝓝 ⟪w + ∇ h θNext, θ - θNext⟫_ℝ) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hψ_deriv).mono_left (nhdsGT_le_nhdsNE 0)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hseg : θNext + t • (θ - θNext) ∈ Θ := by
    have hcomb : (1 - t) • θNext + t • θ = θNext + t • (θ - θNext) := by
      module
    rw [← hcomb]
    exact hr.convex_Θ (hr.θTilde_subset hθNext) hθ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hle : ψ 0 ≤ ψ t := by
    have h0 : ψ 0 = ⟪w, θNext⟫_ℝ + h θNext := by simp [ψ]
    rw [h0]
    exact hmin hseg
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)

/-- First-order optimality condition for the mirror descent proximal step `mmdStep`. -/
theorem IsMirrorDescentRegular.first_order_optimality {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {θCurr θ : EuclideanSpace ℝ (Fin n)} (hθCurr : θCurr ∈ θTilde) (x : X)
    {ε : ℝ} (hε : 0 < ε) (hθ : θ ∈ Θ) :
    0 ≤ ⟪g θCurr x - (1 / ε) • ∇ h θCurr + (1 / ε) • ∇ h (mmdStep Θ (g θCurr x) h ε θCurr),
      θ - mmdStep Θ (g θCurr x) h ε θCurr⟫_ℝ := by
  let θNext := mmdStep Θ (g θCurr x) h ε θCurr
  have hθNext : θNext ∈ θTilde := hr.mmdStep_mem_θTilde hθCurr x hε
  have hmin := (isMinOn_mmdStepObj_iff_tilted hε).mp (hr.isMinOn_mmdStep hθCurr x hε)
  have hfo := first_order_tilted hr hθNext hθ hmin
  have hpos : 0 ≤ 1 / ε := div_nonneg zero_le_one hε.le
  have hscaled := mul_nonneg hpos hfo
  have hrewrite :
      (1 / ε) * ⟪ε • g θCurr x - ∇ h θCurr + ∇ h θNext, θ - θNext⟫_ℝ =
        ⟪g θCurr x - (1 / ε) • ∇ h θCurr + (1 / ε) • ∇ h θNext, θ - θNext⟫_ℝ := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    field_simp [hε.ne']
  rwa [← hrewrite]

/-- Single-step displacement bound `p (θNext - θCurr) ≤ (ε / μ) * dualNorm p (g θCurr x)`. -/
theorem IsMirrorDescentRegular.p_mmdStep_sub_le {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {θCurr : EuclideanSpace ℝ (Fin n)} (hθCurr : θCurr ∈ θTilde) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    p (mmdStep Θ (g θCurr x) h ε θCurr - θCurr) ≤ (ε / μ) * dualNorm p (g θCurr x) := by
  let θNext := mmdStep Θ (g θCurr x) h ε θCurr
  have hθNext : θNext ∈ θTilde := hr.mmdStep_mem_θTilde hθCurr x hε
  have hfo := hr.first_order_optimality hθCurr x hε (hr.θTilde_subset hθCurr)
  change 0 ≤ ⟪g θCurr x - (1 / ε) • ∇ h θCurr + (1 / ε) • ∇ h θNext, θCurr - θNext⟫_ℝ at hfo
  have hsymm_breg :
      μ * p (θNext - θCurr) ^ 2 ≤ ⟪∇ h θNext - ∇ h θCurr, θNext - θCurr⟫_ℝ := by
    have hb1 := hr.bregmanDivergence_ge (hr.θTilde_subset hθNext) hθCurr
    have hb2 := hr.bregmanDivergence_ge (hr.θTilde_subset hθCurr) hθNext
    have hp_symm : p (θCurr - θNext) = p (θNext - θCurr) := by
      rw [← neg_sub θNext θCurr, map_neg_eq_map]
    rw [hp_symm] at hb2
    have hadd := bregmanDivergence_add_symm h θNext θCurr
    have hg1 : fderiv ℝ h θNext (θNext - θCurr) = ⟪∇ h θNext, θNext - θCurr⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    have hg2 : fderiv ℝ h θCurr (θNext - θCurr) = ⟪∇ h θCurr, θNext - θCurr⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [sub_apply, hg1, hg2, ← inner_sub_left] at hadd
    linarith
  have hgrad_le :
      ⟪∇ h θNext - ∇ h θCurr, θNext - θCurr⟫_ℝ ≤ ε * ⟪g θCurr x, θCurr - θNext⟫_ℝ := by
    have hmul := mul_nonneg hε.le hfo
    have hid : ε * ⟪g θCurr x - (1 / ε) • ∇ h θCurr + (1 / ε) • ∇ h θNext, θCurr - θNext⟫_ℝ =
        ε * ⟪g θCurr x, θCurr - θNext⟫_ℝ - ⟪∇ h θNext - ∇ h θCurr, θNext - θCurr⟫_ℝ := by
      have hneg : θCurr - θNext = -(θNext - θCurr) := by abel
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      nth_rw 2 [hneg]
      nth_rw 2 [hneg]
      rw [inner_neg_right, inner_neg_right, inner_sub_left]
      field_simp [hε.ne']
      ring
    linarith
  have hdual : ⟪g θCurr x, θCurr - θNext⟫_ℝ ≤
      dualNorm p (g θCurr x) * p (θNext - θCurr) := by
    have h1 := inner_le_dualNorm_mul hr.norm_p (g θCurr x) (θCurr - θNext)
    have hp_symm : p (θCurr - θNext) = p (θNext - θCurr) := by
      rw [← neg_sub θNext θCurr, map_neg_eq_map]
    rwa [hp_symm] at h1
  have hquad : μ * p (θNext - θCurr) ^ 2 ≤
      (ε * dualNorm p (g θCurr x)) * p (θNext - θCurr) := by
    have := mul_le_mul_of_nonneg_left hdual hε.le
    linarith
  have hμ : 0 < μ := hr.pos_μ
  by_cases hp0 : p (θNext - θCurr) = 0
  · rw [hp0]
    exact mul_nonneg (div_nonneg hε.le hμ.le) (dualNorm_nonneg p _)
  · have hp_pos : 0 < p (θNext - θCurr) :=
      lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hp0)
    have hlin : μ * p (θNext - θCurr) ≤ ε * dualNorm p (g θCurr x) :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad) hp_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith

/-- Stability of tilted Bregman minimizers in `θTilde` with respect to tilt perturbations. -/
theorem IsMirrorDescentRegular.tilted_minimizer_lipschitz {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {w₁ w₂ θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (hθ₁ : θ₁ ∈ θTilde) (hθ₂ : θ₂ ∈ θTilde)
    (hmin₁ : IsMinOn (fun θ ↦ ⟪w₁, θ⟫_ℝ + h θ) Θ θ₁)
    (hmin₂ : IsMinOn (fun θ ↦ ⟪w₂, θ⟫_ℝ + h θ) Θ θ₂) :
    p (θ₁ - θ₂) ≤ (1 / μ) * dualNorm p (w₁ - w₂) := by
  have hfo₁ := first_order_tilted hr hθ₁ (hr.θTilde_subset hθ₂) hmin₁
  have hfo₂ := first_order_tilted hr hθ₂ (hr.θTilde_subset hθ₁) hmin₂
  have hb1 := hr.bregmanDivergence_ge (hr.θTilde_subset hθ₁) hθ₂
  have hb2 := hr.bregmanDivergence_ge (hr.θTilde_subset hθ₂) hθ₁
  have hp_symm : p (θ₂ - θ₁) = p (θ₁ - θ₂) := by
    rw [← neg_sub θ₁ θ₂, map_neg_eq_map]
  rw [hp_symm] at hb2
  have hmono : μ * p (θ₁ - θ₂) ^ 2 ≤ ⟪∇ h θ₁ - ∇ h θ₂, θ₁ - θ₂⟫_ℝ := by
    have hadd := bregmanDivergence_add_symm h θ₁ θ₂
    have hg1 : fderiv ℝ h θ₁ (θ₁ - θ₂) = ⟪∇ h θ₁, θ₁ - θ₂⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    have hg2 : fderiv ℝ h θ₂ (θ₁ - θ₂) = ⟪∇ h θ₂, θ₁ - θ₂⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [sub_apply, hg1, hg2, ← inner_sub_left] at hadd
    linarith
  have hsum : ⟪∇ h θ₁ - ∇ h θ₂, θ₁ - θ₂⟫_ℝ ≤ ⟪w₁ - w₂, θ₂ - θ₁⟫_ℝ := by
    have hneg : θ₂ - θ₁ = -(θ₁ - θ₂) := by abel
    rw [hneg, inner_neg_right] at hfo₁ ⊢
    rw [inner_add_left] at hfo₁ hfo₂
    rw [inner_sub_left, inner_sub_left]
    linarith
  have hdual : ⟪w₁ - w₂, θ₂ - θ₁⟫_ℝ ≤ dualNorm p (w₁ - w₂) * p (θ₁ - θ₂) := by
    have h1 := inner_le_dualNorm_mul hr.norm_p (w₁ - w₂) (θ₂ - θ₁)
    rwa [hp_symm] at h1
  have hquad : μ * p (θ₁ - θ₂) ^ 2 ≤ dualNorm p (w₁ - w₂) * p (θ₁ - θ₂) :=
    hmono.trans (hsum.trans hdual)
  have hμ : 0 < μ := hr.pos_μ
  by_cases hp0 : p (θ₁ - θ₂) = 0
  · rw [hp0]
    exact mul_nonneg (div_nonneg zero_le_one hμ.le) (dualNorm_nonneg p _)
  · have hp_pos : 0 < p (θ₁ - θ₂) :=
      lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hp0)
    have hlin : μ * p (θ₁ - θ₂) ≤ dualNorm p (w₁ - w₂) :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad) hp_pos
    rw [one_div_mul_eq_div, le_div_iff₀ hμ]
    linarith

/-- Composition of a measurable map into `S` with a function continuous on `S` is measurable. -/
private theorem measurable_comp_of_continuousOn {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {ψ : E → E} (hψ : ContinuousOn ψ S) {W : Ω → E}
    (hW : Measurable W) (hWS : ∀ z, W z ∈ S) :
    Measurable (fun z ↦ ψ (W z)) := by
  have hrestrict : Continuous (S.domRestrict ψ) := continuousOn_iff_continuous_domRestrict.mp hψ
  exact hrestrict.measurable.comp (hW.subtype_mk (h := hWS))

/-- Measurability of a single mirror descent step composed with measurable iterate and state
maps. -/
private theorem IsMirrorDescentRegular.measurable_mmdStep_comp {n : ℕ} {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ_meas : Measurable φ) (hφ_mem : ∀ z, φ z ∈ θTilde)
    {ξ : Ω → X} (hξ_meas : Measurable ξ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun z : Ω ↦ mmdStep Θ (g (φ z) (ξ z)) h ε (φ z)) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | ∃ θStar' ∈ θTilde, IsMinOn (fun θ ↦ ⟪w, θ⟫_ℝ + h θ) Θ θStar'}
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦
    if hex : ∃ θ ∈ θTilde, IsMinOn (fun z ↦ ⟪w, z⟫_ℝ + h z) Θ θ then hex.choose else θ₀
  have hψ_spec : ∀ {w}, (hw : w ∈ S) →
      ψ w ∈ θTilde ∧ IsMinOn (fun z ↦ ⟪w, z⟫_ℝ + h z) Θ (ψ w) := by
    intro w hw
    have hex : ∃ θ ∈ θTilde, IsMinOn (fun z ↦ ⟪w, z⟫_ℝ + h z) Θ θ := hw
    simpa only [ψ, dite_eq_left hex] using hex.choose_spec
  obtain ⟨c, hc, hlow⟩ := exists_pos_le_seminorm_of_isNormSeminorm hr.norm_p
  obtain ⟨_, _, C, hC, hdual_bounds⟩ := exists_dualNorm_bounds hr.norm_p
  have hψ_cont : ContinuousOn ψ S := by
    have hK : 0 ≤ C / (c * μ) := div_nonneg hC.le (mul_nonneg hc.le hr.pos_μ.le)
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨C / (c * μ), hK⟩)
      fun w₁ hw₁ w₂ hw₂ ↦ ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    have hlip := hr.tilted_minimizer_lipschitz (hψ_spec hw₁).1 (hψ_spec hw₂).1
      (hψ_spec hw₁).2 (hψ_spec hw₂).2
    have h1 : c * ‖ψ w₁ - ψ w₂‖ ≤ p (ψ w₁ - ψ w₂) := hlow _
    have h2 : dualNorm p (w₁ - w₂) ≤ C * ‖w₁ - w₂‖ := (hdual_bounds (w₁ - w₂)).2
    have hcμ : 0 < c * μ := mul_pos hc hr.pos_μ
    change ‖ψ w₁ - ψ w₂‖ ≤ (C / (c * μ)) * ‖w₁ - w₂‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hcμ]
    have h3 : (1 / μ) * dualNorm p (w₁ - w₂) ≤ (1 / μ) * (C * ‖w₁ - w₂‖) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hr.pos_μ.le)
    have h4 : c * ‖ψ w₁ - ψ w₂‖ ≤ (1 / μ) * (C * ‖w₁ - w₂‖) := h1.trans (hlip.trans h3)
    have h5 := mul_le_mul_of_nonneg_right h4 hr.pos_μ.le
    have h6 : (1 / μ) * (C * ‖w₁ - w₂‖) * μ = C * ‖w₁ - w₂‖ := by
      field_simp [hr.pos_μ.ne']
    rw [h6] at h5
    linarith
  let W : Ω → EuclideanSpace ℝ (Fin n) := fun z ↦ ε • g (φ z) (ξ z) - ∇ h (φ z)
  have hW_meas : Measurable W := by
    have hg_comp : Measurable (fun z : Ω ↦ g (φ z) (ξ z)) :=
      hr.measurable_g.comp (hφ_meas.prodMk hξ_meas)
    have hgrad_comp : Measurable (fun z : Ω ↦ ∇ h (φ z)) :=
      (TauCeti.measurable_gradient h).comp hφ_meas
    exact (hg_comp.const_smul ε).sub hgrad_comp
  have hW_mem : ∀ z : Ω, W z ∈ S := by
    intro z
    obtain ⟨θNext, hθNext, hmin⟩ := hr.exists_step_mem (hφ_mem z) (ξ z) hε
    exact ⟨θNext, hθNext, (isMinOn_mmdStepObj_iff_tilted hε).mp hmin⟩
  have hmeas_comp : Measurable (fun z : Ω ↦ ψ (W z)) :=
    measurable_comp_of_continuousOn hψ_cont hW_meas hW_mem
  have heq : (fun z : Ω ↦ mmdStep Θ (g (φ z) (ξ z)) h ε (φ z)) = fun z ↦ ψ (W z) := by
    funext z
    have hspec := hψ_spec (hW_mem z)
    exact hr.mmdStep_eq_of_isMinOn hε (hr.θTilde_subset hspec.1)
      ((isMinOn_mmdStepObj_iff_tilted hε).mpr hspec.2)
  rwa [heq]

/-- Measurability of `mmdPrefixIterates Θ g h ε θ₀ t` on `Fin t → X` for every `t : ℕ`. -/
theorem IsMirrorDescentRegular.measurable_mmdPrefixIterates {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) :
    ∀ t : ℕ, Measurable (mmdPrefixIterates Θ g h ε θ₀ t)
  | 0 => measurable_const
  | t + 1 => by
    have hproj : Measurable (fun (w : Fin (t + 1) → X) (i : Fin t) ↦ w i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i)
    have hφ_meas : Measurable (fun w : Fin (t + 1) → X ↦
        mmdPrefixIterates Θ g h ε θ₀ t (fun i : Fin t ↦ w i.castSucc)) :=
      (hr.measurable_mmdPrefixIterates hε t).comp hproj
    have hφ_mem : ∀ w : Fin (t + 1) → X,
        mmdPrefixIterates Θ g h ε θ₀ t (fun i : Fin t ↦ w i.castSucc) ∈ θTilde :=
      fun w ↦ hr.mmdPrefixIterates_mem_θTilde hε t _
    exact hr.measurable_mmdStep_comp hφ_meas hφ_mem (measurable_pi_apply (Fin.last t)) (hε t)

/-- Measurable factorization of `mmdIterates Θ g h ε θ₀ ω t` through the `(t + 1)`-prefix
`fun i : Fin (t + 1) ↦ ω i.1`, with range inside `θTilde`. -/
theorem IsMirrorDescentRegular.exists_prefix_eq_mmdIterates {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (t : ℕ) :
    ∃ φ : (Fin (t + 1) → X) → EuclideanSpace ℝ (Fin n),
      Measurable φ ∧ (∀ w, φ w ∈ θTilde) ∧
        ∀ ω : ℕ → X, mmdIterates Θ g h ε θ₀ ω t = φ (fun i : Fin (t + 1) ↦ ω i.1) := by
  refine ⟨fun w ↦ mmdPrefixIterates Θ g h ε θ₀ t (fun i : Fin t ↦ w i.castSucc), ?_, ?_, ?_⟩
  · exact (hr.measurable_mmdPrefixIterates hε t).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i))
  · exact fun w ↦ hr.mmdPrefixIterates_mem_θTilde hε t _
  · intro ω
    rw [mmdIterates_eq_mmdPrefixIterates]
    rfl

/-- Predictability of `mmdIterates`: `ω ↦ mmdIterates Θ g h ε θ₀ ω (t + 1)` is measurable with
respect to `Filtration.piLE t`. -/
theorem IsMirrorDescentRegular.measurable_mmdIterates_succ_piLE {n : ℕ} {X : Type*}
    [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (t : ℕ) :
    Measurable[Filtration.piLE t] (fun ω : ℕ → X ↦ mmdIterates Θ g h ε θ₀ ω (t + 1)) := by
  rw [MeasureTheory.Filtration.piLE_eq_comap_prefix]
  have hfun : (fun ω : ℕ → X ↦ mmdIterates Θ g h ε θ₀ ω (t + 1)) =
      (mmdPrefixIterates Θ g h ε θ₀ (t + 1)) ∘ (fun ω (i : Fin (t + 1)) ↦ ω i.1) := by
    funext ω
    exact mmdIterates_eq_mmdPrefixIterates Θ g h ε θ₀ ω (t + 1)
  rw [hfun]
  exact (hr.measurable_mmdPrefixIterates hε (t + 1)).comp (comap_measurable _)

/-- Adaptedness of `mmdIterates` to the natural path filtration `Filtration.piLE`. -/
theorem IsMirrorDescentRegular.measurable_mmdIterates_piLE {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (t : ℕ) :
    Measurable[Filtration.piLE t] (fun ω : ℕ → X ↦ mmdIterates Θ g h ε θ₀ ω t) := by
  cases t with
  | zero => exact measurable_const
  | succ s =>
    exact (hr.measurable_mmdIterates_succ_piLE hε s).mono
      (Filtration.mono Filtration.piLE s.le_succ) le_rfl

/-- Path-space measurability of `ω ↦ mmdIterates Θ g h ε θ₀ ω t`. -/
theorem IsMirrorDescentRegular.measurable_mmdIterates {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (t : ℕ) :
    Measurable (fun ω : ℕ → X ↦ mmdIterates Θ g h ε θ₀ ω t) :=
  (hr.measurable_mmdIterates_piLE hε t).mono (Filtration.le Filtration.piLE t) le_rfl

/-- Path-space measurability of the weighted ergodic average iterate `ergodicAvgIterate`. -/
theorem IsMirrorDescentRegular.measurable_ergodicAvgIterate {n : ℕ} {X : Type*} [MeasurableSpace X]
    {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → X → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {π : Measure X} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h π μ R RStar M θ₀ θStar)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 < ε t) (T : ℕ) :
    Measurable (ergodicAvgIterate Θ g h ε θ₀ T) := by
  rw [ergodicAvgIterate_def]
  have hsum :
      Measurable (fun ω : ℕ → X ↦
        ∑ t ∈ Finset.range (T + 1), ε t • mmdIterates Θ g h ε θ₀ ω t) :=
    Finset.measurable_sum (Finset.range (T + 1)) fun t _ ↦
      (hr.measurable_mmdIterates hε t).const_smul (ε t)
  exact hsum.const_smul ((∑ t ∈ Finset.range (T + 1), ε t)⁻¹ : ℝ)

/-- State-dependent dual-norm bound and Lipschitz-after-additive-shift decomposition for the
stochastic subgradient `g` on `θTilde`. -/
structure IsSubgradDecomposableBounded {n : ℕ} {X : Type*}
    (θTilde : Set (EuclideanSpace ℝ (Fin n)))
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (A₁ A₂ : X → ℝ) : Prop where
  nonneg_A₁ : ∀ x, 0 ≤ A₁ x
  nonneg_A₂ : ∀ x, 0 ≤ A₂ x
  dualNorm_le : ∀ ⦃θ⦄, θ ∈ θTilde → ∀ x, dualNorm p (g θ x) ≤ A₁ x
  exists_decomp : ∃ r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ∀ ⦃θ⦄, θ ∈ θTilde → ∀ ⦃θ'⦄, θ' ∈ θTilde → ∀ x,
      p ((g θ' x - r θ') - (g θ x - r θ)) ≤ A₂ x * p (θ' - θ)

/-- Poisson-equation regularity and state-dependent norm/Lipschitz bounds for a parameterized
family `V : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)` solving
`g θ x - stationarySubgrad π g θ = V θ x - ∫ y, V θ y ∂(κ x)` on `θTilde`. -/
structure IsPoissonRegular {n : ℕ} {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) (π : Measure X)
    (θTilde : Set (EuclideanSpace ℝ (Fin n)))
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (g V : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (B₁ B₂ : X → ℝ) : Prop where
  measurable_V : Measurable (Function.uncurry V)
  integrable_step : ∀ ⦃θ⦄, θ ∈ θTilde → ∀ x, Integrable (V θ) (κ x)
  poisson_eq : ∀ ⦃θ⦄, θ ∈ θTilde → ∀ x,
    g θ x - stationarySubgrad π g θ = V θ x - ∫ y, V θ y ∂(κ x)
  nonneg_B₁ : ∀ x, 0 ≤ B₁ x
  nonneg_B₂ : ∀ x, 0 ≤ B₂ x
  dualNorm_le : ∀ ⦃θ⦄, θ ∈ θTilde → ∀ x, dualNorm p (V θ x) ≤ B₁ x
  lipschitz_V : ∀ ⦃θ⦄, θ ∈ θTilde → ∀ ⦃θ'⦄, θ' ∈ θTilde → ∀ x,
    p (V θ' x - V θ x) ≤ B₂ x * p (θ' - θ)

/-- Uniform-in-time moment and cross-moment bounds along a Markov chain initialized at `x₀`. -/
structure HasCrossMomentBoundsAt {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    (A₁ B₁ B₂ C₁ C₂ C₃ C₄ : X → ℝ) (x₀ : X) : Prop where
  nonneg_C₁ : 0 ≤ C₁ x₀
  nonneg_C₂ : 0 ≤ C₂ x₀
  nonneg_C₃ : 0 ≤ C₃ x₀
  nonneg_C₄ : 0 ≤ C₄ x₀
  integrable_B₁ : ∀ t : ℕ, Integrable (fun ω ↦ B₁ (ω t)) (markovChainLaw (Measure.dirac x₀) κ)
  integrable_A₁_sq : ∀ t : ℕ,
    Integrable (fun ω ↦ A₁ (ω t) ^ 2) (markovChainLaw (Measure.dirac x₀) κ)
  integrable_A₁_B₁ : ∀ t : ℕ,
    Integrable (fun ω ↦ A₁ (ω t) * B₁ (ω (t + 1))) (markovChainLaw (Measure.dirac x₀) κ)
  integrable_A₁_B₂ : ∀ t : ℕ,
    Integrable (fun ω ↦ A₁ (ω t) * B₂ (ω (t + 1))) (markovChainLaw (Measure.dirac x₀) κ)
  bound_B₁ : ∀ t : ℕ, ∫ ω, B₁ (ω t) ∂markovChainLaw (Measure.dirac x₀) κ ≤ C₁ x₀
  bound_A₁_sq : ∀ t : ℕ, ∫ ω, A₁ (ω t) ^ 2 ∂markovChainLaw (Measure.dirac x₀) κ ≤ C₂ x₀
  bound_A₁_B₁ : ∀ t : ℕ,
    ∫ ω, A₁ (ω t) * B₁ (ω (t + 1)) ∂markovChainLaw (Measure.dirac x₀) κ ≤ C₃ x₀
  bound_A₁_B₂ : ∀ t : ℕ,
    ∫ ω, A₁ (ω t) * B₂ (ω (t + 1)) ∂markovChainLaw (Measure.dirac x₀) κ ≤ C₄ x₀

/-- Uniform-in-time cross-moment bounds holding from every initial state `x₀ : X`. -/
@[expose] def HasCrossMomentBounds {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    (A₁ B₁ B₂ C₁ C₂ C₃ C₄ : X → ℝ) : Prop :=
  ∀ x₀ : X, HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀

/-- Unapplied definitional equality for `HasCrossMomentBounds`. -/
theorem hasCrossMomentBounds_def {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    (A₁ B₁ B₂ C₁ C₂ C₃ C₄ : X → ℝ) :
    HasCrossMomentBounds κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ =
      ∀ x₀ : X, HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀ := rfl

/-- Characterization of `HasCrossMomentBounds`. -/
@[simp]
theorem hasCrossMomentBounds_iff {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    (A₁ B₁ B₂ C₁ C₂ C₃ C₄ : X → ℝ) :
    HasCrossMomentBounds κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ ↔
      ∀ x₀ : X, HasCrossMomentBoundsAt κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ x₀ := Iff.rfl

end Papers.arxiv_2610_34433
