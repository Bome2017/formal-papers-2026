module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "Induced
   dynamics and quasifactors for minimal equicontinuous actions on Stone spaces",
   arXiv:2602.11034, https://arxiv.org/abs/2602.11034. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11034.Disjointness
public import Papers.arxiv_2602_11034.RegularRecurrence
public import PaperLib.Dynamics.SymbolicDynamics.Sturmian
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Sequences

/-!
# Examples and Remarks (`arXiv:2602.11034`)

Formalizes all remaining compiled examples and remarks from Sections 3.3, 3.4, 4.4, 6.1, and 6.5
of María Isabel Cortez and Till Hauser, *"Induced dynamics and quasifactors for minimal
equicontinuous actions on Stone spaces"* (`arXiv:2602.11034`).

## Main declarations

- Section 3.4 (`main.tex:830-835`):
  `isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_isSubodometer`,
  `isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_isSubodometer`, and TFAE variants
  relating pointwise/uniform regular recurrence of induced actions to subodometer structure.
- Section 3.3 (`main.tex:677-679`): `circleRotationAction`,
  `isUniformlyRegularlyRecurrent_rationalCircleRotation` (rational circle rotations are uniformly
  regularly recurrent).
- Section 3.3 (`main.tex:713-730`): `concentricCircles`,
  `isPointwiseRegularlyRecurrent_concentricCircles`, `not_isEquicontinuous_concentricCircles`,
  `not_isUniformEquicontinuous_concentricCircles`, and
  `not_isUniformlyRegularlyRecurrent_concentricCircles` (concentric circles action separating
  pointwise regular recurrence from uniform regular recurrence and equicontinuity).
- Section 4.4 (`main.tex:1190-1201`): `prodS3_subodometer_card_three_not_odometer` and
  `freeGroup2_subodometer_card_three_not_odometer` (cardinality-`3` non-odometer subodometers).
- Section 6.1 (`main.tex:1527-1563`): `exa_noCommonFactorsCondition`, `dihedralD4`,
  `exa_subodometersNoCommonFactors`, `rem_infiniteGroup_noCommonFactorsCondition`, and
  `rem_infiniteGroup_subodometersNoCommonFactors` (conjugate common-factor necessity and
  non-disjoint finite subodometers without nontrivial common factors, plus arbitrary-group lifts).
- Section 6.5 (`main.tex:1795-1806`): `connectedSpace_maximalEquicontinuousFactor`,
  `areDisjoint_of_connectedSpace_subodometer`, `areDisjoint_irrationalCircleRotation_subodometer`,
  `isMinimal_sturmianSubshift`, `areConjugated_maximalEquicontinuousFactor_sturmianSubshift`,
  `connectedSpace_maximalEquicontinuousFactor_sturmianSubshift`, and
  `areDisjoint_sturmianSubshift_subodometer` (connected maximal equicontinuous factors,
  irrational circle rotations, and Sturmian subshifts on Cantor sets disjoint from all
  subodometers).

## Source correspondence

- `main.tex`: Section 3.3 (`677-679`, `713-730`), Section 3.4
  (`830-835`), Section 4.4 (`1190-1201`), Section 6.1 (`1527-1563`), and Section 6.5
  (`1795-1806`).
-/

open Dynamics Filter MeasureTheory Set SymbolicDynamics.FullShift TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity MeasureTheory.RegularProbabilityMeasure
  Papers.arxiv_2602_11034

namespace Papers.arxiv_2602_11034

public section

private lemma finiteIndex_zpowers_multiplicative_int (d : ℕ) (hd : 0 < d) :
    (Subgroup.zpowers (Multiplicative.ofAdd (d : ℤ))).FiniteIndex := by
  let Γ := Subgroup.zpowers (Multiplicative.ofAdd (d : ℤ))
  let f : Fin d → Multiplicative ℤ ⧸ Γ := fun k ↦ QuotientGroup.mk (Multiplicative.ofAdd k.1)
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      set m : ℤ := Multiplicative.toAdd g
      have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
      have hk_nn : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m hd_pos.ne'
      have hk_lt : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m hd_pos
      have hk_nat : (m % (d : ℤ)).toNat < d := by omega
      refine ⟨⟨(m % (d : ℤ)).toNat, hk_nat⟩, QuotientGroup.eq.mpr ?_⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨m / (d : ℤ), ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [toAdd_zpow, toAdd_ofAdd, toAdd_mul, toAdd_inv]
      have hdiv := Int.mul_ediv_add_emod m (d : ℤ)
      have hcast : (((m % (d : ℤ)).toNat : ℕ) : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg hk_nn
      rw [smul_eq_mul, hcast]
      linarith
  have _ : Finite (Multiplicative ℤ ⧸ Γ) := Finite.of_surjective f hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma quotient_card_comap_of_surjective {G K : Type*} [Group G] [Group K]
    (ψ : G →* K) (hψ : Function.Surjective ψ) (Λ : Subgroup K) :
    Nat.card (G ⧸ Subgroup.comap ψ Λ) = Nat.card (K ⧸ Λ) := by
  let e : G ⧸ Subgroup.comap ψ Λ ≃ K ⧸ Λ :=
    { toFun := Quotient.lift (fun g ↦ QuotientGroup.mk (ψ g)) fun a b h ↦
        QuotientGroup.eq.mpr <| by
          have hmem : a⁻¹ * b ∈ Subgroup.comap ψ Λ := QuotientGroup.eq.mp (Quotient.sound h)
          simpa [Subgroup.mem_comap, map_mul, map_inv] using hmem
      invFun := Quotient.lift (fun k ↦ QuotientGroup.mk (hψ k).choose) fun k₁ k₂ h ↦
        QuotientGroup.eq.mpr <| by
          have hmem : k₁⁻¹ * k₂ ∈ Λ := QuotientGroup.eq.mp (Quotient.sound h)
          simpa [Subgroup.mem_comap, map_mul, map_inv, (hψ k₁).choose_spec,
            (hψ k₂).choose_spec] using hmem
      left_inv q := Quotient.inductionOn q fun g ↦ QuotientGroup.eq.mpr <| by
        simp [Subgroup.mem_comap, map_mul, map_inv, (hψ (ψ g)).choose_spec]
      right_inv q := Quotient.inductionOn q fun k ↦ QuotientGroup.eq.mpr <| by
        simp [(hψ k).choose_spec] }
  exact Nat.card_congr e

private lemma not_normal_comap_of_surjective {G K : Type*} [Group G] [Group K]
    (ψ : G →* K) (hψ : Function.Surjective ψ) {Λ : Subgroup K} (hΛ : ¬ Λ.Normal) :
    ¬ (Subgroup.comap ψ Λ).Normal := by
  intro hN
  apply hΛ
  refine ⟨fun n hn k ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hψ k
  obtain ⟨x, rfl⟩ := hψ n
  have hx : x ∈ Subgroup.comap ψ Λ := hn
  have hconj : g * x * g⁻¹ ∈ Subgroup.comap ψ Λ := hN.conj_mem x hx g
  simpa [Subgroup.mem_comap, map_mul, map_inv] using hconj

/-! ### Section 1: Remark on Minimal Induced Regular Recurrence (`main.tex:830-835`) -/

section InducedRemark

/-- For a minimal compact Hausdorff action `(X, G)`, pointwise regular recurrence of
`(NonemptyCompacts X, G)` is equivalent to `(X, G)` being a subodometer. -/
theorem isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_isSubodometer {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] :
    IsPointwiseRegularlyRecurrent G (NonemptyCompacts X) ↔ IsSubodometer G X :=
  isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_uniform.trans
    (isUniformlyRegularlyRecurrent_iff_nonemptyCompacts.symm.trans
      isSubodometer_iff_isUniformlyRegularlyRecurrent.symm)

/-- For a minimal compact Hausdorff action `(X, G)`, pointwise regular recurrence of
`(RegularProbabilityMeasure X, G)` is equivalent to `(X, G)` being a subodometer. -/
theorem isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_isSubodometer {G X : Type*}
    [Group G] [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X] :
    IsPointwiseRegularlyRecurrent G (RegularProbabilityMeasure X) ↔ IsSubodometer G X :=
  isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_uniform.trans
    (isUniformlyRegularlyRecurrent_iff_regularProbabilityMeasure.symm.trans
      isSubodometer_iff_isUniformlyRegularlyRecurrent.symm)

/-- Four-way equivalence for `(NonemptyCompacts X, G)` when `(X, G)` is minimal compact Hausdorff:
pointwise regular recurrence, uniform regular recurrence, subodometer decomposition, and `(X, G)`
being a subodometer. -/
theorem tfae_minimal_nonemptyCompacts_regularRecurrence {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] :
    List.TFAE
      [ IsPointwiseRegularlyRecurrent G (NonemptyCompacts X),
        IsUniformlyRegularlyRecurrent G (NonemptyCompacts X),
        DecomposesIntoSubodometers G (NonemptyCompacts X),
        IsSubodometer G X ] := by
  tfae_have 1 ↔ 2 := isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_uniform
  tfae_have 1 ↔ 3 := isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers
  tfae_have 1 ↔ 4 := isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_isSubodometer
  tfae_finish

/-- Four-way equivalence for `(RegularProbabilityMeasure X, G)` when `(X, G)` is minimal compact
Hausdorff: pointwise regular recurrence, uniform regular recurrence, subodometer decomposition,
and `(X, G)` being a subodometer. -/
theorem tfae_minimal_regularProbabilityMeasure_regularRecurrence {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X] :
    List.TFAE
      [ IsPointwiseRegularlyRecurrent G (RegularProbabilityMeasure X),
        IsUniformlyRegularlyRecurrent G (RegularProbabilityMeasure X),
        DecomposesIntoSubodometers G (RegularProbabilityMeasure X),
        IsSubodometer G X ] := by
  tfae_have 1 ↔ 2 := isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_uniform
  tfae_have 1 ↔ 3 := isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers
  tfae_have 1 ↔ 4 := isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_isSubodometer
  tfae_finish

end InducedRemark

/-! ### Section 2: Circle Rotations (`main.tex:677-679`, `main.tex:1795-1800`) -/

section CircleRotations

/-- The `Multiplicative ℤ` rotation action on `AddCircle (1 : ℝ)` by angle `α : ℝ`:
`g • x = x + (Multiplicative.toAdd g) • (α : AddCircle 1)`. -/
@[expose, instance_reducible]
def circleRotationAction (α : ℝ) : MulAction (Multiplicative ℤ) (AddCircle (1 : ℝ)) where
  smul g x := x + (Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ))
  one_smul x := by
    change x + (Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) • (α : AddCircle (1 : ℝ)) = x
    rw [toAdd_one, zero_zsmul, add_zero]
  mul_smul g h x := by
    change x + (Multiplicative.toAdd (g * h) : ℤ) • (α : AddCircle (1 : ℝ)) =
      (x + (Multiplicative.toAdd h : ℤ) • (α : AddCircle (1 : ℝ))) +
        (Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ))
    rw [toAdd_mul, add_zsmul]
    abel

/-- Definitional expansion of `circleRotationAction`. -/
theorem circleRotationAction_smul (α : ℝ) (g : Multiplicative ℤ) (x : AddCircle (1 : ℝ)) :
    (circleRotationAction α).toSMul.smul g x =
      x + (Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ)) := by
  rfl

/-- Pointwise continuity of `circleRotationAction α`. -/
theorem continuousConstSMul_circleRotationAction (α : ℝ) :
    @ContinuousConstSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) _
      (circleRotationAction α).toSMul :=
  let _ := circleRotationAction α
  ⟨fun _ ↦ continuous_id.add continuous_const⟩

/-- `circleRotationAction α` is uniformly equicontinuous (by isometric translations). -/
theorem isUniformEquicontinuous_circleRotationAction (α : ℝ) :
    @MulAction.IsUniformEquicontinuous (Multiplicative ℤ) (AddCircle (1 : ℝ)) _
      (circleRotationAction α).toSMul := by
  let _ := circleRotationAction α
  exact MulAction.isUniformEquicontinuous_of_isometry fun g ↦
    isometry_add_right ((Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ)))

/-- **Rational Circle Rotation (`main.tex:677-679`)**: every rational rotation on the unit
circle `AddCircle (1 : ℝ)` is uniformly regularly recurrent. -/
theorem isUniformlyRegularlyRecurrent_rationalCircleRotation (r : ℚ) :
    let _ := (circleRotationAction (r : ℝ)).toSMul
    IsUniformlyRegularlyRecurrent (Multiplicative ℤ) (AddCircle (1 : ℝ)) := by
  let _ := (circleRotationAction (r : ℝ)).toSMul
  rw [isUniformlyRegularlyRecurrent_iff]
  intro ε hε
  let Γ : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (r.den : ℤ))
  refine ⟨Γ, finiteIndex_zpowers_multiplicative_int r.den r.pos, fun x g hg ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hact : (Multiplicative.ofAdd (r.den : ℤ) ^ k) • x = x := by
    change x + (Multiplicative.toAdd (Multiplicative.ofAdd (r.den : ℤ) ^ k) : ℤ) •
      ((r : ℝ) : AddCircle (1 : ℝ)) = x
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    have hmul : (((k * (r.den : ℤ) : ℤ) : ℝ) * (r : ℝ)) = ((k * r.num : ℤ) • (1 : ℝ)) := by
      have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      rw [zsmul_eq_mul, mul_one, Rat.cast_def]
      push_cast
      field_simp [hd]
    have hzero : (((((k * (r.den : ℤ) : ℤ) : ℝ) * (r : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [hmul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [hzero, add_zero]
  rw [hact]
  exact refl_mem_uniformity hε

/-- When `Irrational α`, the `Multiplicative ℤ`-rotation by `α` on `AddCircle (1 : ℝ)` is
minimal. -/
theorem isMinimal_irrationalCircleRotation {α : ℝ} (hα : Irrational α) :
    @MulAction.IsMinimal (Multiplicative ℤ) (AddCircle (1 : ℝ)) _ _
      (circleRotationAction α) := by
  let _ := circleRotationAction α
  have hdense : DenseRange (fun k : ℤ ↦ k • (α : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hα
  refine ⟨fun x ↦ ?_⟩
  have heq : MulAction.orbit (Multiplicative ℤ) x =
      (fun y : AddCircle (1 : ℝ) ↦ x + y) ''
        Set.range (fun k : ℤ ↦ k • (α : AddCircle (1 : ℝ))) := by
    ext z
    simp only [MulAction.mem_orbit_iff, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ)),
        ⟨Multiplicative.toAdd g, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd k, rfl⟩
  rw [heq, dense_iff_closure_eq]
  change closure (Homeomorph.addLeft x '' Set.range fun k : ℤ ↦ k • (α : AddCircle (1 : ℝ))) =
    Set.univ
  rw [← (Homeomorph.addLeft x).image_closure, hdense.closure_range, Set.image_univ,
    (Homeomorph.addLeft x).surjective.range_eq]

end CircleRotations

/-! ### Section 3: Concentric Circles Example (`main.tex:713-730`) -/

section ConcentricCircles

/-- The carrier `{z : ℂ | ‖z‖ = 1 ∨ ∃ n : ℕ+, ‖z‖ = 1 + 1 / (n : ℝ)}` of concentric circles in
`ℂ`. -/
@[expose] def concentricCircles : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∨ ∃ n : ℕ+, ‖z‖ = 1 + 1 / (n : ℝ)}

/-- Membership characterization for `concentricCircles`. -/
@[simp]
theorem mem_concentricCircles_iff {z : ℂ} :
    z ∈ concentricCircles ↔ ‖z‖ = 1 ∨ ∃ n : ℕ+, ‖z‖ = 1 + 1 / (n : ℝ) :=
  Iff.rfl

/-- `concentricCircles` is bounded in `ℂ`. -/
theorem isBounded_concentricCircles : Bornology.IsBounded concentricCircles := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases mem_concentricCircles_iff.mp hz with h1 | ⟨n, hn⟩
  · linarith
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.2
    have hdiv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    linarith

/-- `concentricCircles` is closed in `ℂ`. -/
theorem isClosed_concentricCircles : IsClosed concentricCircles := by
  let S : Set ℝ := {r : ℝ | r = 1 ∨ ∃ n : ℕ+, r = 1 + 1 / (n : ℝ)}
  have hS : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u r hu hlim
    have hge1 : ∀ k : ℕ, 1 ≤ u k := fun k ↦ by
      rcases hu k with h | ⟨n, hn⟩
      · exact h.ge
      · have : 0 < 1 / (n : ℝ) := by positivity
        linarith
    have hr1 : 1 ≤ r := ge_of_tendsto hlim (Filter.Eventually.of_forall hge1)
    by_cases heq1 : r = 1
    · exact Or.inl heq1
    · have hr_gt : 1 < r := lt_of_le_of_ne hr1 (Ne.symm heq1)
      set ε : ℝ := (r - 1) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hε_def : 1 + ε = r - ε := by dsimp [ε]; ring
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      let M : ℕ := Nat.ceil (1 / ε)
      let T : Set ℝ := (fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 1)) '' (Finset.range (M + 1) : Set ℕ)
      have hT : IsClosed T := (Finset.finite_toSet _).image _ |>.isClosed
      have hsub : ∀ k ≥ N, u k ∈ T := fun k hk ↦ by
        have hdist : |u k - r| < ε := by simpa [Real.dist_eq] using hN k hk
        have huk_gt : 1 + ε < u k := by linarith [(abs_lt.mp hdist).1, hε_def]
        rcases hu k with h | ⟨n, hn⟩
        · linarith
        · have hn_lt : (n : ℝ) < 1 / ε := by
            have h1n : ε < 1 / (n : ℝ) := by linarith
            rw [lt_div_iff₀ hε, mul_comm]
            exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mp h1n
          have hn_le : (n : ℕ) - 1 ≤ M := by
            have hle_M : (n : ℝ) ≤ (M : ℝ) := le_trans hn_lt.le (Nat.le_ceil _)
            have hle_nat : (n : ℕ) ≤ M := by exact_mod_cast hle_M
            omega
          refine ⟨(n : ℕ) - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          have hn_pos : 1 ≤ (n : ℕ) := n.2
          have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            rw [Nat.cast_sub hn_pos, Nat.cast_one]
            ring
          dsimp only
          rw [hcast, hn]
      have hrT : r ∈ T := hT.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, hsub⟩)
      obtain ⟨m, _, rfl⟩ := hrT
      refine Or.inr ⟨⟨m + 1, Nat.succ_pos m⟩, ?_⟩
      simp [Nat.cast_add]
  have hpre : concentricCircles = (fun z : ℂ ↦ ‖z‖) ⁻¹' S := rfl
  rw [hpre]
  exact hS.preimage continuous_norm

/-- Compactness of `concentricCircles`. -/
scoped instance instCompactSpaceConcentricCircles : CompactSpace concentricCircles :=
  isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_concentricCircles, isBounded_concentricCircles⟩)

private lemma concentric_exp_norm (k : ℤ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * ((‖z‖ - 1 : ℝ) : ℂ)) * z‖ =
      ‖z‖ := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * ((‖z‖ - 1 : ℝ) : ℂ) =
        ((2 * Real.pi * (k : ℝ) * (‖z‖ - 1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The `Multiplicative ℤ` rotation action on `concentricCircles`: fixes `‖z‖ = 1` and rotates
`‖z‖ = 1 + 1 / n` by `exp(2π i g / n)`. -/
noncomputable scoped instance instMulActionConcentricCircles :
    MulAction (Multiplicative ℤ) concentricCircles where
  smul g z :=
    ⟨Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) *
      ((‖z.1‖ - 1 : ℝ) : ℂ)) * z.1, by
      rcases mem_concentricCircles_iff.mp z.2 with h1 | ⟨n, hn⟩
      · exact mem_concentricCircles_iff.mpr
          (Or.inl ((concentric_exp_norm (Multiplicative.toAdd g) z.1).trans h1))
      · exact mem_concentricCircles_iff.mpr
          (Or.inr ⟨n, (concentric_exp_norm (Multiplicative.toAdd g) z.1).trans hn⟩)⟩
  one_smul z := by
    apply Subtype.ext
    change Complex.exp (2 * Real.pi * Complex.I *
        (((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) : ℂ) *
        ((‖z.1‖ - 1 : ℝ) : ℂ)) * z.1 = z.1
    rw [toAdd_one]
    simp
  mul_smul g h z := by
    apply Subtype.ext
    change Complex.exp (2 * Real.pi * Complex.I *
        (((Multiplicative.toAdd (g * h) : ℤ) : ℝ) : ℂ) * ((‖z.1‖ - 1 : ℝ) : ℂ)) * z.1 =
      Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) *
        ((‖Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd h : ℤ) : ℝ) : ℂ) *
          ((‖z.1‖ - 1 : ℝ) : ℂ)) * z.1‖ - 1 : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd h : ℤ) : ℝ) : ℂ) *
          ((‖z.1‖ - 1 : ℝ) : ℂ)) * z.1)
    rw [concentric_exp_norm, toAdd_mul, Int.cast_add]
    push_cast
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-- Explicit complex value of `((g • z : concentricCircles) : ℂ)`. -/
theorem coe_smul_concentricCircles (g : Multiplicative ℤ) (z : concentricCircles) :
    ((g • z : concentricCircles) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) *
        ((‖z.1‖ - 1 : ℝ) : ℂ)) * z.1 := by
  rfl

/-- Formula for `(g • z : ℂ)` on the inner unit circle `‖z‖ = 1`. -/
@[simp]
theorem concentricCircles_smul_of_norm_one (g : Multiplicative ℤ) {z : concentricCircles}
    (hz : ‖z.1‖ = 1) : ((g • z : concentricCircles) : ℂ) = z.1 := by
  rw [coe_smul_concentricCircles, hz]
  simp

/-- Formula for `(g • z : ℂ)` on the concentric circle `‖z‖ = 1 + 1 / n`. -/
theorem concentricCircles_smul_of_norm_inv (g : Multiplicative ℤ) {z : concentricCircles}
    {n : ℕ+} (hn : ‖z.1‖ = 1 + 1 / (n : ℝ)) :
    ((g • z : concentricCircles) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) / ((n : ℝ) : ℂ)) * z.1 := by
  rw [coe_smul_concentricCircles, hn, add_sub_cancel_left]
  congr 2
  push_cast
  ring

/-- Continuity of translations on `concentricCircles`. -/
scoped instance instContinuousConstSMulConcentricCircles :
    ContinuousConstSMul (Multiplicative ℤ) concentricCircles where
  continuous_const_smul g := by
    refine continuous_induced_rng.mpr ?_
    have heq : (Subtype.val ∘ fun x : concentricCircles ↦ g • x) =
        fun x : concentricCircles ↦
          Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) *
            ((‖x.1‖ - 1 : ℝ) : ℂ)) * x.1 :=
      funext (coe_smul_concentricCircles g)
    rw [heq]
    have hcont : Continuous fun w : ℂ ↦
        Complex.exp (2 * Real.pi * Complex.I * (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) *
          ((‖w‖ - 1 : ℝ) : ℂ)) * w :=
      (Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_norm.sub continuous_const))))).mul continuous_id
    exact hcont.comp continuous_subtype_val

/-- **Concentric Circles Pointwise Regular Recurrence (`main.tex:713-730`)**: every point of
`concentricCircles` is regularly recurrent under `Multiplicative ℤ`. -/
theorem isPointwiseRegularlyRecurrent_concentricCircles :
    IsPointwiseRegularlyRecurrent (Multiplicative ℤ) concentricCircles := by
  rw [isPointwiseRegularlyRecurrent_iff]
  intro z
  rw [isRegularlyRecurrent_iff]
  intro U _ hzU
  rcases mem_concentricCircles_iff.mp z.2 with h1 | ⟨n, hn⟩
  · refine ⟨⊤, inferInstance, fun g _ ↦ ?_⟩
    have hfix : g • z = z := Subtype.ext (concentricCircles_smul_of_norm_one g h1)
    rwa [hfix]
  · refine ⟨Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ)),
      finiteIndex_zpowers_multiplicative_int n n.2, fun g hg ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hfix : Multiplicative.ofAdd (n : ℤ) ^ k • z = z := by
      apply Subtype.ext
      rw [concentricCircles_smul_of_norm_inv _ hn, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
      have hn0 : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.2.ne'
      have hexp :
          2 * (Real.pi : ℂ) * Complex.I * (((k * (n : ℤ) : ℤ) : ℝ) : ℂ) / ((n : ℝ) : ℂ) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hn0]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rwa [hfix]

/-- **Concentric Circles Non-Equicontinuity (`main.tex:725-728`)**: the concentric circles action
is not equicontinuous. -/
theorem not_isEquicontinuous_concentricCircles :
    ¬ MulAction.IsEquicontinuous (Multiplicative ℤ) concentricCircles := by
  intro heq
  rw [MulAction.isEquicontinuous_iff] at heq
  let x₀ : concentricCircles := ⟨1, mem_concentricCircles_iff.mpr (Or.inl norm_one)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (heq x₀) 1 one_pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, 1 / (2 * (m : ℝ)) < δ := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨⟨N + 1, Nat.succ_pos N⟩, lt_of_le_of_lt ?_ hN⟩
    have h1 : ((N : ℝ) + 1) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le (by positivity) h1
  let n : ℕ+ := ⟨2 * (m : ℕ), Nat.mul_pos (by decide) m.2⟩
  have hn_pos : (0 : ℝ) ≤ 1 + 1 / (n : ℝ) := by positivity
  let x' : concentricCircles :=
    ⟨(1 + 1 / (n : ℝ) : ℝ), mem_concentricCircles_iff.mpr (Or.inr ⟨n, by
      rw [Complex.norm_real, Real.norm_of_nonneg hn_pos]⟩)⟩
  have hdist_lt : dist x' x₀ < δ := by
    rw [Subtype.dist_eq, Complex.dist_eq]
    have hsub : ((1 + 1 / (n : ℝ) : ℝ) : ℂ) - 1 = ((1 / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    change ‖((1 + 1 / (n : ℝ) : ℝ) : ℂ) - 1‖ < δ
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simpa [n, Nat.cast_mul, Nat.cast_ofNat] using hm
  let g : Multiplicative ℤ := Multiplicative.ofAdd (m : ℤ)
  have hdist_smul : dist (g • x') (g • x₀) < 1 := by
    rw [dist_comm]
    exact hδ x' hdist_lt g
  have hgx₀ : ((g • x₀ : concentricCircles) : ℂ) = 1 :=
    concentricCircles_smul_of_norm_one g norm_one
  have hgx' : ((g • x' : concentricCircles) : ℂ) = -((1 + 1 / (n : ℝ) : ℝ) : ℂ) := by
    rw [concentricCircles_smul_of_norm_inv g (n := n) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hn_pos])]
    have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast m.2.ne'
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * (((Multiplicative.toAdd g : ℤ) : ℝ) : ℂ) /
            ((n : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
      dsimp [g, n]
      push_cast
      field_simp [hm_ne]
    rw [hexp, Complex.exp_pi_mul_I]
    ring
  have hdist_ge : 1 ≤ dist (g • x') (g • x₀) := by
    rw [Subtype.dist_eq, Complex.dist_eq, hgx', hgx₀]
    have hneg : -((1 + 1 / (n : ℝ) : ℝ) : ℂ) - 1 = -(((2 + 1 / (n : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hneg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  exact not_lt_of_ge hdist_ge hdist_smul

/-- The concentric circles action is not uniformly equicontinuous. -/
theorem not_isUniformEquicontinuous_concentricCircles :
    ¬ MulAction.IsUniformEquicontinuous (Multiplicative ℤ) concentricCircles := fun h ↦
  not_isEquicontinuous_concentricCircles h.toIsEquicontinuous

/-- **Concentric Circles Non-Uniform Regular Recurrence (`main.tex:729`)**: the concentric
circles action is pointwise regularly recurrent
(`isPointwiseRegularlyRecurrent_concentricCircles`) but not uniformly regularly recurrent. -/
theorem not_isUniformlyRegularlyRecurrent_concentricCircles :
    ¬ IsUniformlyRegularlyRecurrent (Multiplicative ℤ) concentricCircles := fun h ↦
  not_isUniformEquicontinuous_concentricCircles h.isUniformEquicontinuous

end ConcentricCircles

/-! ### Section 4: Small Non-Odometer Subodometers of Cardinality 3 (`main.tex:1190-1201`) -/

section SmallNonOdometers

private lemma s3_swap01_not_normal :
    ¬ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).Normal := by
  intro hN
  have hfix : ∀ g ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1), g (2 : Fin 3) = 2 := by
    intro g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h2 : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
    rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, h2, one_zpow, one_mul]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
    · rw [h, zpow_zero]
      rfl
    · rw [h, zpow_one]
      decide
  exact (by decide : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 *
    (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) (2 : Fin 3)) ≠ 2)
    (hfix _ (hN.conj_mem _ (Subgroup.mem_zpowers _) (Equiv.swap 1 2)))

private lemma s3_swap01_quotient_card :
    Nat.card (Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 3 := by
  let Γ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hmem : ∀ x : Equiv.Perm (Fin 3),
      x ∈ Γ ↔ x = 1 ∨ x = Equiv.swap 0 1 := fun x ↦ by
    have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [one_mem _, Subgroup.mem_zpowers _]⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h]
  have hcardΓ : Nat.card Γ = 2 := by
    let e : Bool ≃ Γ :=
      { toFun := fun b ↦ if b then ⟨1, one_mem _⟩ else ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩
        invFun := fun x ↦ decide (x.1 = 1)
        left_inv b := by cases b <;> decide
        right_inv x := by
          rcases (hmem x.1).mp x.2 with h | h <;> apply Subtype.ext <;> simp [h] }
    rw [← Nat.card_congr e]
    simp
  have hmul := Subgroup.index_mul_card Γ
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hcardΓ, hcardG] at hmul
  rw [← Subgroup.index_eq_card]
  linarith

/-- **Small Non-Odometer Example 1 (`main.tex:1190-1194`)**: for any group `H`,
`G := H × Equiv.Perm (Fin 3)` and `Γ := ⊤ × ⟨(0 1)⟩` give a subodometer `(G ⧸ Γ, G)` of
cardinality `3` that is not an odometer. -/
theorem prodS3_subodometer_card_three_not_odometer (H : Type*) [Group H] :
    let G := H × Equiv.Perm (Fin 3)
    let Γ : Subgroup G := (⊤ : Subgroup H).prod (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
    Γ.FiniteIndex ∧ IsSubodometer G (G ⧸ Γ) ∧ Nat.card (G ⧸ Γ) = 3 ∧
      ¬ IsOdometer G (G ⧸ Γ) := by
  intro G Γ
  let Γ₀ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hΓ_eq : Γ = Subgroup.comap (MonoidHom.snd H (Equiv.Perm (Fin 3))) Γ₀ := by
    ext ⟨h, σ⟩
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨trivial, hx⟩⟩
  have hΓfi : Γ.FiniteIndex := hΓ_eq ▸ inferInstance
  have _ : Γ.FiniteIndex := hΓfi
  have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  have hcard : Nat.card (G ⧸ Γ) = 3 := by
    rw [hΓ_eq, quotient_card_comap_of_surjective _ Prod.snd_surjective Γ₀,
      s3_swap01_quotient_card]
  have hnn : ¬ Γ.Normal := by
    rw [hΓ_eq]
    exact not_normal_comap_of_surjective _ Prod.snd_surjective s3_swap01_not_normal
  refine ⟨hΓfi, isSubodometer_of_finite G (G ⧸ Γ), hcard, fun hodo ↦
    hnn ((isOdometer_quotient_iff_normal Γ).mp hodo)⟩

/-- **Small Non-Odometer Example 2 (`main.tex:1196-1201`)**: for `G := FreeGroup (Fin 2)` and the
epimorphism `φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)` sending `g₀ ↦ (0 1 2)` and
`g₁ ↦ (0 1)`, `Γ := φ⁻¹(⟨(0 1)⟩)` gives a subodometer `(G ⧸ Γ, G)` of cardinality `3` that is
not an odometer. -/
theorem freeGroup2_subodometer_card_three_not_odometer :
    let G := FreeGroup (Fin 2)
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let φ : G →* Equiv.Perm (Fin 3) := FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then c else s
    let Γ : Subgroup G := Subgroup.comap φ (Subgroup.zpowers s)
    Function.Surjective φ ∧ Γ.FiniteIndex ∧ IsSubodometer G (G ⧸ Γ) ∧ Nat.card (G ⧸ Γ) = 3 ∧
      ¬ IsOdometer G (G ⧸ Γ) := by
  intro G c s φ Γ
  have hφ0 : φ (FreeGroup.of 0) = c := by
    dsimp [φ]
    rw [FreeGroup.lift_apply_of]
    rfl
  have hφ1 : φ (FreeGroup.of 1) = s := by
    dsimp [φ]
    rw [FreeGroup.lift_apply_of]
    rfl
  have hsurj : Function.Surjective φ := by
    intro σ
    suffices h : σ ∈ φ.range from h
    have hle : Subgroup.closure {σ : Equiv.Perm (Fin 3) | σ.IsSwap} ≤ φ.range := by
      rw [Subgroup.closure_le]
      rintro τ ⟨a, b, hab, rfl⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨FreeGroup.of 1, hφ1⟩
      · refine ⟨FreeGroup.of 0 * FreeGroup.of 1, ?_⟩
        rw [map_mul, hφ0, hφ1]
        decide
      · rw [Equiv.swap_comm]
        exact ⟨FreeGroup.of 1, hφ1⟩
      · exact absurd rfl hab
      · refine ⟨(FreeGroup.of 1) * (FreeGroup.of 0), ?_⟩
        rw [map_mul, hφ1, hφ0]
        decide
      · rw [Equiv.swap_comm]
        refine ⟨FreeGroup.of 0 * FreeGroup.of 1, ?_⟩
        rw [map_mul, hφ0, hφ1]
        decide
      · rw [Equiv.swap_comm]
        refine ⟨(FreeGroup.of 1) * (FreeGroup.of 0), ?_⟩
        rw [map_mul, hφ1, hφ0]
        decide
      · exact absurd rfl hab
    exact hle (Equiv.Perm.closure_isSwap (α := Fin 3) ▸ Subgroup.mem_top σ)
  have hΓfi : Γ.FiniteIndex := inferInstance
  have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  have hcard : Nat.card (G ⧸ Γ) = 3 := by
    rw [quotient_card_comap_of_surjective φ hsurj (Subgroup.zpowers s), s3_swap01_quotient_card]
  have hnn : ¬ Γ.Normal := not_normal_comap_of_surjective φ hsurj s3_swap01_not_normal
  exact ⟨hsurj, hΓfi, isSubodometer_of_finite G (G ⧸ Γ), hcard, fun hodo ↦
    hnn ((isOdometer_quotient_iff_normal Γ).mp hodo)⟩

end SmallNonOdometers

/-! ### Section 5: Common-Factor and Disjointness Counterexamples (`main.tex:1527-1563`) -/

section CommonFactorExamples

/-- **Necessity of Conjugation in Common-Factor Criterion (`exa:noCommonFactorsCondition`,
`main.tex:1527-1533`)**: in `G := Equiv.Perm (Fin 3)`, `Γ := ⟨(0 1)⟩` and `Λ := ⟨(0 2)⟩` satisfy
`conjSubgroup Γ (1 2) = Λ`, `(G ⧸ Γ, G)` and `(G ⧸ Λ, G)` are conjugated, `Γ ⊔ Λ = ⊤`, and
yet they share a nontrivial common factor. -/
theorem exa_noCommonFactorsCondition.{u_z} :
    let G := Equiv.Perm (Fin 3)
    let Γ : Subgroup G := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let Λ : Subgroup G := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
    let g : G := Equiv.swap (1 : Fin 3) 2
    conjSubgroup Γ g = Λ ∧ AreConjugated G (G ⧸ Γ) (G ⧸ Λ) ∧ Γ ⊔ Λ = ⊤ ∧
      ¬ HasNoNontrivialCommonFactor.{u_z, 0, 0, 0} G (G ⧸ Γ) (G ⧸ Λ) := by
  intro G Γ Λ g
  have hconj : conjSubgroup Γ g = Λ := by
    have hconj_gen : g⁻¹ * Equiv.swap (0 : Fin 3) 2 * g = Equiv.swap 0 1 := by decide
    have hconj_gen' : g * Equiv.swap (0 : Fin 3) 1 * g⁻¹ = Equiv.swap 0 2 := by decide
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [mem_conjSubgroup_iff] at hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
      have hx' : x = g * ((Equiv.swap (0 : Fin 3) 1) ^ n) * g⁻¹ := by
        rw [hn]
        group
      rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul] at hx'
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
      · simp only [h, zpow_zero, mul_one, mul_inv_cancel] at hx'
        exact hx' ▸ Λ.one_mem
      · simp only [h, zpow_one, hconj_gen'] at hx'
        exact hx' ▸ Subgroup.mem_zpowers _
    · rw [Subgroup.zpowers_le, mem_conjSubgroup_iff, hconj_gen]
      exact Subgroup.mem_zpowers _
  have hAreConj : AreConjugated G (G ⧸ Γ) (G ⧸ Λ) := by
    have hstab :
        MulAction.stabilizer G (QuotientGroup.mk (s := Γ) g) =
          MulAction.stabilizer G (QuotientGroup.mk (s := Λ) 1) := by
      rw [MulAction.stabilizer_quotient]
      ext x
      rw [MulAction.mem_stabilizer_iff, ← hconj, mem_conjSubgroup_iff]
      change QuotientGroup.mk (s := Γ) (x * g) = QuotientGroup.mk g ↔ _
      rw [QuotientGroup.eq]
      constructor
      · intro hx
        have h1 : g⁻¹ * x * g = ((x * g)⁻¹ * g)⁻¹ := by group
        exact h1 ▸ Γ.inv_mem hx
      · intro hx
        have h1 : (x * g)⁻¹ * g = (g⁻¹ * x * g)⁻¹ := by group
        exact h1 ▸ Γ.inv_mem hx
    obtain ⟨ι, hι, _⟩ := (exists_conjugacy_iff_stabilizer_eq (QuotientGroup.mk (s := Γ) g)
      (QuotientGroup.mk (s := Λ) 1)).mpr hstab
    exact areConjugated_iff.mpr ⟨ι, isConjugacy_iff.mp hι⟩
  have hsup : Γ ⊔ Λ = ⊤ := by
    have h01 : Equiv.swap (0 : Fin 3) 1 ∈ Γ ⊔ Λ :=
      (le_sup_left : Γ ≤ Γ ⊔ Λ) (Subgroup.mem_zpowers _)
    have h02 : Equiv.swap (0 : Fin 3) 2 ∈ Γ ⊔ Λ :=
      (le_sup_right : Λ ≤ Γ ⊔ Λ) (Subgroup.mem_zpowers _)
    have h12 : Equiv.swap (1 : Fin 3) 2 ∈ Γ ⊔ Λ := by
      have heq : Equiv.swap (1 : Fin 3) 2 =
          Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 2 := by decide
      rw [heq]
      exact (Γ ⊔ Λ).mul_mem ((Γ ⊔ Λ).mul_mem h02 h01) h02
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap (α := Fin 3), Subgroup.closure_le]
    rintro σ ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | assumption | rwa [Equiv.swap_comm]
  have hnot : ¬ HasNoNontrivialCommonFactor.{u_z, 0, 0, 0} G (G ⧸ Γ) (G ⧸ Λ) := by
    intro h
    let _ : MulAction G (ULift.{u_z} (G ⧸ Λ)) :=
      { smul := fun x p ↦ ULift.up (x • p.down)
        one_smul := fun p ↦ congrArg ULift.up (one_smul G p.down)
        mul_smul := fun x y p ↦ congrArg ULift.up (mul_smul x y p.down) }
    have _ : ContinuousConstSMul G (ULift.{u_z} (G ⧸ Λ)) :=
      ⟨fun _ ↦ continuous_of_discreteTopology⟩
    have hL_u : AreConjugated G (G ⧸ Λ) (ULift.{u_z} (G ⧸ Λ)) :=
      areConjugated_iff.mpr ⟨Homeomorph.ulift.symm, fun _ _ ↦ rfl⟩
    have hsub := (hasNoNontrivialCommonFactor_iff.mp h) (ULift.{u_z} (G ⧸ Λ))
      (hAreConj.isFactorOf.trans hL_u.isFactorOf) hL_u.isFactorOf
    have hneq : QuotientGroup.mk (s := Λ) 1 ≠ QuotientGroup.mk (Equiv.swap 0 1) := by
      intro hq
      have hmem : (1 : G)⁻¹ * Equiv.swap 0 1 ∈ Λ := QuotientGroup.eq.mp hq
      rw [inv_one, one_mul] at hmem
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hsq : (Equiv.swap (0 : Fin 3) 2) ^ (2 : ℤ) = 1 := by decide
      rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul] at hn
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
      · rw [h0, zpow_zero] at hn
        exact (by decide : (1 : G) ≠ Equiv.swap 0 1) hn
      · rw [h1, zpow_one] at hn
        exact (by decide : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 1) hn
    exact hneq (congrArg ULift.down (hsub.elim (ULift.up _) (ULift.up _)))
  exact ⟨hconj, hAreConj, hsup, hnot⟩

/-- The `4`-cycle `r = (0 1 2 3)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def dihedralR : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The reflection `s = (0 1)(2 3)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def dihedralS : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def dihedralElements : Finset (Equiv.Perm (Fin 4)) :=
  {1, dihedralR, dihedralR ^ 2, dihedralR ^ 3,
   dihedralS, dihedralS * dihedralR, dihedralS * dihedralR ^ 2, dihedralS * dihedralR ^ 3}

/-- The dihedral subgroup `D_4 = ⟨r, s⟩ ≤ Equiv.Perm (Fin 4)` of order `8`. -/
@[expose] def dihedralD4 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure {dihedralR, dihedralS}

/-- Definitional unfolding of `dihedralD4`. -/
theorem dihedralD4_def :
    dihedralD4 = Subgroup.closure {dihedralR, dihedralS} := by rfl

private lemma mem_dihedralD4_iff (x : Equiv.Perm (Fin 4)) :
    x ∈ dihedralD4 ↔ x ∈ dihedralElements := by
  let H : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := (dihedralElements : Set (Equiv.Perm (Fin 4)))
      one_mem' := by decide
      mul_mem' := by
        intro a b ha hb
        exact (by decide : ∀ u ∈ dihedralElements, ∀ v ∈ dihedralElements,
          u * v ∈ dihedralElements) a ha b hb
      inv_mem' := by
        intro a ha
        exact (by decide : ∀ u ∈ dihedralElements, u⁻¹ ∈ dihedralElements) a ha }
  have hle1 : dihedralD4 ≤ H := Subgroup.closure_le H |>.mpr <| by
    rintro y (rfl | rfl)
    · exact (by decide : dihedralR ∈ dihedralElements)
    · exact (by decide : dihedralS ∈ dihedralElements)
  have hr : dihedralR ∈ dihedralD4 := Subgroup.subset_closure (by simp)
  have hs : dihedralS ∈ dihedralD4 := Subgroup.subset_closure (by simp)
  have hle2 : (dihedralElements : Set (Equiv.Perm (Fin 4))) ⊆ (dihedralD4 : Set _) := by
    intro y hy
    change y ∈ dihedralElements at hy
    simp only [dihedralElements, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dihedralD4.one_mem
    · exact hr
    · exact dihedralD4.pow_mem hr 2
    · exact dihedralD4.pow_mem hr 3
    · exact hs
    · exact dihedralD4.mul_mem hs hr
    · exact dihedralD4.mul_mem hs (dihedralD4.pow_mem hr 2)
    · exact dihedralD4.mul_mem hs (dihedralD4.pow_mem hr 3)
  exact ⟨fun hx ↦ hle1 hx, fun hx ↦ hle2 hx⟩

/-- `dihedralD4` has cardinality `8`. -/
theorem natCard_dihedralD4 : Nat.card dihedralD4 = 8 := by
  have hcard : dihedralElements.card = 8 := by decide
  let e : dihedralD4 ≃ dihedralElements :=
    { toFun := fun x ↦ ⟨x.1, (mem_dihedralD4_iff x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_dihedralD4_iff x.1).mpr x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

private lemma exa_d4_sup_eq_top (g : dihedralD4) :
    let rElem : dihedralD4 := ⟨dihedralR, Subgroup.subset_closure (by simp)⟩
    let sElem : dihedralD4 := ⟨dihedralS, Subgroup.subset_closure (by simp)⟩
    let Γ : Subgroup dihedralD4 := Subgroup.zpowers sElem
    let Λ : Subgroup dihedralD4 := Subgroup.zpowers (rElem * sElem)
    conjSubgroup Λ g ⊔ Γ = ⊤ := by
  intro rElem sElem Γ Λ
  have hs_mem : sElem ∈ conjSubgroup Λ g ⊔ Γ :=
    (le_sup_right : Γ ≤ conjSubgroup Λ g ⊔ Γ) (Subgroup.mem_zpowers sElem)
  have hrs_mem : g * (rElem * sElem) * g⁻¹ ∈ conjSubgroup Λ g ⊔ Γ := by
    refine (le_sup_left : conjSubgroup Λ g ≤ conjSubgroup Λ g ⊔ Γ) ?_
    rw [mem_conjSubgroup_iff]
    have h1 : g⁻¹ * (g * (rElem * sElem) * g⁻¹) * g = rElem * sElem := by group
    rw [h1]
    exact Subgroup.mem_zpowers _
  have hr_mem : rElem ∈ conjSubgroup Λ g ⊔ Γ := by
    have hg : g.1 ∈ dihedralElements := (mem_dihedralD4_iff g.1).mp g.2
    have hor : g * (rElem * sElem) * g⁻¹ * sElem = rElem ∨
        sElem * (g * (rElem * sElem) * g⁻¹) = rElem := by
      have hdec : ∀ u ∈ dihedralElements,
          (u * (dihedralR * dihedralS) * u⁻¹ * dihedralS = dihedralR) ∨
          (dihedralS * (u * (dihedralR * dihedralS) * u⁻¹) = dihedralR) := by decide
      rcases hdec g.1 hg with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    rcases hor with h | h
    · exact h ▸ (conjSubgroup Λ g ⊔ Γ).mul_mem hrs_mem hs_mem
    · exact h ▸ (conjSubgroup Λ g ⊔ Γ).mul_mem hs_mem hrs_mem
  rw [eq_top_iff]
  intro x _
  have hle : dihedralD4 ≤ Subgroup.map dihedralD4.subtype (conjSubgroup Λ g ⊔ Γ) := by
    change Subgroup.closure {dihedralR, dihedralS} ≤ _
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact ⟨rElem, hr_mem, rfl⟩
    · exact ⟨sElem, hs_mem, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.ext hyx
  rwa [← this]

/-- **Non-Disjoint Subodometers Without Common Factors (`exa:subodometersNoCommonFactors`,
`main.tex:1537-1557`)**: in `dihedralD4`, `Γ := ⟨s⟩` and `Λ := ⟨r * s⟩` satisfy
`¬ MulAction.AreDisjoint dihedralD4 (dihedralD4 ⧸ Γ) (dihedralD4 ⧸ Λ)` and yet
`HasNoNontrivialCommonFactor.{u_z, 0, 0, 0} dihedralD4 (dihedralD4 ⧸ Γ) (dihedralD4 ⧸ Λ)`. -/
theorem exa_subodometersNoCommonFactors.{u_z} :
    let rElem : dihedralD4 := ⟨dihedralR, Subgroup.subset_closure (by simp)⟩
    let sElem : dihedralD4 := ⟨dihedralS, Subgroup.subset_closure (by simp)⟩
    let Γ : Subgroup dihedralD4 := Subgroup.zpowers sElem
    let Λ : Subgroup dihedralD4 := Subgroup.zpowers (rElem * sElem)
    Nat.card dihedralD4 = 8 ∧
      ¬ MulAction.AreDisjoint dihedralD4 (dihedralD4 ⧸ Γ) (dihedralD4 ⧸ Λ) ∧
      (∀ g : dihedralD4, conjSubgroup Λ g ⊔ Γ = ⊤) ∧
      HasNoNontrivialCommonFactor.{u_z, 0, 0, 0}
        dihedralD4 (dihedralD4 ⧸ Γ) (dihedralD4 ⧸ Λ) := by
  intro rElem sElem Γ Λ
  have hnot_disj : ¬ MulAction.AreDisjoint dihedralD4 (dihedralD4 ⧸ Γ) (dihedralD4 ⧸ Λ) := by
    rw [areDisjoint_quotient_iff]
    intro huniv
    have hr_mem : rElem ∈ (Γ : Set dihedralD4) * (Λ : Set dihedralD4) :=
      huniv ▸ Set.mem_univ rElem
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hr_mem
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have hs2 : sElem ^ (2 : ℤ) = 1 := Subtype.ext (by decide : dihedralS ^ (2 : ℤ) = 1)
    have hrs2 : (rElem * sElem) ^ (2 : ℤ) = 1 :=
      Subtype.ext (by decide : (dihedralR * dihedralS) ^ (2 : ℤ) = 1)
    have ha_or : sElem ^ m = 1 ∨ sElem ^ m = sElem := by
      rw [← Int.mul_ediv_add_emod m 2, zpow_add, zpow_mul, hs2, one_zpow, one_mul]
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h <;> simp [h]
    have hb_or : (rElem * sElem) ^ n = 1 ∨ (rElem * sElem) ^ n = rElem * sElem := by
      rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hrs2, one_zpow, one_mul]
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h]
    have hval := congrArg Subtype.val hab
    rcases ha_or with ha1 | ha1 <;> rcases hb_or with hb1 | hb1
    · rw [ha1, hb1] at hval; revert hval; decide
    · rw [ha1, hb1] at hval; revert hval; decide
    · rw [ha1, hb1] at hval; revert hval; decide
    · rw [ha1, hb1] at hval; revert hval; decide
  have hsup : ∀ g : dihedralD4, conjSubgroup Λ g ⊔ Γ = ⊤ := exa_d4_sup_eq_top
  refine ⟨natCard_dihedralD4, hnot_disj, hsup, ?_⟩
  refine (hasNoNontrivialCommonFactor_congr AreConjugated.refl AreConjugated.refl).mp ?_
  rw [hasNoNontrivialCommonFactor_iff]
  intro Z _ _ _ _ _ h1 h2
  exact (hasNoNontrivialCommonFactor_iff.mp
    (hasNoNontrivialCommonFactor_quotient_of_forall_sup_eq_top Λ Γ hsup)) Z h2 h1

/-- **Arbitrary-Group Lift of `exa:noCommonFactorsCondition` (`main.tex:1559-1563`)**: for any
(in particular infinite) group `H`, `G := H × Equiv.Perm (Fin 3)` with `Γ' := ⊤ × ⟨(0 1)⟩` and
`Λ' := ⊤ × ⟨(0 2)⟩` exhibits the same phenomenon. -/
theorem rem_infiniteGroup_noCommonFactorsCondition.{u_z, u_h} (H : Type u_h) [Group H] :
    let G := H × Equiv.Perm (Fin 3)
    let Γ' : Subgroup G := (⊤ : Subgroup H).prod (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
    let Λ' : Subgroup G := (⊤ : Subgroup H).prod (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2))
    conjSubgroup Γ' ((1 : H), Equiv.swap (1 : Fin 3) 2) = Λ' ∧
      AreConjugated G (G ⧸ Γ') (G ⧸ Λ') ∧ Γ' ⊔ Λ' = ⊤ ∧
      ¬ HasNoNontrivialCommonFactor.{u_z, u_h, u_h, u_h} G (G ⧸ Γ') (G ⧸ Λ') := by
  intro G Γ' Λ'
  let S3 := Equiv.Perm (Fin 3)
  let Γ₀ : Subgroup S3 := Subgroup.zpowers (Equiv.swap 0 1)
  let Λ₀ : Subgroup S3 := Subgroup.zpowers (Equiv.swap 0 2)
  let g₀ : S3 := Equiv.swap 1 2
  obtain ⟨hconj0, _, hsup0, _⟩ := exa_noCommonFactorsCondition.{0}
  have hΓ_eq : Γ' = Subgroup.comap (MonoidHom.snd H S3) Γ₀ := by
    ext ⟨h, σ⟩
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨trivial, hx⟩⟩
  have hΛ_eq : Λ' = Subgroup.comap (MonoidHom.snd H S3) Λ₀ := by
    ext ⟨h, σ⟩
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨trivial, hx⟩⟩
  have hconj : conjSubgroup Γ' ((1 : H), g₀) = Λ' := by
    ext ⟨h, σ⟩
    rw [mem_conjSubgroup_iff, hΓ_eq, hΛ_eq, Subgroup.mem_comap, Subgroup.mem_comap]
    change g₀⁻¹ * σ * g₀ ∈ Γ₀ ↔ σ ∈ Λ₀
    have h0 := SetLike.ext_iff.mp hconj0 σ
    rw [mem_conjSubgroup_iff] at h0
    exact h0
  have hsup : Γ' ⊔ Λ' = ⊤ := by
    let ι : S3 →* G := MonoidHom.inr H S3
    have hle : Γ₀ ⊔ Λ₀ ≤ Subgroup.comap ι (Γ' ⊔ Λ') := by
      refine sup_le ?_ ?_
      · intro σ hσ
        exact (le_sup_left : Γ' ≤ Γ' ⊔ Λ') (⟨trivial, hσ⟩ : ((1 : H), σ) ∈ Γ')
      · intro σ hσ
        exact (le_sup_right : Λ' ≤ Γ' ⊔ Λ') (⟨trivial, hσ⟩ : ((1 : H), σ) ∈ Λ')
    rw [eq_top_iff]
    rintro ⟨h, σ⟩ _
    have h1 : ((h, (1 : S3)) : G) ∈ Γ' := ⟨trivial, one_mem _⟩
    have h2 : ((1 : H), σ) ∈ Γ' ⊔ Λ' := hle (hsup0 ▸ Subgroup.mem_top σ)
    have hprod : (h, σ) = ((h, (1 : S3)) : G) * ((1 : H), σ) := by simp
    rw [hprod]
    exact (Γ' ⊔ Λ').mul_mem ((le_sup_left : Γ' ≤ Γ' ⊔ Λ') h1) h2
  have hAreConj : AreConjugated G (G ⧸ Γ') (G ⧸ Λ') := by
    have _ : Γ'.FiniteIndex := hΓ_eq ▸ inferInstance
    have _ : Λ'.FiniteIndex := hΛ_eq ▸ inferInstance
    have _ : Finite (G ⧸ Γ') := Subgroup.fintypeQuotientOfFiniteIndex.finite
    have _ : Finite (G ⧸ Λ') := Subgroup.fintypeQuotientOfFiniteIndex.finite
    have hstab :
        MulAction.stabilizer G (QuotientGroup.mk (s := Γ') ((1 : H), g₀)) =
          MulAction.stabilizer G (QuotientGroup.mk (s := Λ') 1) := by
      rw [MulAction.stabilizer_quotient]
      ext x
      rw [MulAction.mem_stabilizer_iff, ← hconj, mem_conjSubgroup_iff]
      change QuotientGroup.mk (s := Γ') (x * ((1 : H), g₀)) =
        QuotientGroup.mk ((1 : H), g₀) ↔ _
      rw [QuotientGroup.eq]
      constructor
      · intro hx
        have h1 : ((1 : H), g₀)⁻¹ * x * ((1 : H), g₀) =
            ((x * ((1 : H), g₀))⁻¹ * ((1 : H), g₀))⁻¹ := by group
        exact h1 ▸ Γ'.inv_mem hx
      · intro hx
        have h1 : (x * ((1 : H), g₀))⁻¹ * ((1 : H), g₀) =
            (((1 : H), g₀)⁻¹ * x * ((1 : H), g₀))⁻¹ := by group
        exact h1 ▸ Γ'.inv_mem hx
    obtain ⟨ι, hι, _⟩ := (exists_conjugacy_iff_stabilizer_eq
      (QuotientGroup.mk (s := Γ') ((1 : H), g₀)) (QuotientGroup.mk (s := Λ') 1)).mpr hstab
    exact areConjugated_iff.mpr ⟨ι, isConjugacy_iff.mp hι⟩
  have hnot : ¬ HasNoNontrivialCommonFactor.{u_z, u_h, u_h, u_h} G (G ⧸ Γ') (G ⧸ Λ') := by
    intro h
    let _ : MulAction G (ULift.{u_z} (S3 ⧸ Λ₀)) :=
      { smul := fun x p ↦ ULift.up (x.2 • p.down)
        one_smul := fun p ↦ congrArg ULift.up (one_smul S3 p.down)
        mul_smul := fun x y p ↦ congrArg ULift.up (mul_smul x.2 y.2 p.down) }
    have _ : ContinuousConstSMul G (ULift.{u_z} (S3 ⧸ Λ₀)) :=
      ⟨fun _ ↦ continuous_of_discreteTopology⟩
    let π : G ⧸ Λ' → ULift.{u_z} (S3 ⧸ Λ₀) :=
      Quotient.lift (fun x : G ↦ ULift.up (QuotientGroup.mk (s := Λ₀) x.2)) fun a b hab ↦ by
        congr 1
        apply QuotientGroup.eq.mpr
        have hmem : a⁻¹ * b ∈ Λ' := QuotientGroup.eq.mp (Quotient.sound hab)
        rw [hΛ_eq, Subgroup.mem_comap] at hmem
        exact hmem
    have hL_u : IsFactorOf G (G ⧸ Λ') (ULift.{u_z} (S3 ⧸ Λ₀)) := by
      refine isFactorOf_iff.mpr ⟨π, isFactorMap_iff.mpr ⟨continuous_of_discreteTopology, ?_, ?_⟩⟩
      · rintro ⟨q⟩
        induction q using Quotient.inductionOn with
        | h σ => exact ⟨QuotientGroup.mk ((1 : H), σ), rfl⟩
      · intro x q
        induction q using Quotient.inductionOn with
        | h y => rfl
    have hsub := (hasNoNontrivialCommonFactor_iff.mp h) (ULift.{u_z} (S3 ⧸ Λ₀))
      (hAreConj.isFactorOf.trans hL_u) hL_u
    have hneq : QuotientGroup.mk (s := Λ₀) 1 ≠ QuotientGroup.mk (Equiv.swap 0 1) := by
      intro hq
      have hmem : (1 : S3)⁻¹ * Equiv.swap 0 1 ∈ Λ₀ := QuotientGroup.eq.mp hq
      rw [inv_one, one_mul] at hmem
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hsq : (Equiv.swap (0 : Fin 3) 2) ^ (2 : ℤ) = 1 := by decide
      rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul] at hn
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
      · rw [h0, zpow_zero] at hn
        exact (by decide : (1 : S3) ≠ Equiv.swap 0 1) hn
      · rw [h1, zpow_one] at hn
        exact (by decide : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 1) hn
    exact hneq (congrArg ULift.down (hsub.elim (ULift.up _) (ULift.up _)))
  exact ⟨hconj, hAreConj, hsup, hnot⟩

/-- **Arbitrary-Group Lift of `exa:subodometersNoCommonFactors` (`main.tex:1559-1563`)**: for
any (in particular infinite) group `H`, `G := H × dihedralD4` with `Γ' := ⊤ × ⟨s⟩` and
`Λ' := ⊤ × ⟨r * s⟩` yields non-disjoint subodometers sharing no nontrivial common factor. -/
theorem rem_infiniteGroup_subodometersNoCommonFactors.{u_z, u_h} (H : Type u_h) [Group H] :
    let G := H × dihedralD4
    let rElem : dihedralD4 := ⟨dihedralR, Subgroup.subset_closure (by simp)⟩
    let sElem : dihedralD4 := ⟨dihedralS, Subgroup.subset_closure (by simp)⟩
    let Γ' : Subgroup G := (⊤ : Subgroup H).prod (Subgroup.zpowers sElem)
    let Λ' : Subgroup G := (⊤ : Subgroup H).prod (Subgroup.zpowers (rElem * sElem))
    ¬ MulAction.AreDisjoint G (G ⧸ Γ') (G ⧸ Λ') ∧
      (∀ g : G, conjSubgroup Λ' g ⊔ Γ' = ⊤) ∧
      HasNoNontrivialCommonFactor.{u_z, u_h, u_h, u_h} G (G ⧸ Γ') (G ⧸ Λ') := by
  intro G rElem sElem Γ' Λ'
  let Γ₀ : Subgroup dihedralD4 := Subgroup.zpowers sElem
  let Λ₀ : Subgroup dihedralD4 := Subgroup.zpowers (rElem * sElem)
  obtain ⟨_, hnot0, hsup0, _⟩ := exa_subodometersNoCommonFactors.{0}
  have hΓ_eq : Γ' = Subgroup.comap (MonoidHom.snd H dihedralD4) Γ₀ := by
    ext ⟨h, d⟩
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨trivial, hx⟩⟩
  have hΛ_eq : Λ' = Subgroup.comap (MonoidHom.snd H dihedralD4) Λ₀ := by
    ext ⟨h, d⟩
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨trivial, hx⟩⟩
  have _ : Γ'.FiniteIndex := hΓ_eq ▸ inferInstance
  have _ : Λ'.FiniteIndex := hΛ_eq ▸ inferInstance
  have hnot_disj : ¬ MulAction.AreDisjoint G (G ⧸ Γ') (G ⧸ Λ') := by
    rw [areDisjoint_quotient_iff]
    intro huniv
    apply hnot0
    rw [areDisjoint_quotient_iff]
    refine Set.eq_univ_of_forall fun d ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp (huniv ▸ Set.mem_univ ((1 : H), d))
    exact Set.mem_mul.mpr ⟨a.2, ha.2, b.2, hb.2, congrArg Prod.snd hab⟩
  have hsup : ∀ g : G, conjSubgroup Λ' g ⊔ Γ' = ⊤ := by
    rintro ⟨g₁, g₂⟩
    let ι : dihedralD4 →* G := MonoidHom.inr H dihedralD4
    have hle : conjSubgroup Λ₀ g₂ ⊔ Γ₀ ≤ Subgroup.comap ι (conjSubgroup Λ' (g₁, g₂) ⊔ Γ') := by
      refine sup_le ?_ ?_
      · intro d hd
        refine (le_sup_left : conjSubgroup Λ' (g₁, g₂) ≤ conjSubgroup Λ' (g₁, g₂) ⊔ Γ') ?_
        rw [mem_conjSubgroup_iff] at hd ⊢
        exact ⟨trivial, hd⟩
      · intro d hd
        exact (le_sup_right : Γ' ≤ conjSubgroup Λ' (g₁, g₂) ⊔ Γ')
          (⟨trivial, hd⟩ : ((1 : H), d) ∈ Γ')
    rw [eq_top_iff]
    rintro ⟨h, d⟩ _
    have h1 : ((h, (1 : dihedralD4)) : G) ∈ Γ' := ⟨trivial, one_mem _⟩
    have h2 : ((1 : H), d) ∈ conjSubgroup Λ' (g₁, g₂) ⊔ Γ' :=
      hle (hsup0 g₂ ▸ Subgroup.mem_top d)
    have hprod : (h, d) = ((h, (1 : dihedralD4)) : G) * ((1 : H), d) := by simp
    rw [hprod]
    exact (conjSubgroup Λ' (g₁, g₂) ⊔ Γ').mul_mem
      ((le_sup_right : Γ' ≤ conjSubgroup Λ' (g₁, g₂) ⊔ Γ') h1) h2
  refine ⟨hnot_disj, hsup, ?_⟩
  refine (hasNoNontrivialCommonFactor_congr AreConjugated.refl AreConjugated.refl).mp ?_
  rw [hasNoNontrivialCommonFactor_iff]
  intro Z _ _ _ _ _ h1 h2
  exact (hasNoNontrivialCommonFactor_iff.mp
    (hasNoNontrivialCommonFactor_quotient_of_forall_sup_eq_top Λ' Γ' hsup)) Z h2 h1

end CommonFactorExamples

/-! ### Section 6: Connected Spaces and Sturmian Subshifts (`main.tex:1795-1806`) -/

section ConnectedAndSturmian

/-- **Connected Maximal Equicontinuous Factor (`main.tex:1795-1796`)**: if `X` is a connected
compact Hausdorff `G`-space, then `MaximalEquicontinuousFactor G X` is connected. -/
theorem connectedSpace_maximalEquicontinuousFactor (G X : Type*) [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] [MulAction G X] :
    ConnectedSpace (MulAction.MaximalEquicontinuousFactor G X) :=
  (MulAction.surjective_maximalEquicontinuousFactorMk G X).connectedSpace
    (MulAction.continuous_maximalEquicontinuousFactorMk G X)

/-- Every minimal action `(X, G)` on a connected compact Hausdorff space is disjoint from every
subodometer `(Y, G)`. -/
theorem areDisjoint_of_connectedSpace_subodometer {G X Y : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] [UniformSpace Y] [MulAction G Y] (hY : IsSubodometer G Y) :
    MulAction.AreDisjoint G X Y :=
  areDisjoint_of_connectedSpace_maximalEquicontinuousFactor hY
    (connectedSpace_maximalEquicontinuousFactor G X)

/-- **Irrational Circle Rotation Disjointness (`main.tex:1797`)**: for `Irrational α`, the
rotation action on `AddCircle (1 : ℝ)` is disjoint from every subodometer. -/
theorem areDisjoint_irrationalCircleRotation_subodometer {α : ℝ} (hα : Irrational α)
    {Y : Type*} [UniformSpace Y] [MulAction (Multiplicative ℤ) Y]
    (hY : IsSubodometer (Multiplicative ℤ) Y) :
    let _ := (circleRotationAction α).toSMul
    MulAction.AreDisjoint (Multiplicative ℤ) (AddCircle (1 : ℝ)) Y := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let _ := circleRotationAction α
  have _ := continuousConstSMul_circleRotationAction α
  have _ := isMinimal_irrationalCircleRotation hα
  exact areDisjoint_of_connectedSpace_subodometer hY

/-- Canonical `Multiplicative ℤ`-shift action on `sturmianSubshift α`:
`g • z = (sturmianSubshift α).restrictShift (Multiplicative.toAdd g) z`. -/
noncomputable scoped instance instMulActionSturmianSubshift (α : ℝ) :
    MulAction (Multiplicative ℤ) (sturmianSubshift α) where
  smul g z := (sturmianSubshift α).restrictShift (Multiplicative.toAdd g) z
  one_smul z := (sturmianSubshift α).restrictShift_zero z
  mul_smul g h z := by
    change (sturmianSubshift α).restrictShift (Multiplicative.toAdd (g * h)) z =
      (sturmianSubshift α).restrictShift (Multiplicative.toAdd g)
        ((sturmianSubshift α).restrictShift (Multiplicative.toAdd h) z)
    rw [toAdd_mul, add_comm, Subshift.restrictShift_add]

/-- Continuity of shift translations on `sturmianSubshift α`. -/
scoped instance instContinuousConstSMulSturmianSubshift (α : ℝ) :
    ContinuousConstSMul (Multiplicative ℤ) (sturmianSubshift α) where
  continuous_const_smul g :=
    (sturmianSubshift α).continuous_restrictShift (Multiplicative.toAdd g)

/-- For irrational `α ∈ (0, 1)`, `sturmianSubshift α` is minimal under `Multiplicative ℤ`. -/
theorem isMinimal_sturmianSubshift {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    MulAction.IsMinimal (Multiplicative ℤ) (sturmianSubshift α) := by
  obtain ⟨_, hdense⟩ := (isMinimalSubset_univ_iff
    ((sturmianSubshift α).continuous_restrictShift (1 : ℤ))).mp
    (isMinimalSubset_sturmianSubshift hα hα_irr)
  refine ⟨fun x ↦ (hdense x).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨Multiplicative.ofAdd (n : ℤ), ?_⟩
  induction n with
  | zero =>
    change (Multiplicative.ofAdd (0 : ℤ)) • x = x
    exact one_smul (Multiplicative ℤ) x
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', ← ih]
    apply Subtype.ext
    change shift ((k + 1 : ℕ) : ℤ) x.1 = shift 1 (shift (k : ℤ) x.1)
    rw [← shift_add, Nat.cast_add, Nat.cast_one, add_comm]

/-- For irrational `α ∈ (0, 1)`, `sturmianSubshift α` has no isolated points (every point has a
nontrivial punctured neighborhood filter) and is a totally disconnected infinite compact Hausdorff
minimal action (a Cantor space). -/
theorem no_isolated_points_sturmianSubshift {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    CompactSpace (sturmianSubshift α) ∧ T2Space (sturmianSubshift α) ∧
      TotallyDisconnectedSpace (sturmianSubshift α) ∧ Infinite (sturmianSubshift α) ∧
      ∀ z : sturmianSubshift α, (𝓝[≠] z).NeBot := by
  have hinf : Infinite (sturmianSubshift α) := infinite_sturmianSubshift hα hα_irr
  have hmin : MulAction.IsMinimal (Multiplicative ℤ) (sturmianSubshift α) :=
    isMinimal_sturmianSubshift hα hα_irr
  refine ⟨inferInstance, inferInstance, inferInstance, hinf, fun z ↦ ?_⟩
  by_contra hnot
  rw [not_neBot, ← isOpen_singleton_iff_punctured_nhds] at hnot
  have hdisc : DiscreteTopology (sturmianSubshift α) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun w ↦ ?_
    obtain ⟨u, ⟨g, rfl⟩, hu⟩ := (hmin.dense_orbit w).exists_mem_open hnot ⟨z, rfl⟩
    have hgw' : g • w = z := Set.mem_singleton_iff.mp hu
    have hpre : ({w} : Set (sturmianSubshift α)) =
        (fun y : sturmianSubshift α ↦ g • y) ⁻¹' {z} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact hgw'
      · intro hy
        calc
          y = g⁻¹ • (g • y) := (inv_smul_smul g y).symm
          _ = g⁻¹ • (g • w) := by rw [hy, hgw']
          _ = w := inv_smul_smul g w
    rw [hpre]
    exact hnot.preimage (continuous_const_smul g)
  have _ : Finite (sturmianSubshift α) := finite_of_compact_of_discrete
  exact not_finite (sturmianSubshift α)

private lemma sturmianPhaseMap_smul {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    (g : Multiplicative ℤ) (z : sturmianSubshift α) :
    let _ := (circleRotationAction α).toSMul
    sturmianPhaseMap α (g • z) = g • sturmianPhaseMap α z := by
  let _ := (circleRotationAction α).toSMul
  set t := sturmianPhaseMap α z
  rcases sturmianPhaseMap_spec hα hα_irr z with hz | hz
  · have hshift : g • z =
        ⟨sturmianCircleLower α (t + (Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ))),
          sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := by
      apply Subtype.ext
      change shift (Multiplicative.toAdd g) z.1 = _
      rw [hz, sturmianCircleLower_shift]
    rw [hshift, sturmianPhaseMap_lower hα hα_irr]
    rfl
  · have hshift : g • z =
        ⟨sturmianCircleUpper α (t + (Multiplicative.toAdd g : ℤ) • (α : AddCircle (1 : ℝ))),
          sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := by
      apply Subtype.ext
      change shift (Multiplicative.toAdd g) z.1 = _
      rw [hz, sturmianCircleUpper_shift]
    rw [hshift, sturmianPhaseMap_upper hα hα_irr]
    rfl

private lemma sturmian_pair_eq_of_ne_zero_one {α : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    sturmianCircleLower α 0 n = sturmianCircleUpper α 0 n := by
  rw [← AddCircle.coe_zero, sturmianCircleLower_coe, sturmianCircleUpper_coe,
    sturmianSeq_apply, sturmianUpperSeq_apply, zero_add]
  have hfr_ne0 : Int.fract ((n : ℝ) * α) ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hrat : α = ((m : ℚ) / (n : ℚ) : ℚ) := by
      have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      push_cast
      rw [eq_div_iff hn_ne]
      linarith [hm]
    exact hα_irr ⟨(m : ℚ) / (n : ℚ), hrat.symm⟩
  have hfr_neα : Int.fract ((n : ℝ) * α) ≠ α := by
    intro hα_eq
    have hcoe : ((n : ℝ) * α - α : ℝ) = (Int.floor ((n : ℝ) * α) : ℝ) := by
      have hfl := Int.floor_add_fract ((n : ℝ) * α)
      linarith
    have hrat : α = ((Int.floor ((n : ℝ) * α) : ℚ) / ((n - 1 : ℤ) : ℚ) : ℚ) := by
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn1)
      push_cast
      rw [eq_div_iff hn1_ne]
      linarith [hcoe]
    exact hα_irr ⟨_, hrat.symm⟩
  have hfr_pos : 0 < Int.fract ((n : ℝ) * α) :=
    lt_of_le_of_ne (Int.fract_nonneg _) hfr_ne0.symm
  by_cases hlt : Int.fract ((n : ℝ) * α) < α
  · simp [hfr_pos, hlt, hlt.le]
  · have hle : ¬ Int.fract ((n : ℝ) * α) ≤ α := fun hle ↦ hlt (lt_of_le_of_ne hle hfr_neα)
    simp [hlt, hle]

/-- **Maximal Equicontinuous Factor of the Sturmian Subshift (`main.tex:1804-1806`)**: for
irrational `α ∈ (0, 1)`, the maximal equicontinuous factor of
`(sturmianSubshift α, Multiplicative ℤ)` is conjugated to the irrational circle rotation
`(AddCircle (1 : ℝ), Multiplicative ℤ)`. -/
theorem areConjugated_maximalEquicontinuousFactor_sturmianSubshift {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    let _ := (circleRotationAction α).toSMul
    AreConjugated (Multiplicative ℤ)
      (MulAction.MaximalEquicontinuousFactor (Multiplicative ℤ) (sturmianSubshift α))
      (AddCircle (1 : ℝ)) := by
  let _ := circleRotationAction α
  have _ := isUniformEquicontinuous_circleRotationAction α
  have hπc : Continuous (sturmianPhaseMap α) := continuous_sturmianPhaseMap hα hα_irr
  have hπs : Function.Surjective (sturmianPhaseMap α) := surjective_sturmianPhaseMap hα hα_irr
  have hπeq : ∀ (g : Multiplicative ℤ) (z : sturmianSubshift α),
      sturmianPhaseMap α (g • z) = g • sturmianPhaseMap α z :=
    sturmianPhaseMap_smul hα hα_irr
  let lift := MulAction.maximalEquicontinuousFactorLift hπc hπeq
  have hlift_c : Continuous lift := MulAction.continuous_maximalEquicontinuousFactorLift hπc hπeq
  have hlift_s : Function.Surjective lift :=
    MulAction.surjective_maximalEquicontinuousFactorLift hπc hπs hπeq
  have hlift_eq : ∀ (g : Multiplicative ℤ)
      (q : MulAction.MaximalEquicontinuousFactor (Multiplicative ℤ) (sturmianSubshift α)),
      lift (g • q) = g • lift q :=
    MulAction.maximalEquicontinuousFactorLift_smul hπc hπeq
  let z_pos : sturmianSubshift α :=
    ⟨sturmianCircleLower α 0, sturmianCircleLower_mem_sturmianSubshift hα_irr 0⟩
  let z_neg : sturmianSubshift α :=
    ⟨sturmianCircleUpper α 0, sturmianCircleUpper_mem_sturmianSubshift hα hα_irr 0⟩
  let mk := MulAction.maximalEquicontinuousFactorMk (Multiplicative ℤ) (sturmianSubshift α)
  have hmk_eq : mk z_pos = mk z_neg := by
    have _ : FirstCountableTopology (sturmianSubshift α) :=
      TopologicalSpace.firstCountableTopology_induced (sturmianSubshift α) (ℤ → Bool) Subtype.val
    let u : ℕ → sturmianSubshift α := fun k ↦ Multiplicative.ofAdd ((k : ℤ) + 2) • z_pos
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (u k))
    have hval_u : Tendsto (fun k ↦ (u (φ k)).1) atTop (𝓝 w.1) :=
      (continuous_subtype_val.tendsto w).comp hφ_lim
    have hval_v : Tendsto (fun k ↦ (Multiplicative.ofAdd (((φ k : ℤ)) + 2) • z_neg).1)
        atTop (𝓝 w.1) := by
      rw [tendsto_pi_nhds] at hval_u ⊢
      intro j
      refine (hval_u j).congr' ?_
      have hN : ∃ N : ℕ, ∀ k ≥ N, (φ k : ℤ) + 2 + j ≠ 0 ∧ (φ k : ℤ) + 2 + j ≠ 1 := by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          (hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop j.natAbs))
        refine ⟨N, fun k hk ↦ ?_⟩
        have hle := hN k hk
        omega
      obtain ⟨N, hN⟩ := hN
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      change shift ((φ k : ℤ) + 2) z_pos.1 j = shift ((φ k : ℤ) + 2) z_neg.1 j
      exact sturmian_pair_eq_of_ne_zero_one hα hα_irr (hN k hk).1 (hN k hk).2
    have hv_lim : Tendsto (fun k ↦ Multiplicative.ofAdd ((φ k : ℤ) + 2) • z_neg) atTop (𝓝 w) :=
      tendsto_subtype_rng.mpr hval_v
    have hmk_c := MulAction.continuous_maximalEquicontinuousFactorMk (Multiplicative ℤ)
      (sturmianSubshift α)
    have hlim_prod :
        Tendsto (fun k ↦ (Multiplicative.ofAdd ((φ k : ℤ) + 2)) • (mk z_pos, mk z_neg))
          atTop (𝓝 (mk w, mk w)) := by
      have h1 := (hmk_c.tendsto w).comp hφ_lim
      have h2 := (hmk_c.tendsto w).comp hv_lim
      refine (h1.prodMk_nhds h2).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, u, mk]
      rw [MulAction.maximalEquicontinuousFactorMk_smul,
        MulAction.maximalEquicontinuousFactorMk_smul]
      rfl
    have hmem : (mk w, mk w) ∈
        closure (MulAction.orbit (Multiplicative ℤ) (mk z_pos, mk z_neg)) :=
      mem_closure_of_tendsto hlim_prod (Filter.Eventually.of_forall fun k ↦
        ⟨Multiplicative.ofAdd ((φ k : ℤ) + 2), rfl⟩)
    exact MulAction.IsDistal.eq_of_proximal
      (MulAction.proximal_of_mem_closure_orbit_diagonal hmem)
  have hlift_inj : Function.Injective lift := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := MulAction.surjective_maximalEquicontinuousFactorMk (Multiplicative ℤ)
      (sturmianSubshift α) q₁
    obtain ⟨x₂, rfl⟩ := MulAction.surjective_maximalEquicontinuousFactorMk (Multiplicative ℤ)
      (sturmianSubshift α) q₂
    have hphase : sturmianPhaseMap α x₁ = sturmianPhaseMap α x₂ := by
      simpa [lift] using hq
    by_cases ht : sturmianPhaseMap α x₁ ∈ AddSubgroup.zmultiples (α : AddCircle (1 : ℝ))
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
      let g : Multiplicative ℤ := Multiplicative.ofAdd (-k)
      have hgx₁ : sturmianPhaseMap α (g • x₁) = 0 := by
        rw [hπeq]
        change sturmianPhaseMap α x₁ + (-k) • (α : AddCircle (1 : ℝ)) = 0
        rw [← hk, neg_zsmul, add_neg_cancel]
      have hgx₂ : sturmianPhaseMap α (g • x₂) = 0 := by
        rw [hπeq, ← hphase]
        change sturmianPhaseMap α x₁ + (-k) • (α : AddCircle (1 : ℝ)) = 0
        rw [← hk, neg_zsmul, add_neg_cancel]
      obtain ⟨_, hpair⟩ := preimage_sturmianPhaseMap_zero_eq_pair hα hα_irr
      have hmem1 : g • x₁ ∈ ({z_pos, z_neg} : Set (sturmianSubshift α)) := by
        rw [← hpair]
        exact hgx₁
      have hmem2 : g • x₂ ∈ ({z_pos, z_neg} : Set (sturmianSubshift α)) := by
        rw [← hpair]
        exact hgx₂
      have hmkg : mk (g • x₁) = mk (g • x₂) := by
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2, hmk_eq]
        · rw [h1, h2, hmk_eq]
        · rw [h1, h2]
      dsimp only [mk] at hmkg
      rw [MulAction.maximalEquicontinuousFactorMk_smul,
        MulAction.maximalEquicontinuousFactorMk_smul] at hmkg
      simpa using congrArg (g⁻¹ • ·) hmkg
    · have hsub := subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr ht
      have hx_eq : x₁ = x₂ := hsub rfl hphase.symm
      rw [hx_eq]
  exact areConjugated_iff.mpr
    ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective lift ⟨hlift_inj, hlift_s⟩) hlift_c, hlift_eq⟩

/-- Connectedness of the maximal equicontinuous factor of `sturmianSubshift α`. -/
theorem connectedSpace_maximalEquicontinuousFactor_sturmianSubshift {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    ConnectedSpace
      (MulAction.MaximalEquicontinuousFactor (Multiplicative ℤ) (sturmianSubshift α)) := by
  let _ := circleRotationAction α
  obtain ⟨φ, _⟩ := areConjugated_iff.mp
    (areConjugated_maximalEquicontinuousFactor_sturmianSubshift hα hα_irr)
  exact φ.symm.surjective.connectedSpace φ.symm.continuous

/-- **Sturmian Subshift Disjointness (`main.tex:1804-1806`)**: for irrational `α ∈ (0, 1)`, the
Sturmian subshift `(sturmianSubshift α, Multiplicative ℤ)` (a minimal action on a Stone/Cantor
space) is disjoint from every subodometer `(Y, Multiplicative ℤ)`. -/
theorem areDisjoint_sturmianSubshift_subodometer {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {Y : Type*} [UniformSpace Y] [MulAction (Multiplicative ℤ) Y]
    (hY : IsSubodometer (Multiplicative ℤ) Y) :
    MulAction.AreDisjoint (Multiplicative ℤ) (sturmianSubshift α) Y := by
  have _ : Nonempty (sturmianSubshift α) :=
    ⟨⟨sturmianSeq α 0, sturmianSeq_zero_mem_sturmianSubshift α⟩⟩
  have _ := isMinimal_sturmianSubshift hα hα_irr
  exact areDisjoint_of_connectedSpace_maximalEquicontinuousFactor hY
    (connectedSpace_maximalEquicontinuousFactor_sturmianSubshift hα hα_irr)

end ConnectedAndSturmian

end

end Papers.arxiv_2602_11034
