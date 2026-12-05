module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Finance.FundamentalTheorem
public import Papers.arxiv_2608_29152.WeakInteraction

/-!
# Binary Bounded-Interaction Submodel and Potential Sensitivity

Two-point compact Borel metric space, binary bounded-interaction model class `M_ε^{bin}(κ)`,
embedding into the polynomial-interaction class, closed-form binary Schrödinger potentials, and
linear quotient sensitivity `d_∞([f_{ε,t}], [f_{ε,-t}]) ≥ m_κ ε |t|`, formalized from Sections
6.1–6.2 (`sec:minimax-lower-bound`) and Appendix A of Denis Belomestny, *Uniform Statistical
Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on the
Regularization Parameter* (`arXiv:2608.29152v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29152».BinaryEndpoint`, `Papers.«arxiv-2608.29152».binaryNeg`,
  `Papers.«arxiv-2608.29152».binaryPos`, `Papers.«arxiv-2608.29152».binarySign`,
  `Papers.«arxiv-2608.29152».dist_binaryEndpoint_eq_ite`:
  two-point compact Borel metric space equipped with the `{0, 1}` discrete metric and `{±1}` sign
  encoding.
- `Papers.«arxiv-2608.29152».binaryKappa`, `Papers.«arxiv-2608.29152».binaryUnifMeasure`,
  `Papers.«arxiv-2608.29152».binaryTiltedMeasure`, `Papers.«arxiv-2608.29152».binaryInteraction`,
  `Papers.«arxiv-2608.29152».binaryCost`, `Papers.«arxiv-2608.29152».IsBinaryBoundedModel`:
  the binary bounded-interaction submodel `M_ε^{bin}(κ)` with `c_ε(x, y) = -ε κ x y`.
- `Papers.«arxiv-2608.29152».isPolyInteractionModel_binary`,
  `Papers.«arxiv-2608.29152».isPolyInteractionModel_of_isBinaryBoundedModel`:
  embedding of `M_ε^{bin}(κ)` into the polynomial-interaction class with `γ_osc = q = 0`,
  `D_X = D_Y = 1`, and `d_X = d_Y = 1`.
- `Papers.«arxiv-2608.29152».binaryPotentialF`, `Papers.«arxiv-2608.29152».binaryPotentialG`,
  `Papers.«arxiv-2608.29152».binaryPotentialQuot`,
  `Papers.«arxiv-2608.29152».isSchrodingerPair_binaryPotential`,
  `Papers.«arxiv-2608.29152».mkQ_eq_binaryPotentialQuot_of_isSchrodingerPair`:
  exact Schrödinger potential pair and unique equivalence class `[f_{ε,t}]` for `(μ, ν_t, c_ε)`.
- `Papers.«arxiv-2608.29152».binarySepSlope`, `Papers.«arxiv-2608.29152».binaryTBar`,
  `Papers.«arxiv-2608.29152».dist_binaryPotentialQuot_neg_eq`,
  `Papers.«arxiv-2608.29152».dist_binaryPotentialQuot_neg_ge`:
  potential sensitivity bound `d_∞([f_{ε,t}], [f_{ε,-t}]) ≥ m_κ ε |t|` with
  `m_κ = tanh κ / (1 - tanh^2 κ)`.

## Source correspondence

- Section 6.1 (`sec:minimax-lower-bound`): `BinaryEndpoint`, `binaryKappa`, `binaryUnifMeasure`,
  `binaryTiltedMeasure`, `binaryInteraction`, `binaryCost`, `IsBinaryBoundedModel`.
- Lemma 6.1 (`lem:binary-embedding`): `isPolyInteractionModel_binary`,
  `isPolyInteractionModel_of_isBinaryBoundedModel`.
- Lemma 6.2 (`lem:binary-potential-separation`): `binarySepSlope`, `binaryTBar`,
  `binaryPotentialF`, `binaryPotentialG`, `binaryPotentialQuot`,
  `isSchrodingerPair_binaryPotential`, `mkQ_eq_binaryPotentialQuot_of_isSchrodingerPair`,
  `dist_binaryPotentialQuot_neg_eq`, `dist_binaryPotentialQuot_neg_ge`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Binary Bounded-Interaction Submodel and Embedding -/

section BinarySubmodel

/-- Canonical two-point compact Borel metric space `↥({0, 1} : Finset ℝ)` whose inherited metric
is the `{0, 1}` discrete indicator distance `d(x, x') = 1_{x ≠ x'}`. -/
abbrev BinaryEndpoint : Type := (({(0 : ℝ), 1} : Finset ℝ) : Type)

/-- Negative endpoint `-1` encoded as `0 ∈ {0, 1}`. -/
def binaryNeg : BinaryEndpoint := ⟨0, by simp⟩

/-- Positive endpoint `+1` encoded as `1 ∈ {0, 1}`. -/
def binaryPos : BinaryEndpoint := ⟨1, by simp⟩

/-- Underlying real coordinate of `binaryNeg`. -/
@[simp]
theorem coe_binaryNeg : (binaryNeg : ℝ) = 0 := by rfl

/-- Underlying real coordinate of `binaryPos`. -/
@[simp]
theorem coe_binaryPos : (binaryPos : ℝ) = 1 := by rfl

/-- Exhaustive two-point case split on `BinaryEndpoint`. -/
theorem binaryEndpoint_eq_neg_or_pos (x : BinaryEndpoint) :
    x = binaryNeg ∨ x = binaryPos := by
  rcases Finset.mem_insert.mp x.2 with h0 | h1
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))

/-- The two endpoints of `BinaryEndpoint` are distinct. -/
theorem binaryNeg_ne_binaryPos : binaryNeg ≠ binaryPos := by
  intro h
  have hc : (binaryNeg : ℝ) = (binaryPos : ℝ) := congrArg Subtype.val h
  norm_num at hc

/-- Scoped nonemptiness instance for the two-point space `BinaryEndpoint`. -/
scoped instance instNonemptyBinaryEndpoint : Nonempty BinaryEndpoint := ⟨binaryPos⟩

/-- Scoped nontriviality instance witnessing the two distinct endpoints of `BinaryEndpoint`. -/
scoped instance instNontrivialBinaryEndpoint : Nontrivial BinaryEndpoint :=
  ⟨⟨binaryNeg, binaryPos, binaryNeg_ne_binaryPos⟩⟩

/-- Sign map `binarySign : BinaryEndpoint → {-1, +1} ⊂ ℝ` sending `binaryNeg ↦ -1` and
`binaryPos ↦ +1`. -/
def binarySign (x : BinaryEndpoint) : ℝ :=
  2 * (x : ℝ) - 1

/-- Definitional expansion of `binarySign`. -/
theorem binarySign_def (x : BinaryEndpoint) : binarySign x = 2 * (x : ℝ) - 1 := by rfl

@[simp]
theorem binarySign_neg : binarySign binaryNeg = -1 := by
  norm_num [binarySign]

@[simp]
theorem binarySign_pos : binarySign binaryPos = 1 := by
  norm_num [binarySign]

/-- Continuity of `binarySign`. -/
theorem continuous_binarySign : Continuous binarySign :=
  (continuous_const.mul continuous_subtype_val).sub continuous_const

/-- Pointwise square `(binarySign x)^2 = 1`. -/
theorem binarySign_sq (x : BinaryEndpoint) : binarySign x ^ 2 = 1 := by
  rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl <;> norm_num

/-- Unit magnitude `|binarySign x| = 1`. -/
@[simp]
theorem abs_binarySign (x : BinaryEndpoint) : |binarySign x| = 1 := by
  rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl <;> norm_num

/-- The inherited metric on `BinaryEndpoint` equals the `{0, 1}` discrete indicator metric
`1_{x ≠ x'}`. -/
theorem dist_binaryEndpoint_eq_ite (x x' : BinaryEndpoint) :
    dist x x' = if x = x' then 0 else 1 := by
  rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl <;>
    rcases binaryEndpoint_eq_neg_or_pos x' with rfl | rfl
  · simp
  · simp [binaryNeg_ne_binaryPos, Subtype.dist_eq]
  · simp [binaryNeg_ne_binaryPos.symm, Subtype.dist_eq]
  · simp

/-- Finite sum expansion over `BinaryEndpoint`. -/
theorem sum_binaryEndpoint {M : Type*} [AddCommMonoid M] (f : BinaryEndpoint → M) :
    ∑ x : BinaryEndpoint, f x = f binaryPos + f binaryNeg := by
  have huniv : (Finset.univ : Finset BinaryEndpoint) = {binaryPos, binaryNeg} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (binaryEndpoint_eq_neg_or_pos x).symm
  rw [huniv, Finset.sum_pair binaryNeg_ne_binaryPos.symm]

/-- Interaction scale `κ := (1 / 4) * min A₀ (min L₀ 1)` of the binary submodel. -/
def binaryKappa (A₀ L₀ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * min A₀ (min L₀ 1)

/-- Definitional expansion of `binaryKappa`. -/
theorem binaryKappa_def (A₀ L₀ : ℝ) :
    binaryKappa A₀ L₀ = (1 / 4 : ℝ) * min A₀ (min L₀ 1) := by rfl

/-- Strict positivity `0 < binaryKappa A₀ L₀` when `0 < A₀` and `0 < L₀`. -/
theorem binaryKappa_pos {A₀ L₀ : ℝ} (hA₀ : 0 < A₀) (hL₀ : 0 < L₀) :
    0 < binaryKappa A₀ L₀ := by
  rw [binaryKappa_def]
  exact mul_pos (by norm_num) (lt_min hA₀ (lt_min hL₀ zero_lt_one))

/-- Upper bounds `4 * binaryKappa A₀ L₀ ≤ A₀`, `4 * binaryKappa A₀ L₀ ≤ L₀`, and
`binaryKappa A₀ L₀ ≤ 1 / 4`. -/
theorem binaryKappa_bounds (A₀ L₀ : ℝ) :
    4 * binaryKappa A₀ L₀ ≤ A₀ ∧ 4 * binaryKappa A₀ L₀ ≤ L₀ ∧ binaryKappa A₀ L₀ ≤ 1 / 4 := by
  rw [binaryKappa_def]
  refine ⟨?_, ?_, ?_⟩
  · linarith [min_le_left A₀ (min L₀ 1)]
  · linarith [(min_le_right A₀ (min L₀ 1)).trans (min_le_left L₀ 1)]
  · linarith [(min_le_right A₀ (min L₀ 1)).trans (min_le_right L₀ 1)]

/-- Uniform probability weights `μ(+1) = μ(-1) = 1 / 2` on `BinaryEndpoint`. -/
def binaryUnifWeight : BinaryEndpoint → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `binaryUnifWeight`. -/
theorem binaryUnifWeight_def : binaryUnifWeight = fun _ ↦ 1 / 2 := by
  rfl

/-- Evaluation of `binaryUnifWeight` at any endpoint equals `1 / 2`. -/
@[simp]
theorem binaryUnifWeight_apply (x : BinaryEndpoint) : binaryUnifWeight x = 1 / 2 := by
  rfl

/-- Uniform probability measure `μ` on `BinaryEndpoint`. -/
def binaryUnifMeasure : Measure BinaryEndpoint :=
  ProbabilityTheory.finiteWeightMeasure binaryUnifWeight

/-- Definitional expansion of `binaryUnifMeasure`. -/
theorem binaryUnifMeasure_def :
    binaryUnifMeasure = ProbabilityTheory.finiteWeightMeasure binaryUnifWeight := by
  rfl

/-- Scoped probability-measure instance for the uniform measure `binaryUnifMeasure`. -/
scoped instance instIsProbabilityMeasureBinaryUnifMeasure :
    IsProbabilityMeasure binaryUnifMeasure :=
  ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure (fun _ ↦ by simp)
    (by rw [sum_binaryEndpoint]; norm_num)

@[simp]
theorem binaryUnifMeasure_real_singleton (x : BinaryEndpoint) :
    binaryUnifMeasure.real {x} = 1 / 2 := by
  rw [binaryUnifMeasure_def, ProbabilityTheory.finiteWeightMeasure_real_singleton x (by simp)]
  rfl

/-- Tilted probability weights `ν_t(+1) = (1 + t) / 2` and `ν_t(-1) = (1 - t) / 2` on
`BinaryEndpoint`. -/
def binaryTiltedWeight (t : ℝ) (y : BinaryEndpoint) : ℝ :=
  (1 + t * binarySign y) / 2

/-- Definitional expansion of `binaryTiltedWeight`. -/
theorem binaryTiltedWeight_def (t : ℝ) (y : BinaryEndpoint) :
    binaryTiltedWeight t y = (1 + t * binarySign y) / 2 := by rfl

@[simp]
theorem binaryTiltedWeight_pos (t : ℝ) : binaryTiltedWeight t binaryPos = (1 + t) / 2 := by
  simp [binaryTiltedWeight]

@[simp]
theorem binaryTiltedWeight_neg (t : ℝ) : binaryTiltedWeight t binaryNeg = (1 - t) / 2 := by
  rw [binaryTiltedWeight_def, binarySign_neg]
  ring

/-- Tilted measure `ν_t` on `BinaryEndpoint` with `ν_t(+1) = (1 + t) / 2` and
`ν_t(-1) = (1 - t) / 2`. -/
def binaryTiltedMeasure (t : ℝ) : Measure BinaryEndpoint :=
  ProbabilityTheory.finiteWeightMeasure (binaryTiltedWeight t)

/-- Definitional expansion of `binaryTiltedMeasure`. -/
theorem binaryTiltedMeasure_def (t : ℝ) :
    binaryTiltedMeasure t = ProbabilityTheory.finiteWeightMeasure (binaryTiltedWeight t) := by rfl

/-- For `|t| ≤ 1`, `binaryTiltedWeight t` is nonnegative and sums to `1`. -/
theorem binaryTiltedWeight_nonneg_and_sum {t : ℝ} (ht : |t| ≤ 1) :
    (∀ y, 0 ≤ binaryTiltedWeight t y) ∧ ∑ y, binaryTiltedWeight t y = 1 := by
  have ht_bd := abs_le.mp ht
  refine ⟨fun y ↦ ?_, ?_⟩
  · rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · rw [binaryTiltedWeight_neg]; linarith
    · rw [binaryTiltedWeight_pos]; linarith
  · rw [sum_binaryEndpoint, binaryTiltedWeight_pos, binaryTiltedWeight_neg]
    ring

/-- For `|t| ≤ 1`, `binaryTiltedMeasure t` is a probability measure. -/
theorem isProbabilityMeasure_binaryTiltedMeasure {t : ℝ} (ht : |t| ≤ 1) :
    IsProbabilityMeasure (binaryTiltedMeasure t) := by
  obtain ⟨hnn, hsum⟩ := binaryTiltedWeight_nonneg_and_sum ht
  exact ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hnn hsum

/-- At `t = 0`, `binaryTiltedMeasure 0` coincides with `binaryUnifMeasure`. -/
theorem binaryTiltedMeasure_zero : binaryTiltedMeasure 0 = binaryUnifMeasure := by
  rw [binaryTiltedMeasure_def, binaryUnifMeasure_def]
  congr 1
  ext y
  simp [binaryTiltedWeight_def, binaryUnifWeight]

/-- Singleton mass `(binaryTiltedMeasure t).real {y} = binaryTiltedWeight t y` when `|t| ≤ 1`. -/
theorem binaryTiltedMeasure_real_singleton {t : ℝ} (ht : |t| ≤ 1) (y : BinaryEndpoint) :
    (binaryTiltedMeasure t).real {y} = binaryTiltedWeight t y :=
  ProbabilityTheory.finiteWeightMeasure_real_singleton y
    ((binaryTiltedWeight_nonneg_and_sum ht).1 y)

/-- Continuous bilinear interaction `ℓ(x, y) := -κ * binarySign x * binarySign y` on
`BinaryEndpoint × BinaryEndpoint`. -/
def binaryInteraction (κ : ℝ) : C(BinaryEndpoint × BinaryEndpoint, ℝ) where
  toFun p := -κ * binarySign p.1 * binarySign p.2
  continuous_toFun :=
    ((continuous_const.mul (continuous_binarySign.comp continuous_fst)).mul
      (continuous_binarySign.comp continuous_snd))

@[simp]
theorem binaryInteraction_apply (κ : ℝ) (p : BinaryEndpoint × BinaryEndpoint) :
    binaryInteraction κ p = -κ * binarySign p.1 * binarySign p.2 := by rfl

/-- Regularized binary interaction cost `c_ε(x, y) := ε * ℓ(x, y) = -ε * κ * x * y`. -/
def binaryCost (ε κ : ℝ) (p : BinaryEndpoint × BinaryEndpoint) : ℝ :=
  ε * binaryInteraction κ p

/-- Definitional expansion of `binaryCost`. -/
theorem binaryCost_def (ε κ : ℝ) (p : BinaryEndpoint × BinaryEndpoint) :
    binaryCost ε κ p = ε * binaryInteraction κ p := by rfl

@[simp]
theorem binaryCost_apply (ε κ : ℝ) (x y : BinaryEndpoint) :
    binaryCost ε κ (x, y) = -ε * κ * binarySign x * binarySign y := by
  rw [binaryCost_def, binaryInteraction_apply]
  ring

/-- Continuity of `binaryCost ε κ`. -/
theorem continuous_binaryCost (ε κ : ℝ) : Continuous (binaryCost ε κ) :=
  continuous_const.mul (binaryInteraction κ).continuous

/-- Predicate characterizing membership in the binary bounded-interaction submodel
`M_ε^{bin}(κ) = {(X, Y, μ, ν_t, c_ε) : |t| ≤ 1 / 4}`. -/
def IsBinaryBoundedModel (μ ν : Measure BinaryEndpoint)
    (c : BinaryEndpoint × BinaryEndpoint → ℝ) (ε κ : ℝ) : Prop :=
  ∃ t : ℝ, |t| ≤ 1 / 4 ∧ μ = binaryUnifMeasure ∧ ν = binaryTiltedMeasure t ∧ c = binaryCost ε κ

/-- Definitional expansion of `IsBinaryBoundedModel`. -/
theorem isBinaryBoundedModel_def (μ ν : Measure BinaryEndpoint)
    (c : BinaryEndpoint × BinaryEndpoint → ℝ) (ε κ : ℝ) :
    IsBinaryBoundedModel μ ν c ε κ =
      (∃ t : ℝ, |t| ≤ 1 / 4 ∧ μ = binaryUnifMeasure ∧ ν = binaryTiltedMeasure t ∧
        c = binaryCost ε κ) := by rfl

@[simp]
theorem isBinaryBoundedModel_iff {μ ν : Measure BinaryEndpoint}
    {c : BinaryEndpoint × BinaryEndpoint → ℝ} {ε κ : ℝ} :
    IsBinaryBoundedModel μ ν c ε κ ↔
      ∃ t : ℝ, |t| ≤ 1 / 4 ∧ μ = binaryUnifMeasure ∧ ν = binaryTiltedMeasure t ∧
        c = binaryCost ε κ := by rfl

/-- Covering-number bound `N(u, BinaryEndpoint, d) ≤ 1 + 1 / u` for all `u > 0`. -/
theorem coveringNumber_binaryEndpoint_le {u : ℝ} (hu : 0 < u) :
    (Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set BinaryEndpoint) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 1 / u) ^ (1 : ℝ)) := by
  rcases le_or_gt 1 u with hu1 | hu1
  · have his_cov : Metric.IsCover (Real.toNNReal u) (Set.univ : Set BinaryEndpoint)
        {binaryNeg} := by
      intro x _
      refine ⟨binaryNeg, Set.mem_singleton binaryNeg, ?_⟩
      change edist x binaryNeg ≤ ENNReal.ofReal u
      rw [edist_dist, dist_binaryEndpoint_eq_ite]
      split_ifs
      · simp
      · exact ENNReal.ofReal_le_ofReal hu1
    have hcov1 : Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set BinaryEndpoint) ≤ 1 := by
      refine (his_cov.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
      simp
    calc (Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set BinaryEndpoint) : ℝ≥0∞)
        ≤ ((1 : ℕ) : ℕ∞).toENNReal := ENat.toENNReal_mono hcov1
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal ((1 + 1 / u) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [one_div_pos.mpr hu])
  · have his_cov2 : Metric.IsCover (Real.toNNReal u) (Set.univ : Set BinaryEndpoint)
        {binaryNeg, binaryPos} := by
      intro x _
      rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl
      · refine ⟨binaryNeg, Set.mem_insert binaryNeg {binaryPos}, ?_⟩
        change edist binaryNeg binaryNeg ≤ _
        simp
      · refine ⟨binaryPos, Set.mem_insert_of_mem binaryNeg (Set.mem_singleton binaryPos), ?_⟩
        change edist binaryPos binaryPos ≤ _
        simp
    have hcov2 : Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set BinaryEndpoint) ≤ 2 := by
      refine (his_cov2.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
      calc ({binaryNeg, binaryPos} : Set BinaryEndpoint).encard
          ≤ ({binaryPos} : Set BinaryEndpoint).encard + 1 :=
            Set.encard_insert_le {binaryPos} binaryNeg
        _ = 2 := by rw [Set.encard_singleton]; norm_num
    have h2_le : (2 : ℝ) ≤ 1 + 1 / u := by
      have : 1 < 1 / u := (one_lt_div hu).mpr hu1
      linarith
    calc (Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set BinaryEndpoint) : ℝ≥0∞)
        ≤ ((2 : ℕ) : ℕ∞).toENNReal := ENat.toENNReal_mono hcov2
      _ = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal ((1 + 1 / u) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          exact ENNReal.ofReal_le_ofReal h2_le

/-- Oscillation `osc (binaryInteraction κ) = 2 * |κ|`. -/
theorem osc_binaryInteraction (κ : ℝ) : osc (binaryInteraction κ) = 2 * |κ| := by
  refine le_antisymm ?_ ?_
  · refine osc_le_of_sub_le fun p q ↦ ?_
    have hp : |binaryInteraction κ p| = |κ| := by
      rw [binaryInteraction_apply, abs_mul, abs_mul, abs_neg, abs_binarySign, abs_binarySign,
        mul_one, mul_one]
    have hq : |binaryInteraction κ q| = |κ| := by
      rw [binaryInteraction_apply, abs_mul, abs_mul, abs_neg, abs_binarySign, abs_binarySign,
        mul_one, mul_one]
    linarith [(abs_le.mp hp.le).2, (abs_le.mp hq.le).1]
  · have hbd : BddBelow (Set.range (binaryInteraction κ)) :=
      (isCompact_range (binaryInteraction κ).continuous).bddBelow
    have hbu : BddAbove (Set.range (binaryInteraction κ)) :=
      (isCompact_range (binaryInteraction κ).continuous).bddAbove
    rcases le_or_gt 0 κ with hκ | hκ
    · have h := sub_le_osc hbd hbu (binaryPos, binaryNeg) (binaryPos, binaryPos)
      simp only [binaryInteraction_apply, binarySign_pos, binarySign_neg] at h
      rw [abs_of_nonneg hκ]
      linarith
    · have h := sub_le_osc hbd hbu (binaryPos, binaryPos) (binaryPos, binaryNeg)
      simp only [binaryInteraction_apply, binarySign_pos, binarySign_neg] at h
      rw [abs_of_neg hκ]
      linarith

/-- Coordinatewise Lipschitz bound for `binaryInteraction κ` with constant `2 * |κ|`. -/
theorem isBivariateLipschitz_binaryInteraction (κ : ℝ) :
    IsBivariateLipschitz (binaryInteraction κ) (2 * |κ|) (2 * |κ|) := by
  rw [isBivariateLipschitz_iff]
  refine ⟨fun y x x' ↦ ?_, fun x y y' ↦ ?_⟩
  · rw [dist_binaryEndpoint_eq_ite]
    split_ifs with h
    · subst h; simp
    · rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl <;>
        rcases binaryEndpoint_eq_neg_or_pos x' with rfl | rfl
      · exact absurd rfl h
      · have hy : |binarySign y| = 1 := abs_binarySign y
        refine le_of_eq ?_
        calc |binaryInteraction κ (binaryNeg, y) - binaryInteraction κ (binaryPos, y)|
            = |2 * κ * binarySign y| := by
                simp only [binaryInteraction_apply, binarySign_neg, binarySign_pos]
                ring_nf
          _ = 2 * |κ| * 1 := by rw [abs_mul, abs_mul, hy]; norm_num
      · have hy : |binarySign y| = 1 := abs_binarySign y
        refine le_of_eq ?_
        calc |binaryInteraction κ (binaryPos, y) - binaryInteraction κ (binaryNeg, y)|
            = |-2 * κ * binarySign y| := by
                simp only [binaryInteraction_apply, binarySign_neg, binarySign_pos]
                ring_nf
          _ = 2 * |κ| * 1 := by rw [abs_mul, abs_mul, hy]; norm_num
      · exact absurd rfl h
  · rw [dist_binaryEndpoint_eq_ite]
    split_ifs with h
    · subst h; simp
    · rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl <;>
        rcases binaryEndpoint_eq_neg_or_pos y' with rfl | rfl
      · exact absurd rfl h
      · have hx : |binarySign x| = 1 := abs_binarySign x
        refine le_of_eq ?_
        calc |binaryInteraction κ (x, binaryNeg) - binaryInteraction κ (x, binaryPos)|
            = |2 * κ * binarySign x| := by
                simp only [binaryInteraction_apply, binarySign_neg, binarySign_pos]
                ring_nf
          _ = 2 * |κ| * 1 := by rw [abs_mul, abs_mul, hx]; norm_num
      · have hx : |binarySign x| = 1 := abs_binarySign x
        refine le_of_eq ?_
        calc |binaryInteraction κ (x, binaryPos) - binaryInteraction κ (x, binaryNeg)|
            = |-2 * κ * binarySign x| := by
                simp only [binaryInteraction_apply, binarySign_neg, binarySign_pos]
                ring_nf
          _ = 2 * |κ| * 1 := by rw [abs_mul, abs_mul, hx]; norm_num
      · exact absurd rfl h

/-- For `A₀, L₀ > 0`, `0 < ε ≤ 1`, and `|t| ≤ 1 / 4`, the binary model
`(binaryUnifMeasure, binaryTiltedMeasure t, binaryCost ε (binaryKappa A₀ L₀))` belongs to the
polynomial-interaction class with `γ_osc = q = 0`, `D_X = D_Y = 1`, and `d_X = d_Y = 1`. -/
theorem isPolyInteractionModel_binary {A₀ L₀ ε t : ℝ} (hA₀ : 0 < A₀) (hL₀ : 0 < L₀)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : |t| ≤ 1 / 4) :
    IsPolyInteractionModel binaryUnifMeasure (binaryTiltedMeasure t)
      (binaryCost ε (binaryKappa A₀ L₀)) ε A₀ L₀ 1 1 0 0 1 1 := by
  set κ := binaryKappa A₀ L₀
  have hκ_pos : 0 < κ := binaryKappa_pos hA₀ hL₀
  obtain ⟨hκ_A, hκ_L, _⟩ := binaryKappa_bounds A₀ L₀
  have hν_prob : IsProbabilityMeasure (binaryTiltedMeasure t) :=
    isProbabilityMeasure_binaryTiltedMeasure (ht.trans (by norm_num))
  rw [isPolyInteractionModel_iff]
  refine ⟨inferInstance, hν_prob, hε, hε1, hA₀.le, hL₀.le, zero_le_one, zero_le_one,
    le_rfl, le_rfl, le_rfl, le_rfl, fun _ hu ↦ coveringNumber_binaryEndpoint_le hu,
    fun _ hu ↦ coveringNumber_binaryEndpoint_le hu, 0, 0, binaryInteraction κ,
    fun x y ↦ by simp [binaryCost_def], ?_, ?_⟩
  · rw [osc_binaryInteraction, abs_of_pos hκ_pos]
    linarith
  · have hLip := isBivariateLipschitz_binaryInteraction κ
    rw [abs_of_pos hκ_pos] at hLip
    rw [isBivariateLipschitz_iff] at hLip ⊢
    simp only [neg_zero, Real.rpow_zero, mul_one]
    refine ⟨fun y x x' ↦ (hLip.1 y x x').trans ?_, fun x y y' ↦ (hLip.2 x y y').trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    · exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- Every member of `M_ε^{bin}(binaryKappa A₀ L₀)` belongs to the polynomial-interaction class
with `γ_osc = q = 0`, `D_X = D_Y = 1`, and `d_X = d_Y = 1`. -/
theorem isPolyInteractionModel_of_isBinaryBoundedModel {μ ν : Measure BinaryEndpoint}
    {c : BinaryEndpoint × BinaryEndpoint → ℝ} {A₀ L₀ ε : ℝ}
    (hA₀ : 0 < A₀) (hL₀ : 0 < L₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbin : IsBinaryBoundedModel μ ν c ε (binaryKappa A₀ L₀)) :
    IsPolyInteractionModel μ ν c ε A₀ L₀ 1 1 0 0 1 1 := by
  rw [isBinaryBoundedModel_iff] at hbin
  rcases hbin with ⟨t, ht, rfl, rfl, rfl⟩
  exact isPolyInteractionModel_binary hA₀ hL₀ hε hε1 ht

end BinarySubmodel

/-! ### 2. Exact Binary Sinkhorn Potential and Sensitivity Bound -/

section BinarySensitivity

/-- Sensitivity slope `m_κ := tanh κ / (1 - tanh^2 κ)` of the binary Sinkhorn potential. -/
def binarySepSlope (κ : ℝ) : ℝ :=
  Real.tanh κ / (1 - Real.tanh κ ^ 2)

/-- Definitional expansion of `binarySepSlope`. -/
theorem binarySepSlope_def (κ : ℝ) :
    binarySepSlope κ = Real.tanh κ / (1 - Real.tanh κ ^ 2) := by rfl

/-- Double-angle identity `2 * binarySepSlope κ = sinh (2 * κ)`. -/
theorem two_mul_binarySepSlope_eq_sinh (κ : ℝ) :
    2 * binarySepSlope κ = Real.sinh (2 * κ) := by
  rw [binarySepSlope_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh_ne : Real.cosh κ ≠ 0 := (Real.cosh_pos κ).ne'
  have hid := Real.cosh_sq_sub_sinh_sq κ
  have h1m : 1 - (Real.sinh κ / Real.cosh κ) ^ 2 = 1 / Real.cosh κ ^ 2 := by
    field_simp
    linarith [hid]
  rw [h1m, show 2 * κ = κ + κ by ring, Real.sinh_add]
  field_simp
  ring

/-- Strict positivity `0 < binarySepSlope κ` for `0 < κ`. -/
theorem binarySepSlope_pos {κ : ℝ} (hκ : 0 < κ) : 0 < binarySepSlope κ := by
  have hsinh_pos : 0 < Real.sinh (2 * κ) := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-(2 * κ)) < Real.exp (2 * κ) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  linarith [two_mul_binarySepSlope_eq_sinh κ]

/-- Explicit threshold `t̄_κ := min (1 / 4) (1 / (2 * m_κ)) ∈ (0, 1 / 4]` governing linear
separation of `[f_{ε,t}]` and `[f_{ε,-t}]`. -/
def binaryTBar (κ : ℝ) : ℝ :=
  min (1 / 4) (1 / (2 * binarySepSlope κ))

/-- Definitional expansion of `binaryTBar`. -/
theorem binaryTBar_def (κ : ℝ) :
    binaryTBar κ = min (1 / 4) (1 / (2 * binarySepSlope κ)) := by rfl

/-- For `0 < κ`, `binaryTBar κ ∈ (0, 1 / 4]`. -/
theorem binaryTBar_mem_Ioc {κ : ℝ} (hκ : 0 < κ) :
    binaryTBar κ ∈ Set.Ioc 0 (1 / 4) := by
  have hm : 0 < binarySepSlope κ := binarySepSlope_pos hκ
  rw [binaryTBar_def]
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩

private def binaryRad (κ t : ℝ) : ℝ :=
  Real.sinh (2 * κ) * t + √(1 + (Real.sinh (2 * κ) * t) ^ 2)

private lemma binaryRad_pos (κ t : ℝ) : 0 < binaryRad κ t := by
  set u := Real.sinh (2 * κ) * t
  have hlt : |u| < √(1 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have hneg : -u ≤ |u| := neg_le_abs u
  dsimp [binaryRad]
  linarith

private lemma binaryRad_mul_neg (κ t : ℝ) :
    binaryRad κ t * binaryRad κ (-t) = 1 := by
  dsimp [binaryRad]
  set u := Real.sinh (2 * κ) * t
  have h1 : Real.sinh (2 * κ) * (-t) = -u := by ring
  rw [h1, neg_sq]
  calc (u + √(1 + u ^ 2)) * (-u + √(1 + u ^ 2))
      = √(1 + u ^ 2) ^ 2 - u ^ 2 := by ring
    _ = (1 + u ^ 2) - u ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = 1 := by ring

private lemma binaryRatio_sub_pos (κ : ℝ) {t : ℝ} (ht : |t| < 1) :
    0 < Real.exp (-(2 * κ)) * binaryRad κ t - t := by
  set α := Real.sinh (2 * κ)
  set U := Real.exp (-(2 * κ)) * √(1 + (α * t) ^ 2)
  set V := (1 + Real.exp (-(4 * κ))) / 2 * t
  have hU_pos : 0 < U := mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hα_def : α = (Real.exp (2 * κ) - Real.exp (-(2 * κ))) / 2 := Real.sinh_eq (2 * κ)
  have hexp_mul1 : Real.exp (-(2 * κ)) * Real.exp (2 * κ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_mul2 : Real.exp (-(2 * κ)) * Real.exp (-(2 * κ)) = Real.exp (-(4 * κ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiff_eq : Real.exp (-(2 * κ)) * binaryRad κ t - t = U - V := by
    dsimp [binaryRad, U, V, α]
    rw [Real.sinh_eq (2 * κ)]
    calc Real.exp (-(2 * κ)) * ((Real.exp (2 * κ) - Real.exp (-(2 * κ))) / 2 * t +
            √(1 + ((Real.exp (2 * κ) - Real.exp (-(2 * κ))) / 2 * t) ^ 2)) - t
        = Real.exp (-(2 * κ)) * √(1 + ((Real.exp (2 * κ) - Real.exp (-(2 * κ))) / 2 * t) ^ 2) +
            ((Real.exp (-(2 * κ)) * Real.exp (2 * κ) -
              Real.exp (-(2 * κ)) * Real.exp (-(2 * κ))) / 2 - 1) * t := by ring
      _ = Real.exp (-(2 * κ)) * √(1 + ((Real.exp (2 * κ) - Real.exp (-(2 * κ))) / 2 * t) ^ 2) -
            (1 + Real.exp (-(4 * κ))) / 2 * t := by
            rw [hexp_mul1, hexp_mul2]; ring
  have hsq_diff : U ^ 2 - V ^ 2 = Real.exp (-(4 * κ)) * (1 - t ^ 2) := by
    dsimp [U, V]
    rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp (-(2 * κ))), hexp_mul2, hα_def]
    calc Real.exp (-(4 * κ)) * (1 + ((Real.exp (2 * κ) - Real.exp (-(2 * κ))) / 2 * t) ^ 2) -
            ((1 + Real.exp (-(4 * κ))) / 2 * t) ^ 2
        = Real.exp (-(4 * κ)) +
            ((Real.exp (-(4 * κ)) * (Real.exp (2 * κ) * Real.exp (2 * κ)) -
              2 * Real.exp (-(4 * κ)) * (Real.exp (2 * κ) * Real.exp (-(2 * κ))) +
              Real.exp (-(4 * κ)) * (Real.exp (-(2 * κ)) * Real.exp (-(2 * κ))) -
              1 - 2 * Real.exp (-(4 * κ)) - Real.exp (-(4 * κ)) ^ 2) / 4) * t ^ 2 := by ring
      _ = Real.exp (-(4 * κ)) * (1 - t ^ 2) := by
            have hp4 : Real.exp (-(4 * κ)) * (Real.exp (2 * κ) * Real.exp (2 * κ)) = 1 := by
              rw [← Real.exp_add, ← Real.exp_add,
                show -(4 * κ) + (2 * κ + 2 * κ) = 0 by ring, Real.exp_zero]
            have hp0 : Real.exp (2 * κ) * Real.exp (-(2 * κ)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rw [hp4, hp0, hexp_mul2]
            ring
  have ht2 : t ^ 2 < 1 := by
    have ht_bd := abs_lt.mp ht
    nlinarith
  have hsq_pos : V ^ 2 < U ^ 2 := by
    have : 0 < Real.exp (-(4 * κ)) * (1 - t ^ 2) := mul_pos (Real.exp_pos _) (by linarith)
    linarith [hsq_diff]
  have habs_lt : |V| < U := by
    have := Real.sqrt_lt_sqrt (sq_nonneg V) hsq_pos
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hU_pos.le] at this
  rw [hdiff_eq]
  linarith [le_abs_self V]

/-- Normalized potential difference `φ_κ(t) := -log(sinh(2κ) t + √(1 + (sinh(2κ) t)^2))` solving
the binary Schrödinger system. -/
def binaryPhi (κ t : ℝ) : ℝ :=
  -Real.log (binaryRad κ t)

/-- Definitional expansion of `binaryPhi`. -/
theorem binaryPhi_def (κ t : ℝ) :
    binaryPhi κ t = -Real.log (Real.sinh (2 * κ) * t + √(1 + (Real.sinh (2 * κ) * t) ^ 2)) := by
  rfl

/-- Odd symmetry `binaryPhi κ (-t) = -binaryPhi κ t`. -/
theorem binaryPhi_neg (κ t : ℝ) : binaryPhi κ (-t) = -binaryPhi κ t := by
  have hpos1 : 0 < binaryRad κ t := binaryRad_pos κ t
  have hpos2 : 0 < binaryRad κ (-t) := binaryRad_pos κ (-t)
  have hlog := congrArg Real.log (binaryRad_mul_neg κ t)
  rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_one] at hlog
  simp only [binaryPhi]
  linarith

/-- Explicit `(1, 1)` entry `p_t` of the entropic optimal coupling on `BinaryEndpoint`. -/
def binaryOptEntry (κ t : ℝ) : ℝ :=
  (1 + t) / (2 * (1 + Real.exp (-(2 * κ)) * binaryRad κ t))

/-- Exact positivity and cross-ratio equilibrium equation
`p_t (p_t - t / 2) = exp(4 κ) (1 / 2 - p_t) ((1 + t) / 2 - p_t)` for `|t| < 1`. -/
theorem binaryOptEntry_equilibrium (κ : ℝ) {t : ℝ} (ht : |t| < 1) :
    let p := binaryOptEntry κ t
    0 < p ∧ 0 < 1 / 2 - p ∧ 0 < (1 + t) / 2 - p ∧ 0 < p - t / 2 ∧
      p * (p - t / 2) = Real.exp (4 * κ) * (1 / 2 - p) * ((1 + t) / 2 - p) ∧
      binaryPhi κ t = Real.log (p / ((1 + t) / 2 - p)) - 2 * κ := by
  intro p
  set r := binaryRad κ t
  set s := Real.exp (-(2 * κ)) * r
  have hr_pos : 0 < r := binaryRad_pos κ t
  have hs_pos : 0 < s := mul_pos (Real.exp_pos _) hr_pos
  have h1s_pos : 0 < 1 + s := by linarith
  have ht_bd := abs_lt.mp ht
  have h1t_pos : 0 < 1 + t := by linarith
  have hst_pos : 0 < s - t := binaryRatio_sub_pos κ ht
  have hp_pos : 0 < p := div_pos h1t_pos (by positivity)
  have h12_sub : 1 / 2 - p = (s - t) / (2 * (1 + s)) := by
    have hp_def : p = (1 + t) / (2 * (1 + s)) := rfl
    rw [hp_def]
    field_simp
    ring
  have h1t_sub : (1 + t) / 2 - p = (1 + t) * s / (2 * (1 + s)) := by
    have hp_def : p = (1 + t) / (2 * (1 + s)) := rfl
    rw [hp_def]
    field_simp
    ring
  have hp_sub_t : p - t / 2 = (1 - t * s) / (2 * (1 + s)) := by
    have hp_def : p = (1 + t) / (2 * (1 + s)) := rfl
    rw [hp_def]
    field_simp
    ring
  have hr_quad : r ^ 2 - 1 = 2 * Real.sinh (2 * κ) * t * r := by
    dsimp [r, binaryRad]
    set u := Real.sinh (2 * κ) * t
    have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hsq]
  have hs_quad : 1 - t * s = Real.exp (4 * κ) * s * (s - t) := by
    have hexp4 : Real.exp (4 * κ) * s ^ 2 = r ^ 2 := by
      dsimp [s]
      rw [mul_pow, ← mul_assoc]
      have h1 : Real.exp (4 * κ) * Real.exp (-(2 * κ)) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add,
          show 4 * κ + (-(2 * κ) + -(2 * κ)) = 0 by ring, Real.exp_zero]
      rw [h1, one_mul]
    have hrs : Real.exp (4 * κ) * t * s = t * r * Real.exp (2 * κ) := by
      dsimp [s]
      have h2 : Real.exp (4 * κ) * Real.exp (-(2 * κ)) = Real.exp (2 * κ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (4 * κ) * t * (Real.exp (-(2 * κ)) * r)
          = t * r * (Real.exp (4 * κ) * Real.exp (-(2 * κ))) := by ring
        _ = t * r * Real.exp (2 * κ) := by rw [h2]
    have hsinh_sub : 2 * Real.sinh (2 * κ) - Real.exp (2 * κ) = -Real.exp (-(2 * κ)) := by
      rw [Real.sinh_eq]
      ring
    calc 1 - t * s
        = 1 + t * r * (-Real.exp (-(2 * κ))) := by dsimp [s]; ring
      _ = 1 + t * r * (2 * Real.sinh (2 * κ) - Real.exp (2 * κ)) := by rw [← hsinh_sub]
      _ = (1 + 2 * Real.sinh (2 * κ) * t * r) - t * r * Real.exp (2 * κ) := by ring
      _ = r ^ 2 - t * r * Real.exp (2 * κ) := by linarith [hr_quad]
      _ = Real.exp (4 * κ) * s ^ 2 - Real.exp (4 * κ) * t * s := by rw [← hexp4, ← hrs]
      _ = Real.exp (4 * κ) * s * (s - t) := by ring
  have h1ts_pos : 0 < 1 - t * s := by
    rw [hs_quad]
    positivity
  refine ⟨hp_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12_sub]; positivity
  · rw [h1t_sub]; positivity
  · rw [hp_sub_t]; positivity
  · have hp_def : p = (1 + t) / (2 * (1 + s)) := rfl
    rw [h12_sub, h1t_sub, hp_sub_t, hp_def, hs_quad]
    field_simp
  · have hp_def : p = (1 + t) / (2 * (1 + s)) := rfl
    have hquot : p / ((1 + t) / 2 - p) = s⁻¹ := by
      rw [h1t_sub, hp_def]
      field_simp
    rw [hquot, Real.log_inv]
    dsimp [s, binaryPhi]
    rw [Real.log_mul (Real.exp_pos _).ne' hr_pos.ne', Real.log_exp]
    ring

/-- Explicit zero-anchored left Schrödinger potential `f_{ε,t}` for `(μ, ν_t, c_ε)` with
`f_{ε,t}(-1) = 0` and `f_{ε,t}(+1) = ε * binaryPhi κ t`. -/
def binaryPotentialF (ε κ t : ℝ) : C(BinaryEndpoint, ℝ) :=
  ⟨fun x ↦ if x = binaryPos then ε * binaryPhi κ t else 0, continuous_of_discreteTopology⟩

@[simp]
theorem binaryPotentialF_pos (ε κ t : ℝ) :
    binaryPotentialF ε κ t binaryPos = ε * binaryPhi κ t := by
  simp [binaryPotentialF]

@[simp]
theorem binaryPotentialF_neg (ε κ t : ℝ) :
    binaryPotentialF ε κ t binaryNeg = 0 := by
  simp [binaryPotentialF, binaryNeg_ne_binaryPos]

/-- Matching right Schrödinger potential `g_{ε,t}` paired with `binaryPotentialF ε κ t`. -/
def binaryPotentialG (ε κ t : ℝ) : C(BinaryEndpoint, ℝ) :=
  ⟨fun y ↦ if y = binaryPos then
      ε * (Real.log (((1 + t) / 2 - binaryOptEntry κ t) / ((1 / 2) * ((1 + t) / 2))) + κ)
    else
      ε * (Real.log ((binaryOptEntry κ t - t / 2) / ((1 / 2) * ((1 - t) / 2))) - κ),
    continuous_of_discreteTopology⟩

/-- For `0 < ε` and `|t| < 1`, `(binaryPotentialF ε κ t, binaryPotentialG ε κ t)` solves
`IsSchrodingerPair (binaryCost ε κ) ε binaryUnifMeasure (binaryTiltedMeasure t)`. -/
theorem isSchrodingerPair_binaryPotential {ε : ℝ} (hε : 0 < ε) (κ : ℝ) {t : ℝ} (ht : |t| < 1) :
    IsSchrodingerPair (binaryCost ε κ) ε binaryUnifMeasure (binaryTiltedMeasure t)
      (binaryPotentialF ε κ t) (binaryPotentialG ε κ t) := by
  obtain ⟨hp_pos, _, h1t_sub_pos, hpt_pos, heq_quad, hphi⟩ :=
    binaryOptEntry_equilibrium κ ht
  set p := binaryOptEntry κ t
  have ht_bd := abs_lt.mp ht
  have h1t_pos : 0 < 1 + t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have hν_nn := (binaryTiltedWeight_nonneg_and_sum ht.le).1
  have hμ_nn : ∀ x : BinaryEndpoint, 0 ≤ binaryUnifWeight x :=
    fun _ ↦ by norm_num [binaryUnifWeight]
  have hq1 : 0 < ((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2)) := by positivity
  have hq2 : 0 < (p - t / 2) / ((1 / 2) * ((1 - t) / 2)) := by positivity
  have hpr : 0 < p / ((1 + t) / 2 - p) := div_pos hp_pos h1t_sub_pos
  have hg_pos : binaryPotentialG ε κ t binaryPos =
      ε * (Real.log (((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2))) + κ) := by
    simp [binaryPotentialG, p]
  have hg_neg : binaryPotentialG ε κ t binaryNeg =
      ε * (Real.log ((p - t / 2) / ((1 / 2) * ((1 - t) / 2))) - κ) := by
    simp [binaryPotentialG, binaryNeg_ne_binaryPos, p]
  have hentry_pos_pos : ((1 + t) / 2) *
      Real.exp ((binaryPotentialG ε κ t binaryPos - binaryCost ε κ (binaryPos, binaryPos)) / ε) =
      2 * ((1 + t) / 2 - p) * Real.exp (2 * κ) := by
    rw [hg_pos, binaryCost_apply, binarySign_pos]
    have harg : (ε * (Real.log (((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2))) + κ) -
        (-ε * κ * 1 * 1)) / ε =
        Real.log (((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2))) + 2 * κ := by
      field_simp; ring
    rw [harg, Real.exp_add, Real.exp_log hq1]
    field_simp
  have hentry_pos_neg : ((1 - t) / 2) *
      Real.exp ((binaryPotentialG ε κ t binaryNeg - binaryCost ε κ (binaryPos, binaryNeg)) / ε) =
      2 * (p - t / 2) * Real.exp (-(2 * κ)) := by
    rw [hg_neg, binaryCost_apply, binarySign_pos, binarySign_neg]
    have harg : (ε * (Real.log ((p - t / 2) / ((1 / 2) * ((1 - t) / 2))) - κ) -
        (-ε * κ * 1 * -1)) / ε =
        Real.log ((p - t / 2) / ((1 / 2) * ((1 - t) / 2))) + -(2 * κ) := by
      field_simp; ring
    rw [harg, Real.exp_add, Real.exp_log hq2]
    field_simp
  have hentry_neg_pos : ((1 + t) / 2) *
      Real.exp ((binaryPotentialG ε κ t binaryPos - binaryCost ε κ (binaryNeg, binaryPos)) / ε) =
      2 * ((1 + t) / 2 - p) := by
    rw [hg_pos, binaryCost_apply, binarySign_neg, binarySign_pos]
    have harg : (ε * (Real.log (((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2))) + κ) -
        (-ε * κ * -1 * 1)) / ε =
        Real.log (((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2))) := by
      field_simp; ring
    rw [harg, Real.exp_log hq1]
    field_simp
  have hentry_neg_neg : ((1 - t) / 2) *
      Real.exp ((binaryPotentialG ε κ t binaryNeg - binaryCost ε κ (binaryNeg, binaryNeg)) / ε) =
      2 * (p - t / 2) := by
    rw [hg_neg, binaryCost_apply, binarySign_neg]
    have harg : (ε * (Real.log ((p - t / 2) / ((1 / 2) * ((1 - t) / 2))) - κ) -
        (-ε * κ * -1 * -1)) / ε =
        Real.log ((p - t / 2) / ((1 / 2) * ((1 - t) / 2))) := by
      field_simp; ring
    rw [harg, Real.exp_log hq2]
    field_simp
  rw [isSchrodingerPair_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [sinkhornOpY_def, binaryTiltedMeasure_def,
      ProbabilityTheory.integral_finiteWeightMeasure hν_nn, dotProduct,
      sum_binaryEndpoint, binaryTiltedWeight_pos, binaryTiltedWeight_neg]
    rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl
    · rw [binaryPotentialF_neg, hentry_neg_pos, hentry_neg_neg,
        show 2 * ((1 + t) / 2 - p) + 2 * (p - t / 2) = 1 by ring, Real.log_one, mul_zero]
    · rw [binaryPotentialF_pos, hentry_pos_pos, hentry_pos_neg]
      have hp_minus : p - t / 2 = Real.exp (4 * κ) * (1 / 2 - p) * ((1 + t) / 2 - p) / p := by
        rw [← heq_quad]
        field_simp
      have hexp_prod : Real.exp (4 * κ) * Real.exp (-(2 * κ)) = Real.exp (2 * κ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsum : 2 * ((1 + t) / 2 - p) * Real.exp (2 * κ) +
          2 * (p - t / 2) * Real.exp (-(2 * κ)) =
          (((1 + t) / 2 - p) / p) * Real.exp (2 * κ) := by
        rw [hp_minus]
        calc 2 * ((1 + t) / 2 - p) * Real.exp (2 * κ) +
              2 * (Real.exp (4 * κ) * (1 / 2 - p) * ((1 + t) / 2 - p) / p) * Real.exp (-(2 * κ))
            = 2 * ((1 + t) / 2 - p) * Real.exp (2 * κ) +
                (2 * ((1 / 2 - p) * ((1 + t) / 2 - p) / p)) *
                  (Real.exp (4 * κ) * Real.exp (-(2 * κ))) := by ring
          _ = (2 * ((1 + t) / 2 - p) + 2 * ((1 / 2 - p) * ((1 + t) / 2 - p) / p)) *
                Real.exp (2 * κ) := by rw [hexp_prod]; ring
          _ = (((1 + t) / 2 - p) / p) * Real.exp (2 * κ) := by
                field_simp
                ring
      have hinv : ((1 + t) / 2 - p) / p = (p / ((1 + t) / 2 - p))⁻¹ :=
        (inv_div p ((1 + t) / 2 - p)).symm
      rw [hsum, hinv, Real.log_mul (inv_pos.mpr hpr).ne' (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp, hphi]
      ring
  · rw [sinkhornOpX_def, binaryUnifMeasure_def,
      ProbabilityTheory.integral_finiteWeightMeasure hμ_nn, dotProduct,
      sum_binaryEndpoint]
    simp only [binaryUnifWeight]
    rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · rw [hg_neg, binaryPotentialF_pos, binaryPotentialF_neg, binaryCost_apply, binaryCost_apply,
        binarySign_pos, binarySign_neg]
      have h1 : (ε * binaryPhi κ t - -ε * κ * 1 * -1) / ε = binaryPhi κ t - κ := by
        field_simp
      have h2 : ((0 : ℝ) - -ε * κ * -1 * -1) / ε = κ := by
        field_simp; ring
      rw [h1, h2, hphi]
      have hexp1 : Real.exp (Real.log (p / ((1 + t) / 2 - p)) - 2 * κ - κ) =
          (p / ((1 + t) / 2 - p)) * Real.exp (-(3 * κ)) := by
        rw [show Real.log (p / ((1 + t) / 2 - p)) - 2 * κ - κ =
          Real.log (p / ((1 + t) / 2 - p)) + -(3 * κ) by ring, Real.exp_add, Real.exp_log hpr]
      rw [hexp1]
      have hp_ratio : p / ((1 + t) / 2 - p) =
          Real.exp (4 * κ) * (1 / 2 - p) / (p - t / 2) := by
        rw [div_eq_div_iff h1t_sub_pos.ne' hpt_pos.ne']
        linarith [heq_quad]
      have hexp43 : Real.exp (4 * κ) * Real.exp (-(3 * κ)) = Real.exp κ := by
        rw [← Real.exp_add]; congr 1; ring
      have hsum_neg : 1 / 2 * ((p / ((1 + t) / 2 - p)) * Real.exp (-(3 * κ))) +
          1 / 2 * Real.exp κ =
          (((p - t / 2) / ((1 / 2) * ((1 - t) / 2)))⁻¹) * Real.exp κ := by
        rw [hp_ratio]
        have hrew : (Real.exp (4 * κ) * (1 / 2 - p) / (p - t / 2)) * Real.exp (-(3 * κ)) =
            ((1 / 2 - p) / (p - t / 2)) * Real.exp κ := by
          calc (Real.exp (4 * κ) * (1 / 2 - p) / (p - t / 2)) * Real.exp (-(3 * κ))
              = ((1 / 2 - p) / (p - t / 2)) * (Real.exp (4 * κ) * Real.exp (-(3 * κ))) := by ring
            _ = ((1 / 2 - p) / (p - t / 2)) * Real.exp κ := by rw [hexp43]
        rw [hrew, inv_div]
        have h2pt_pos : 0 < 2 * p - t := by linarith
        field_simp
        ring
      rw [hsum_neg, Real.log_mul (inv_pos.mpr hq2).ne' (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
    · rw [hg_pos, binaryPotentialF_pos, binaryPotentialF_neg, binaryCost_apply, binaryCost_apply,
        binarySign_pos, binarySign_neg]
      have h1 : (ε * binaryPhi κ t - -ε * κ * 1 * 1) / ε = binaryPhi κ t + κ := by
        field_simp; ring
      have h2 : ((0 : ℝ) - -ε * κ * -1 * 1) / ε = -κ := by
        field_simp; ring
      rw [h1, h2, hphi]
      have hexp1 : Real.exp (Real.log (p / ((1 + t) / 2 - p)) - 2 * κ + κ) =
          (p / ((1 + t) / 2 - p)) * Real.exp (-κ) := by
        rw [show Real.log (p / ((1 + t) / 2 - p)) - 2 * κ + κ =
          Real.log (p / ((1 + t) / 2 - p)) + (-κ) by ring, Real.exp_add, Real.exp_log hpr]
      rw [hexp1]
      have hsum_pos : 1 / 2 * ((p / ((1 + t) / 2 - p)) * Real.exp (-κ)) +
          1 / 2 * Real.exp (-κ) =
          ((((1 + t) / 2 - p) / ((1 / 2) * ((1 + t) / 2)))⁻¹) * Real.exp (-κ) := by
        rw [inv_div]
        have h1tp_pos : 0 < 1 + t - 2 * p := by linarith
        field_simp
        ring
      rw [hsum_pos, Real.log_mul (inv_pos.mpr hq1).ne' (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring

/-- Equivalence class `[f_{ε,t}] ∈ PotentialQuotient BinaryEndpoint` of the first Sinkhorn
potential for `(binaryUnifMeasure, binaryTiltedMeasure t, binaryCost ε κ)`. -/
def binaryPotentialQuot (ε κ t : ℝ) : PotentialQuotient BinaryEndpoint :=
  Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) (binaryPotentialF ε κ t)

/-- Definitional expansion of `binaryPotentialQuot`. -/
theorem binaryPotentialQuot_def (ε κ t : ℝ) :
    binaryPotentialQuot ε κ t =
      Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) (binaryPotentialF ε κ t) := by
  rfl

/-- Uniqueness up to additive constants: any Schrödinger potential pair `(f, g)` for
`(binaryCost ε κ, ε, binaryUnifMeasure, binaryTiltedMeasure t)` (`0 < ε`, `|t| < 1`) represents
`binaryPotentialQuot ε κ t`. -/
theorem mkQ_eq_binaryPotentialQuot_of_isSchrodingerPair {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {t : ℝ} (ht : |t| < 1) {f g : C(BinaryEndpoint, ℝ)}
    (hfg : IsSchrodingerPair (binaryCost ε κ) ε binaryUnifMeasure (binaryTiltedMeasure t) f g) :
    Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) f = binaryPotentialQuot ε κ t := by
  have : IsProbabilityMeasure (binaryTiltedMeasure t) :=
    isProbabilityMeasure_binaryTiltedMeasure ht.le
  exact (unique_isSchrodingerPair binaryUnifMeasure (binaryTiltedMeasure t)
    (continuous_binaryCost ε κ) hε hfg (isSchrodingerPair_binaryPotential hε κ ht)).1

/-- Oscillation of any function on `BinaryEndpoint` equals `|h(+1) - h(-1)|`. -/
theorem osc_binaryEndpoint_eq_abs_sub (h : BinaryEndpoint → ℝ) :
    osc h = |h binaryPos - h binaryNeg| := by
  have hbd : BddBelow (Set.range h) := (Set.finite_range h).bddBelow
  have hbu : BddAbove (Set.range h) := (Set.finite_range h).bddAbove
  refine le_antisymm ?_ ?_
  · refine osc_le_of_sub_le fun x x' ↦ ?_
    rcases binaryEndpoint_eq_neg_or_pos x with rfl | rfl <;>
      rcases binaryEndpoint_eq_neg_or_pos x' with rfl | rfl
    · simp
    · linarith [neg_abs_le (h binaryPos - h binaryNeg)]
    · exact le_abs_self _
    · simp
  · rcases le_total 0 (h binaryPos - h binaryNeg) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      exact sub_le_osc hbd hbu binaryPos binaryNeg
    · rw [abs_of_nonpos hnp, neg_sub]
      exact sub_le_osc hbd hbu binaryNeg binaryPos

/-- Quotient supremum distance on `BinaryEndpoint` equals
`|(h₀(+1) - h₀(-1)) - (h₁(+1) - h₁(-1))| / 2`. -/
theorem dist_mkQ_binaryEndpoint_eq (h₀ h₁ : C(BinaryEndpoint, ℝ)) :
    dist (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) h₀)
      (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) h₁) =
      |(h₀ binaryPos - h₀ binaryNeg) - (h₁ binaryPos - h₁ binaryNeg)| / 2 := by
  rw [dist_mkQ_eq_half_osc, osc_binaryEndpoint_eq_abs_sub]
  simp only [ContinuousMap.sub_apply]
  congr 1
  congr 1
  ring

/-- Exact quotient separation `d_∞([f_{ε,t}], [f_{ε,-t}]) = ε * |binaryPhi κ t|` for `0 ≤ ε`. -/
theorem dist_binaryPotentialQuot_neg_eq {ε : ℝ} (hε : 0 ≤ ε) (κ t : ℝ) :
    dist (binaryPotentialQuot ε κ t) (binaryPotentialQuot ε κ (-t)) =
      ε * |binaryPhi κ t| := by
  rw [binaryPotentialQuot_def, binaryPotentialQuot_def, dist_mkQ_binaryEndpoint_eq,
    binaryPotentialF_pos, binaryPotentialF_neg, binaryPotentialF_pos, binaryPotentialF_neg,
    binaryPhi_neg]
  have htwo : (ε * binaryPhi κ t - 0) - (ε * -binaryPhi κ t - 0) =
      2 * (ε * binaryPhi κ t) := by ring
  rw [htwo, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hε]
  ring

private lemma half_le_arsinh_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (u + √(1 + u ^ 2)) := by
  set v := u / 2
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv_half : v ≤ 1 / 2 := by dsimp [v]; linarith
  have h1v_pos : 0 < 1 - v := by linarith
  have hexp_le_inv : Real.exp v ≤ 1 / (1 - v) := by
    have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
    have hmul : Real.exp v * (1 - v) ≤ 1 := by
      calc Real.exp v * (1 - v)
          ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rwa [le_div_iff₀ h1v_pos]
  have hinv_le : 1 / (1 - v) ≤ u + √(1 + u ^ 2) := by
    rw [div_le_iff₀ h1v_pos]
    have hu_eq : u = 2 * v := by dsimp [v]; ring
    rw [hu_eq]
    have hlhs : 1 - 2 * v * (1 - v) ≤ (1 - v) * √(1 + (2 * v) ^ 2) := by
      have hnn_lhs : 0 ≤ 1 - 2 * v + 2 * v ^ 2 := by nlinarith
      have hnn_rhs : 0 ≤ (1 - v) * √(1 + (2 * v) ^ 2) := by positivity
      have hsq : (1 - 2 * v + 2 * v ^ 2) ^ 2 ≤ ((1 - v) * √(1 + (2 * v) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have hle_abs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hnn_lhs, Real.sqrt_sq hnn_rhs] at hle_abs
      linarith
    linarith
  calc u / 2
      = Real.log (Real.exp v) := (Real.log_exp v).symm
    _ ≤ Real.log (u + √(1 + u ^ 2)) := Real.log_le_log (Real.exp_pos v) (hexp_le_inv.trans hinv_le)

/-- Sensitivity lower bound for the binary Sinkhorn potential: for `0 < κ`, `0 < ε`, and
`|t| ≤ binaryTBar κ`, `d_∞([f_{ε,t}], [f_{ε,-t}]) ≥ binarySepSlope κ * ε * |t|`. -/
theorem dist_binaryPotentialQuot_neg_ge {κ ε t : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (ht : |t| ≤ binaryTBar κ) :
    binarySepSlope κ * ε * |t| ≤
      dist (binaryPotentialQuot ε κ t) (binaryPotentialQuot ε κ (-t)) := by
  rw [dist_binaryPotentialQuot_neg_eq hε.le]
  have hm_pos : 0 < binarySepSlope κ := binarySepSlope_pos hκ
  have hsinh_eq : Real.sinh (2 * κ) = 2 * binarySepSlope κ :=
    (two_mul_binarySepSlope_eq_sinh κ).symm
  set u := 2 * binarySepSlope κ * |t|
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    have ht_inv : |t| ≤ 1 / (2 * binarySepSlope κ) :=
      ht.trans (min_le_right (1 / 4) (1 / (2 * binarySepSlope κ)))
    calc u = 2 * binarySepSlope κ * |t| := rfl
      _ ≤ 2 * binarySepSlope κ * (1 / (2 * binarySepSlope κ)) :=
          mul_le_mul_of_nonneg_left ht_inv (by positivity)
      _ = 1 := by field_simp
  have habs_phi : |binaryPhi κ t| = Real.log (u + √(1 + u ^ 2)) := by
    rcases le_total 0 t with ht0 | ht0
    · have hu_t : Real.sinh (2 * κ) * t = u := by
        dsimp [u]; rw [hsinh_eq, abs_of_nonneg ht0]
      have hge1 : 1 ≤ binaryRad κ t := by
        dsimp [binaryRad]
        rw [hu_t]
        have : 1 ≤ √(1 + u ^ 2) := by
          calc (1 : ℝ) = √1 := Real.sqrt_one.symm
            _ ≤ √(1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
        linarith
      rw [binaryPhi, abs_neg, abs_of_nonneg (Real.log_nonneg hge1)]
      dsimp [binaryRad]
      rw [hu_t]
    · have hu_nt : Real.sinh (2 * κ) * (-t) = u := by
        dsimp [u]; rw [hsinh_eq, abs_of_nonpos ht0]
      have hge1 : 1 ≤ binaryRad κ (-t) := by
        dsimp [binaryRad]
        rw [hu_nt]
        have : 1 ≤ √(1 + u ^ 2) := by
          calc (1 : ℝ) = √1 := Real.sqrt_one.symm
            _ ≤ √(1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
        linarith
      rw [← abs_neg (binaryPhi κ t), ← binaryPhi_neg, binaryPhi, abs_neg,
        abs_of_nonneg (Real.log_nonneg hge1)]
      dsimp [binaryRad]
      rw [hu_nt]
  have hphi_lb : binarySepSlope κ * |t| ≤ |binaryPhi κ t| := by
    rw [habs_phi]
    calc binarySepSlope κ * |t|
        = u / 2 := by dsimp [u]; ring
      _ ≤ Real.log (u + √(1 + u ^ 2)) := half_le_arsinh_of_mem_Icc hu0 hu1
  calc binarySepSlope κ * ε * |t|
      = ε * (binarySepSlope κ * |t|) := by ring
    _ ≤ ε * |binaryPhi κ t| := mul_le_mul_of_nonneg_left hphi_lb hε.le

end BinarySensitivity

end Papers.arxiv_2608_29152
