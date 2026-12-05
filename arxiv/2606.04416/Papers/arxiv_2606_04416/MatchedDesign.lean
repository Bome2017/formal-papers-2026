module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matched Observational Study Design, Potential Outcomes, and Sum Statistics

Formalization of the matched observational study design, potential outcomes, one-sided composite
and sharp null hypotheses, directional global null hypothesis, and effect-increasing sum statistics
from Sections 2.1--2.2 and 3.1 of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty
(`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Matched treatment assignments** (`MatchedAssignment`, `treatedIndex`,
  `matchedAssignmentEquiv`, `card_matchedAssignment`, `eq_one_iff_treatedIndex`): binary
  treatment indicators across $I$ matched strata of sizes $n_1, \dots, n_I$ with one treated
  unit per stratum, canonical bijection with $\prod_{i=1}^I \mathrm{Fin}(n_i)$, and cardinality
  $|\Omega| = \prod_{i=1}^I n_i$.
- **Potential outcomes and null hypotheses** (`MatchedPotentialOutcomes`, `realizedResponse`,
  `realizedResponse_eq_realizedOutcome`, `CompositeOneSidedNull`, `SharpNull`,
  `DirectionalGlobalNull`): switching identity linking realized responses to
  `ProbabilityTheory.realizedOutcome`, one-sided composite nulls $H_k$, Fisher's sharp null, and
  the directional global null $H_0 = \bigcap_{k=1}^K H_k$.
- **Effect-increasing sum statistics** (`sumStatistic`, `IsEffectIncreasing`,
  `sumStatistic_le_sharpNull_of_compositeNull`, `tailProb_le_sharpNull_of_compositeNull`):
  $K$-dimensional sum statistics in `EuclideanSpace ℝ (Fin K)` and worst-case sharp-null
  stochastic dominance under $H_k$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Sections 2.1--2.2 and 3.1:
  - Section 2.1 (`sec: notation`): `MatchedAssignment`, `matchedAssignmentEquiv`,
    `card_matchedAssignment`, `treatedIndex`, `eq_one_iff_treatedIndex`,
    `MatchedPotentialOutcomes`, `realizedResponse`, `realizedResponse_eq_realizedOutcome`.
  - Section 2.2 (`sec: randomization-sensitivity`, `\eqref{null-distribution}`):
    `CompositeOneSidedNull`, `SharpNull`, `sumStatistic`, `IsEffectIncreasing`,
    `sumStatistic_le_sharpNull_of_compositeNull`, `tailProb_le_sharpNull_of_compositeNull`.
  - Section 3.1 (`\eqref{null-global}`): `DirectionalGlobalNull`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

open Finset
open scoped BigOperators

@[expose] public section

/-! ### 1. Matched Treatment Assignment Configurations -/

section MatchedAssignment

variable {I : ℕ} {n : Fin I → ℕ}

/-- A treatment assignment configuration in a matched observational study with `I` strata, where
stratum `i` has `n i` individuals, `indicator i j ∈ {0, 1}`, and exactly one individual per
stratum receives treatment (`∑ j, indicator i j = 1`). -/
@[ext]
structure MatchedAssignment (I : ℕ) (n : Fin I → ℕ) where
  /-- Treatment indicator `Z_{ij} ∈ {0, 1}` for subject `j` in matched set `i`. -/
  indicator : ∀ i : Fin I, Fin (n i) → ℝ
  /-- Each indicator takes value `0` (control) or `1` (treatment). -/
  zero_or_one : ∀ i j, indicator i j = 0 ∨ indicator i j = 1
  /-- Within each matched set `i`, exactly one individual receives treatment. -/
  sum_eq_one : ∀ i, ∑ j : Fin (n i), indicator i j = 1

/-- `DFunLike` instance allowing `z : MatchedAssignment I n` to be applied directly as `z i j`. -/
instance instDFunLikeMatchedAssignment (I : ℕ) (n : Fin I → ℕ) :
    DFunLike (MatchedAssignment I n) (Fin I) (fun i ↦ Fin (n i) → ℝ) where
  coe z := z.indicator
  coe_injective z₁ z₂ h := by ext i j; exact congrFun (congrFun h i) j

@[simp, grind =]
theorem indicator_apply (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) :
    z.indicator i j = z i j := rfl

/-- Extensionality for `MatchedAssignment` in terms of function evaluation `z i j`. -/
@[ext]
theorem MatchedAssignment.ext_apply {z₁ z₂ : MatchedAssignment I n}
    (h : ∀ i j, z₁ i j = z₂ i j) : z₁ = z₂ := by ext i j; exact h i j

/-- Each assignment indicator `z i j` is either `0` or `1`. -/
theorem MatchedAssignment.apply_zero_or_one (z : MatchedAssignment I n)
    (i : Fin I) (j : Fin (n i)) : z i j = 0 ∨ z i j = 1 := z.zero_or_one i j

/-- Within each matched set `i`, the treatment indicators sum to `1`. -/
@[simp]
theorem MatchedAssignment.sum_apply_eq_one (z : MatchedAssignment I n) (i : Fin I) :
    ∑ j : Fin (n i), z i j = 1 := z.sum_eq_one i

/-- Each assignment indicator `z i j` is nonnegative. -/
theorem MatchedAssignment.apply_nonneg (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) :
    0 ≤ z i j := by rcases z.apply_zero_or_one i j with h | h <;> simp [h]

/-- Each assignment indicator `z i j` is at most `1`. -/
theorem MatchedAssignment.apply_le_one (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) :
    z i j ≤ 1 := by rcases z.apply_zero_or_one i j with h | h <;> simp [h]

/-- Since `z i j ∈ {0, 1}`, it is idempotent: `z i j * z i j = z i j`. -/
theorem MatchedAssignment.apply_mul_self (z : MatchedAssignment I n)
    (i : Fin I) (j : Fin (n i)) : z i j * z i j = z i j := by
  rcases z.apply_zero_or_one i j with h | h <;> simp [h]

/-- Existence and uniqueness of the treated subject index in each matched set `i`. -/
theorem existsUnique_treatedIndex (z : MatchedAssignment I n) (i : Fin I) :
    ∃! j : Fin (n i), z i j = 1 := by
  classical
  let S : Finset (Fin (n i)) := Finset.univ.filter (fun j ↦ z i j = 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (n i))) (fun j ↦ z i j = 1) (fun j ↦ z i j)
  have hS1 : ∑ j ∈ S, z i j = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2)]; simp [S]
  have hS0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ z i j = 1), z i j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      (z.apply_zero_or_one i j).resolve_right (Finset.mem_filter.mp hj).2
  have hsum1 : (S.card : ℝ) = 1 := by linarith [z.sum_apply_eq_one i]
  have hcard : S.card = 1 := Nat.cast_injective (R := ℝ) (by simpa using hsum1)
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  have hj₀mem : j₀ ∈ S := hj₀ ▸ Finset.mem_singleton_self j₀
  refine ⟨j₀, (Finset.mem_filter.mp hj₀mem).2, fun j hj ↦ ?_⟩
  have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  rw [hj₀] at hjmem; exact Finset.mem_singleton.mp hjmem

/-- The unique treated subject index `j : Fin (n i)` in matched set `i` under assignment `z`. -/
noncomputable def treatedIndex (z : MatchedAssignment I n) (i : Fin I) : Fin (n i) :=
  (existsUnique_treatedIndex z i).exists.choose

/-- The treated subject `treatedIndex z i` has indicator `1`. -/
theorem treatedIndex_spec (z : MatchedAssignment I n) (i : Fin I) :
    z i (treatedIndex z i) = 1 := (existsUnique_treatedIndex z i).exists.choose_spec

/-- In each matched set `i`, `z i j = 1` if and only if `j = treatedIndex z i`. -/
@[simp, grind =]
theorem eq_one_iff_treatedIndex (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) :
    z i j = 1 ↔ j = treatedIndex z i :=
  ⟨fun hj ↦ (existsUnique_treatedIndex z i).unique hj (treatedIndex_spec z i),
    fun h ↦ h ▸ treatedIndex_spec z i⟩

/-- In each matched set `i`, if `j ≠ treatedIndex z i`, then `z i j = 0`. -/
theorem eq_zero_of_ne_treatedIndex (z : MatchedAssignment I n) {i : Fin I} {j : Fin (n i)}
    (hj : j ≠ treatedIndex z i) : z i j = 0 :=
  (z.apply_zero_or_one i j).resolve_right (fun h1 ↦ hj ((eq_one_iff_treatedIndex z i j).mp h1))

/-- In each matched set `i`, `z i j = 0` if and only if `j ≠ treatedIndex z i`. -/
@[simp, grind =]
theorem eq_zero_iff_ne_treatedIndex (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) :
    z i j = 0 ↔ j ≠ treatedIndex z i :=
  ⟨fun h0 heq ↦ by rw [heq, treatedIndex_spec] at h0; norm_num at h0,
    eq_zero_of_ne_treatedIndex z⟩

/-- Distinct subjects in the same matched set cannot both be treated: `z i j * z i j' = 0`. -/
theorem MatchedAssignment.apply_mul_eq_zero_of_ne (z : MatchedAssignment I n)
    {i : Fin I} {j j' : Fin (n i)} (h : j ≠ j') : z i j * z i j' = 0 := by
  by_cases hj : j = treatedIndex z i
  · rw [eq_zero_of_ne_treatedIndex z (fun h' ↦ h (hj.trans h'.symm)), mul_zero]
  · rw [eq_zero_of_ne_treatedIndex z hj, zero_mul]

/-- Summing `z i j * f j` over matched set `i` evaluates `f` at `treatedIndex z i`. -/
@[simp]
theorem sum_mul_eq_treatedIndex (z : MatchedAssignment I n) (i : Fin I) (f : Fin (n i) → ℝ) :
    ∑ j : Fin (n i), z i j * f j = f (treatedIndex z i) := by
  rw [Finset.sum_eq_single (treatedIndex z i)]
  · rw [treatedIndex_spec, one_mul]
  · intro j _ hj; rw [eq_zero_of_ne_treatedIndex z hj, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Summing `f j * z i j` over matched set `i` evaluates `f` at `treatedIndex z i`. -/
@[simp]
theorem sum_mul_eq_treatedIndex' (z : MatchedAssignment I n) (i : Fin I) (f : Fin (n i) → ℝ) :
    ∑ j : Fin (n i), f j * z i j = f (treatedIndex z i) := by
  simp_rw [mul_comm (f _)]; exact sum_mul_eq_treatedIndex z i f

/-- Canonical bijection between matched treatment assignments `MatchedAssignment I n` and
tuples of treated indices `(i : Fin I) → Fin (n i)`. -/
noncomputable def matchedAssignmentEquiv (I : ℕ) (n : Fin I → ℕ) :
    MatchedAssignment I n ≃ ((i : Fin I) → Fin (n i)) where
  toFun z i := treatedIndex z i
  invFun f :=
    { indicator := fun i j ↦ if j = f i then 1 else 0
      zero_or_one := fun i j ↦ by split_ifs <;> simp
      sum_eq_one := fun i ↦ by simp }
  left_inv z := by
    ext i j; change (if j = treatedIndex z i then (1 : ℝ) else 0) = z i j
    split_ifs with h
    · rw [h, treatedIndex_spec]
    · exact (eq_zero_of_ne_treatedIndex z h).symm
  right_inv f := by
    funext i; symm; rw [← eq_one_iff_treatedIndex]
    change (if f i = f i then (1 : ℝ) else 0) = 1; simp

@[simp]
theorem matchedAssignmentEquiv_apply (z : MatchedAssignment I n) (i : Fin I) :
    matchedAssignmentEquiv I n z i = treatedIndex z i := rfl

@[simp]
theorem matchedAssignmentEquiv_symm_apply (f : (i : Fin I) → Fin (n i))
    (i : Fin I) (j : Fin (n i)) :
    (matchedAssignmentEquiv I n).symm f i j = if j = f i then 1 else 0 := rfl

/-- Canonical `Fintype` instance on `MatchedAssignment I n` induced by `matchedAssignmentEquiv`. -/
noncomputable instance instFintypeMatchedAssignment (I : ℕ) (n : Fin I → ℕ) :
    Fintype (MatchedAssignment I n) :=
  Fintype.ofEquiv ((i : Fin I) → Fin (n i)) (matchedAssignmentEquiv I n).symm

/-- Total number of valid treatment assignments: `|\Omega| = \prod_{i=1}^I n_i`. -/
theorem card_matchedAssignment (I : ℕ) (n : Fin I → ℕ) :
    Fintype.card (MatchedAssignment I n) = ∏ i : Fin I, n i := by
  rw [Fintype.card_congr (matchedAssignmentEquiv I n), Fintype.card_pi]; simp

/-- `MatchedAssignment I n` is nonempty if and only if every matched set has `n i > 0`. -/
theorem nonempty_matchedAssignment_iff (I : ℕ) (n : Fin I → ℕ) :
    Nonempty (MatchedAssignment I n) ↔ ∀ i, 0 < n i := by
  rw [(matchedAssignmentEquiv I n).nonempty_congr]
  exact ⟨fun ⟨f⟩ i ↦ Fin.pos (f i), fun hn ↦ ⟨fun i ↦ ⟨0, hn i⟩⟩⟩

/-- When every matched set has positive size `0 < n i`, `MatchedAssignment I n` is nonempty. -/
theorem nonempty_matchedAssignment_of_pos (hn : ∀ i, 0 < n i) :
    Nonempty (MatchedAssignment I n) := (nonempty_matchedAssignment_iff I n).mpr hn

end MatchedAssignment

/-! ### 2. Potential Outcomes, Realized Responses, and Null Hypotheses -/

section PotentialOutcomes

variable {I K : ℕ} {n : Fin I → ℕ}

/-- Potential outcomes `(r_{T_{ijk}}, r_{C_{ijk}})` under treatment and control for each subject
`j` in matched set `i` across `K` outcome variables. -/
@[ext]
structure MatchedPotentialOutcomes (I K : ℕ) (n : Fin I → ℕ) where
  /-- Potential outcome under treatment `r_{T_{ijk}}`. -/
  treated : ∀ i : Fin I, Fin (n i) → Fin K → ℝ
  /-- Potential outcome under control `r_{C_{ijk}}`. -/
  control : ∀ i : Fin I, Fin (n i) → Fin K → ℝ

/-- Observed response `R_{ijk} = Z_{ij} r_{T_{ijk}} + (1 - Z_{ij}) r_{C_{ijk}}` for unit `(i, j)`
and outcome `k` under assignment `z`. -/
def realizedResponse (po : MatchedPotentialOutcomes I K n) (z : MatchedAssignment I n)
    (i : Fin I) (j : Fin (n i)) (k : Fin K) : ℝ :=
  z i j * po.treated i j k + (1 - z i j) * po.control i j k

/-- Definitional equality for `realizedResponse`. -/
theorem realizedResponse_def (po : MatchedPotentialOutcomes I K n) (z : MatchedAssignment I n) :
    realizedResponse po z =
      fun i j k ↦ z i j * po.treated i j k + (1 - z i j) * po.control i j k := rfl

@[simp, grind =]
theorem realizedResponse_apply (po : MatchedPotentialOutcomes I K n) (z : MatchedAssignment I n)
    (i : Fin I) (j : Fin (n i)) (k : Fin K) :
    realizedResponse po z i j k = z i j * po.treated i j k + (1 - z i j) * po.control i j k := rfl

/-- On a treated unit (`z i j = 1`), `realizedResponse` equals `po.treated i j k`. -/
theorem realizedResponse_of_eq_one (po : MatchedPotentialOutcomes I K n)
    {z : MatchedAssignment I n} {i : Fin I} {j : Fin (n i)} (h : z i j = 1) (k : Fin K) :
    realizedResponse po z i j k = po.treated i j k := by rw [realizedResponse_apply, h]; ring

/-- On a control unit (`z i j = 0`), `realizedResponse` equals `po.control i j k`. -/
theorem realizedResponse_of_eq_zero (po : MatchedPotentialOutcomes I K n)
    {z : MatchedAssignment I n} {i : Fin I} {j : Fin (n i)} (h : z i j = 0) (k : Fin K) :
    realizedResponse po z i j k = po.control i j k := by rw [realizedResponse_apply, h]; ring

/-- Consistency bridge connecting `realizedResponse` to `ProbabilityTheory.realizedOutcome` on the
matched-study unit space `Σ i, Fin (n i)`. -/
theorem realizedResponse_eq_realizedOutcome (po : MatchedPotentialOutcomes I K n)
    (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) (k : Fin K) :
    realizedResponse po z i j k =
      ProbabilityTheory.realizedOutcome
        (fun p : Σ i' : Fin I, Fin (n i') ↦ decide (z p.1 p.2 = 1))
        (fun b (p : Σ i' : Fin I, Fin (n i')) ↦
          if b then po.treated p.1 p.2 k else po.control p.1 p.2 k)
        ⟨i, j⟩ := by
  rw [ProbabilityTheory.realizedOutcome_apply]
  rcases z.apply_zero_or_one i j with h | h
  · rw [realizedResponse_of_eq_zero po h k, h]; norm_num
  · rw [realizedResponse_of_eq_one po h k, h]; norm_num

/-- Composite one-sided null hypothesis `H_k : r_{T_{ijk}} ≤ r_{C_{ijk}}` for all `i, j` on
outcome `k`. -/
def CompositeOneSidedNull (po : MatchedPotentialOutcomes I K n) (k : Fin K) : Prop :=
  ∀ i j, po.treated i j k ≤ po.control i j k

/-- Definitional equality for `CompositeOneSidedNull`. -/
theorem compositeOneSidedNull_def (po : MatchedPotentialOutcomes I K n) (k : Fin K) :
    CompositeOneSidedNull po k = (∀ i j, po.treated i j k ≤ po.control i j k) := rfl

@[simp, grind =]
theorem compositeOneSidedNull_iff (po : MatchedPotentialOutcomes I K n) (k : Fin K) :
    CompositeOneSidedNull po k ↔ ∀ i j, po.treated i j k ≤ po.control i j k := Iff.rfl

/-- Fisher's sharp null hypothesis `r_{T_{ijk}} = r_{C_{ijk}}` for all `i, j` on outcome `k`. -/
def SharpNull (po : MatchedPotentialOutcomes I K n) (k : Fin K) : Prop :=
  ∀ i j, po.treated i j k = po.control i j k

/-- Definitional equality for `SharpNull`. -/
theorem sharpNull_def (po : MatchedPotentialOutcomes I K n) (k : Fin K) :
    SharpNull po k = (∀ i j, po.treated i j k = po.control i j k) := rfl

@[simp, grind =]
theorem sharpNull_iff (po : MatchedPotentialOutcomes I K n) (k : Fin K) :
    SharpNull po k ↔ ∀ i j, po.treated i j k = po.control i j k := Iff.rfl

/-- Fisher's sharp null implies the composite one-sided null on outcome `k`. -/
theorem SharpNull.compositeOneSidedNull {po : MatchedPotentialOutcomes I K n} {k : Fin K}
    (h : SharpNull po k) : CompositeOneSidedNull po k := fun i j ↦ (h i j).le

/-- Under Fisher's sharp null on outcome `k`, the realized response equals the control potential
outcome for every assignment `z`. -/
theorem realizedResponse_eq_control_of_sharpNull {po : MatchedPotentialOutcomes I K n} {k : Fin K}
    (h : SharpNull po k) (z : MatchedAssignment I n) (i : Fin I) (j : Fin (n i)) :
    realizedResponse po z i j k = po.control i j k := by rw [realizedResponse_apply, h i j]; ring

/-- Directional global null hypothesis `H_0 = ⋂_{k=1}^K H_k` asserting that every outcome `k`
satisfies the composite one-sided null. -/
def DirectionalGlobalNull (po : MatchedPotentialOutcomes I K n) : Prop :=
  ∀ k : Fin K, CompositeOneSidedNull po k

/-- Definitional equality for `DirectionalGlobalNull`. -/
theorem directionalGlobalNull_def (po : MatchedPotentialOutcomes I K n) :
    DirectionalGlobalNull po = (∀ k : Fin K, CompositeOneSidedNull po k) := rfl

@[simp, grind =]
theorem directionalGlobalNull_iff (po : MatchedPotentialOutcomes I K n) :
    DirectionalGlobalNull po ↔ ∀ k : Fin K, CompositeOneSidedNull po k := Iff.rfl

end PotentialOutcomes

/-! ### 3. Effect-Increasing Sum Statistics and Sharp-Null Dominance -/

section SumStatistics

variable {I K : ℕ} {n : Fin I → ℕ}

/-- Multivariate sum statistic `T(z) ∈ EuclideanSpace ℝ (Fin K)` whose `k`-th coordinate is
`T_k(z) = ∑_{i=1}^I ∑_{j=1}^{n_i} z_{ij} q_{ijk}`. -/
def sumStatistic (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (z : MatchedAssignment I n) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm fun k ↦ ∑ i : Fin I, ∑ j : Fin (n i), z i j * q i j k

/-- Definitional equality for `sumStatistic`. -/
theorem sumStatistic_def (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ) (z : MatchedAssignment I n) :
    sumStatistic q z =
      (WithLp.equiv 2 (Fin K → ℝ)).symm fun k ↦ ∑ i : Fin I, ∑ j : Fin (n i), z i j * q i j k :=
  rfl

@[simp, grind =]
theorem sumStatistic_apply (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (z : MatchedAssignment I n) (k : Fin K) :
    sumStatistic q z k = ∑ i : Fin I, ∑ j : Fin (n i), z i j * q i j k := rfl

/-- Coordinate `k` of `sumStatistic q z` equals the sum over strata of
`q i (treatedIndex z i) k`. -/
theorem sumStatistic_eq_sum_treatedIndex (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (z : MatchedAssignment I n) (k : Fin K) :
    sumStatistic q z k = ∑ i : Fin I, q i (treatedIndex z i) k := by
  rw [sumStatistic_apply]
  exact Finset.sum_congr rfl fun i _ ↦ sum_mul_eq_treatedIndex z i (fun j ↦ q i j k)

/-- A response-dependent score map `q` is effect-increasing if whenever
`0 ≤ (2 z_{ij} - 1)(r^*_{ij} - r_{ij})` for all `(i, j)`, the resulting sum statistic satisfies
`∑ i, ∑ j, z_{ij} q(r)_{ij} ≤ ∑ i, ∑ j, z_{ij} q(r^*)_{ij}`. -/
def IsEffectIncreasing
    (q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ) : Prop :=
  ∀ (z : MatchedAssignment I n) (r rStar : ∀ i : Fin I, Fin (n i) → ℝ),
    (∀ i j, 0 ≤ (2 * z i j - 1) * (rStar i j - r i j)) →
    ∑ i, ∑ j, z i j * q r i j ≤ ∑ i, ∑ j, z i j * q rStar i j

/-- Definitional equality for `IsEffectIncreasing`. -/
theorem isEffectIncreasing_def
    (q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ) :
    IsEffectIncreasing q =
      (∀ (z : MatchedAssignment I n) (r rStar : ∀ i : Fin I, Fin (n i) → ℝ),
        (∀ i j, 0 ≤ (2 * z i j - 1) * (rStar i j - r i j)) →
        ∑ i, ∑ j, z i j * q r i j ≤ ∑ i, ∑ j, z i j * q rStar i j) := rfl

@[simp, grind =]
theorem isEffectIncreasing_iff
    (q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ) :
    IsEffectIncreasing q ↔
      ∀ (z : MatchedAssignment I n) (r rStar : ∀ i : Fin I, Fin (n i) → ℝ),
        (∀ i j, 0 ≤ (2 * z i j - 1) * (rStar i j - r i j)) →
        ∑ i, ∑ j, z i j * q r i j ≤ ∑ i, ∑ j, z i j * q rStar i j := Iff.rfl

/-- The identity response score `q r = r` is effect-increasing. -/
theorem isEffectIncreasing_id :
    IsEffectIncreasing (fun (r : ∀ i : Fin I, Fin (n i) → ℝ) ↦ r) := by
  intro z r rStar hle
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hij := hle i j
  rcases z.apply_zero_or_one i j with hz | hz <;> rw [hz] at hij ⊢ <;> linarith

/-- Under the composite one-sided null `CompositeOneSidedNull po k` and an effect-increasing
statistic `q`, the observed sum statistic is dominated pointwise in `z` by the sharp-null sum
statistic evaluated at control potential outcomes `po.control`. -/
theorem sumStatistic_le_sharpNull_of_compositeNull
    {po : MatchedPotentialOutcomes I K n} {k : Fin K} (hnull : CompositeOneSidedNull po k)
    {q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ}
    (hq : IsEffectIncreasing q) (z : MatchedAssignment I n) :
    ∑ i, ∑ j, z i j * q (fun i j ↦ realizedResponse po z i j k) i j ≤
      ∑ i, ∑ j, z i j * q (fun i j ↦ po.control i j k) i j := by
  refine hq z (fun i j ↦ realizedResponse po z i j k) (fun i j ↦ po.control i j k) fun i j ↦ ?_
  rcases z.apply_zero_or_one i j with hz | hz
  · rw [realizedResponse_of_eq_zero po hz k, hz]; norm_num
  · rw [realizedResponse_of_eq_one po hz k, hz]; linarith [hnull i j]

/-- Under `CompositeOneSidedNull po k` and `IsEffectIncreasing q`, for any nonnegative assignment
weights `p : MatchedAssignment I n → ℝ` and threshold `v : ℝ`, the upper-tail probability under
`po` is bounded above by the sharp-null upper-tail probability at `po.control`. -/
theorem tailProb_le_sharpNull_of_compositeNull
    {po : MatchedPotentialOutcomes I K n} {k : Fin K} (hnull : CompositeOneSidedNull po k)
    {q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ}
    (hq : IsEffectIncreasing q) {p : MatchedAssignment I n → ℝ} (hp : ∀ z, 0 ≤ p z) (v : ℝ) :
    ∑ z : MatchedAssignment I n,
      {z' : MatchedAssignment I n |
        v ≤ ∑ i, ∑ j, z' i j * q (fun i j ↦ realizedResponse po z' i j k) i j}.indicator p z ≤
    ∑ z : MatchedAssignment I n,
      {z' : MatchedAssignment I n |
        v ≤ ∑ i, ∑ j, z' i j * q (fun i j ↦ po.control i j k) i j}.indicator p z := by
  refine Finset.sum_le_sum fun z _ ↦ Set.indicator_le_indicator_of_subset (fun z' hz' ↦ ?_) hp z
  exact le_trans hz' (sumStatistic_le_sharpNull_of_compositeNull hnull hq z')

/-- Under Fisher's sharp null `SharpNull po k`, the observed sum statistic equals the sharp-null
sum statistic evaluated at `po.control`. -/
theorem sumStatistic_eq_sharpNull_of_sharpNull
    {po : MatchedPotentialOutcomes I K n} {k : Fin K} (hsharp : SharpNull po k)
    (q : (∀ i : Fin I, Fin (n i) → ℝ) → ∀ i : Fin I, Fin (n i) → ℝ)
    (z : MatchedAssignment I n) :
    ∑ i, ∑ j, z i j * q (fun i j ↦ realizedResponse po z i j k) i j =
      ∑ i, ∑ j, z i j * q (fun i j ↦ po.control i j k) i j := by
  have hfun : (fun i j ↦ realizedResponse po z i j k) = fun i j ↦ po.control i j k := by
    ext i j; exact realizedResponse_eq_control_of_sharpNull hsharp z i j
  rw [hfun]

end SumStatistics

end

end Papers.arxiv_2606_04416
