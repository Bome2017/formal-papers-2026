module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2610_33035.Defs
public import Papers.arxiv_2610_33035.MaxEntropy
public import Papers.arxiv_2610_33035.SteadyState

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Length-Tuned Succession Matrices and Recursive Expected Lengths

This module defines the odds-scaled stopping weights `T_i(λ)`, the rescaled succession matrix
`M(λ)`, the recursive remaining-length functions for `terminate`, `keepFirst`, and `sarw`, and
the expected ballot length function `tunedExpectedLength` from Section 5 (`sec:tuning-length`) of
Duchin and Tapp (`arXiv:2610.33035v1`).

## Main declarations

- `tunedStoppingWeight`, `tunedStoppingWeight_odds`, `tendsto_tunedStoppingWeight_atTop`.
- `tunedMatrix`, `isStochasticMatrix_tunedMatrix`, `isTwoSided_tunedMatrix`.
- `termRemLen`, `sarwRemLen`, `kfExitProb`, `kfRemLen`, `ruleRemLen`, `tunedExpectedLength`.

## Source correspondence

- Section 5 (`sec:tuning-length`, L469–512).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped Matrix

section LengthTuningBase

private lemma continuousOn_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {C : Type*}

/-- Modified stopping weight `T_i(λ) = λ T_i / (1 - T_i + λ T_i)` obtained by multiplying
stopping odds by `λ ≥ 0` (Section 5, L478). -/
noncomputable def tunedStoppingWeight (T lam : ℝ) : ℝ :=
  (lam * T) / (1 - T + lam * T)

/-- Definitional unfolding of `tunedStoppingWeight`. -/
lemma tunedStoppingWeight_def (T lam : ℝ) :
    tunedStoppingWeight T lam = (lam * T) / (1 - T + lam * T) := by
  unfold tunedStoppingWeight; rfl

@[simp]
lemma tunedStoppingWeight_zero (T : ℝ) : tunedStoppingWeight T 0 = 0 := by
  simp [tunedStoppingWeight_def]

@[simp]
lemma tunedStoppingWeight_one (T : ℝ) : tunedStoppingWeight T 1 = T := by
  simp [tunedStoppingWeight_def]

lemma tunedStoppingWeight_denom_pos {T lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hlam : 0 ≤ lam) : 0 < 1 - T + lam * T := by
  have h1 : 0 < 1 - T := sub_pos.mpr hT1
  have h2 : 0 ≤ lam * T := mul_nonneg hlam hT0
  linarith

lemma tunedStoppingWeight_nonneg {T lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hlam : 0 ≤ lam) :
    0 ≤ tunedStoppingWeight T lam := by
  rw [tunedStoppingWeight_def]
  exact div_nonneg (mul_nonneg hlam hT0) (tunedStoppingWeight_denom_pos hT0 hT1 hlam).le

lemma tunedStoppingWeight_pos {T lam : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (hlam : 0 < lam) :
    0 < tunedStoppingWeight T lam := by
  rw [tunedStoppingWeight_def]
  exact div_pos (mul_pos hlam hT0) (tunedStoppingWeight_denom_pos hT0.le hT1 hlam.le)

lemma one_sub_tunedStoppingWeight {T lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hlam : 0 ≤ lam) :
    1 - tunedStoppingWeight T lam = (1 - T) / (1 - T + lam * T) := by
  have hd : 1 - T + lam * T ≠ 0 := (tunedStoppingWeight_denom_pos hT0 hT1 hlam).ne'
  rw [tunedStoppingWeight_def]
  field_simp [hd]
  ring

lemma tunedStoppingWeight_lt_one {T lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hlam : 0 ≤ lam) :
    tunedStoppingWeight T lam < 1 := by
  have hsub : 0 < 1 - tunedStoppingWeight T lam := by
    rw [one_sub_tunedStoppingWeight hT0 hT1 hlam]
    exact div_pos (sub_pos.mpr hT1) (tunedStoppingWeight_denom_pos hT0 hT1 hlam)
  linarith

/-- Odds scaling relation `T(λ) / (1 - T(λ)) = λ · (T / (1 - T))` (Section 5, L477). -/
theorem tunedStoppingWeight_odds {T lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hlam : 0 ≤ lam) :
    tunedStoppingWeight T lam / (1 - tunedStoppingWeight T lam) = lam * (T / (1 - T)) := by
  have h1T : 1 - T ≠ 0 := (sub_pos.mpr hT1).ne'
  have hd : 1 - T + lam * T ≠ 0 := (tunedStoppingWeight_denom_pos hT0 hT1 hlam).ne'
  rw [one_sub_tunedStoppingWeight hT0 hT1 hlam, tunedStoppingWeight_def]
  field_simp [h1T, hd]

lemma continuousOn_tunedStoppingWeight {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) :
    ContinuousOn (tunedStoppingWeight T) (Set.Ici 0) := by
  refine ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun lam hlam ↦ ?_
  exact (tunedStoppingWeight_denom_pos hT0 hT1 hlam).ne'

lemma monotoneOn_tunedStoppingWeight {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) :
    MonotoneOn (tunedStoppingWeight T) (Set.Ici 0) := by
  intro a ha b hb hab
  have hd1 := tunedStoppingWeight_denom_pos hT0 hT1 ha
  have hd2 := tunedStoppingWeight_denom_pos hT0 hT1 hb
  rw [tunedStoppingWeight_def, tunedStoppingWeight_def, div_le_div_iff₀ hd1 hd2]
  have h1T : 0 < 1 - T := sub_pos.mpr hT1
  nlinarith [mul_nonneg h1T.le (sub_nonneg.mpr hab)]

/-- As `λ → ∞`, `tunedStoppingWeight T λ → 1` whenever `0 < T < 1` (Section 5, L480). -/
theorem tendsto_tunedStoppingWeight_atTop {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    Filter.Tendsto (tunedStoppingWeight T) Filter.atTop (nhds 1) := by
  have hlim_inv : Filter.Tendsto (fun lam : ℝ ↦ (1 - T) * lam⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1 - T)
  have hdenom : Filter.Tendsto (fun lam : ℝ ↦ (1 - T) * lam⁻¹ + T) Filter.atTop (nhds T) := by
    simpa using hlim_inv.add_const T
  have hquot : Filter.Tendsto (fun lam : ℝ ↦ T / ((1 - T) * lam⁻¹ + T))
      Filter.atTop (nhds (T / T)) :=
    tendsto_const_nhds.div hdenom hT0.ne'
  rw [div_self hT0.ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hd : 1 - T + lam * T ≠ 0 := (tunedStoppingWeight_denom_pos hT0.le hT1 hlam.le).ne'
  rw [tunedStoppingWeight_def]
  field_simp [hlam_ne, hd]

/-- The length-tuned succession matrix `M(λ)` obtained by replacing each stopping weight `T_i`
with `T_i(λ)` and rescaling candidate transitions proportionally (Section 5, L483–487). -/
noncomputable def tunedMatrix (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) :
    Matrix (Option C) (Option C) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | none, _ => M none y
    | some i, none => tunedStoppingWeight (M (some i) none) lam
    | some i, some j =>
        M (some i) (some j) *
          (1 - tunedStoppingWeight (M (some i) none) lam) / (1 - M (some i) none)

@[simp]
lemma tunedMatrix_none (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (y : Option C) :
    tunedMatrix M lam none y = M none y := by
  unfold tunedMatrix; rfl

@[simp]
lemma tunedMatrix_some_none (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (i : C) :
    tunedMatrix M lam (some i) none = tunedStoppingWeight (M (some i) none) lam := by
  unfold tunedMatrix; rfl

@[simp]
lemma tunedMatrix_some_some (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (i j : C) :
    tunedMatrix M lam (some i) (some j) =
      M (some i) (some j) *
        (1 - tunedStoppingWeight (M (some i) none) lam) / (1 - M (some i) none) := by
  unfold tunedMatrix; rfl

lemma tunedMatrix_some_some_eq_div {M : Matrix (Option C) (Option C) ℝ} {i : C}
    (hT0 : 0 ≤ M (some i) none) (hT1 : M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) (j : C) :
    tunedMatrix M lam (some i) (some j) =
      M (some i) (some j) / (1 - M (some i) none + lam * M (some i) none) := by
  have h1T : 1 - M (some i) none ≠ 0 := (sub_pos.mpr hT1).ne'
  rw [tunedMatrix_some_some, one_sub_tunedStoppingWeight hT0 hT1 hlam]
  field_simp [h1T]

/-- For a row-stochastic matrix `M` with `M (some i) none < 1` and `λ ≥ 0`, `tunedMatrix M λ` is
row-stochastic. -/
theorem isStochasticMatrix_tunedMatrix [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hT1 : ∀ i : C, M (some i) none < 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ProbabilityTheory.IsStochasticMatrix (tunedMatrix M lam) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | none => rw [tunedMatrix_none]; exact hstoch.1 none y
    | some i =>
      cases y with
      | none =>
        rw [tunedMatrix_some_none]
        exact tunedStoppingWeight_nonneg (hstoch.1 (some i) none) (hT1 i) hlam
      | some j =>
        rw [tunedMatrix_some_some_eq_div (hstoch.1 (some i) none) (hT1 i) hlam]
        exact div_nonneg (hstoch.1 (some i) (some j))
          (tunedStoppingWeight_denom_pos (hstoch.1 (some i) none) (hT1 i) hlam).le
  · cases x with
    | none =>
      simp_rw [tunedMatrix_none]
      exact hstoch.2 none
    | some i =>
      rw [Fintype.sum_option, tunedMatrix_some_none]
      simp_rw [tunedMatrix_some_some]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hrow := hstoch.2 (some i)
      rw [Fintype.sum_option] at hrow
      have hsum_cand : ∑ j : C, M (some i) (some j) = 1 - M (some i) none := by linarith
      have h1T : 1 - M (some i) none ≠ 0 := (sub_pos.mpr (hT1 i)).ne'
      rw [hsum_cand, mul_div_cancel_left₀ _ h1T]
      ring

/-- When `M` is two-sided, `M (some i) none < 1`, and `λ > 0`, `tunedMatrix M λ` is two-sided. -/
theorem isTwoSided_tunedMatrix {M : Matrix (Option C) (Option C) ℝ} (htwo : IsTwoSided M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 < lam) :
    IsTwoSided (tunedMatrix M lam) := by
  have htwo' := (isTwoSided_iff M).mp htwo
  rw [isTwoSided_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [tunedMatrix_none]; exact htwo'.1 i
  · rw [tunedMatrix_some_none]
    exact tunedStoppingWeight_pos (htwo'.2 i) (hT1 i) hlam

/-- Conditional candidate-to-candidate transition probability `M_{ij} / (1 - T_i)` given that the
walk does not stop at `i`. -/
noncomputable def candTransProb (M : Matrix (Option C) (Option C) ℝ) (i j : C) : ℝ :=
  M (some i) (some j) / (1 - M (some i) none)

lemma candTransProb_nonneg [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hT1 : ∀ i : C, M (some i) none < 1)
    (i j : C) : 0 ≤ candTransProb M i j :=
  div_nonneg (hstoch.1 (some i) (some j)) (sub_pos.mpr (hT1 i)).le

lemma sum_candTransProb_eq_one [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hT1 : ∀ i : C, M (some i) none < 1)
    (i : C) : ∑ j : C, candTransProb M i j = 1 := by
  unfold candTransProb
  rw [← Finset.sum_div]
  have hrow := hstoch.2 (some i)
  rw [Fintype.sum_option] at hrow
  have hsum : ∑ j : C, M (some i) (some j) = 1 - M (some i) none := by linarith
  rw [hsum]
  exact div_self (sub_pos.mpr (hT1 i)).ne'

lemma sum_candTransProb_sdiff_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) (V : Finset C) (i : C) :
    ∑ j ∈ Finset.univ \ V, candTransProb M i j ≤ 1 := by
  calc
    ∑ j ∈ Finset.univ \ V, candTransProb M i j ≤ ∑ j : C, candTransProb M i j :=
      Finset.sum_le_univ_sum_of_nonneg (candTransProb_nonneg hstoch hT1 i)
    _ = 1 := sum_candTransProb_eq_one hstoch hT1 i

lemma tunedMatrix_some_some_factor (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ)
    (i j : C) :
    tunedMatrix M lam (some i) (some j) =
      (1 - tunedStoppingWeight (M (some i) none) lam) * candTransProb M i j := by
  rw [tunedMatrix_some_some, candTransProb]
  ring

/-- Bounded-depth recursive remaining expected ballot length after reaching candidate `i` with
already-visited set `V` under `.terminate` (`L500`). -/
noncomputable def termRemLen [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) : ℕ → Finset C → C → ℝ
  | 0, _, _ => 0
  | n + 1, V, i =>
      (1 - tunedStoppingWeight (M (some i) none) lam) *
        ∑ c ∈ Finset.univ \ V, candTransProb M i c * (1 + termRemLen M lam n (insert c V) c)

@[simp]
lemma termRemLen_zero [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i : C) :
    termRemLen M lam 0 V i = 0 := by
  rfl

@[simp]
lemma termRemLen_succ [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (n : ℕ) (V : Finset C) (i : C) :
    termRemLen M lam (n + 1) V i =
      (1 - tunedStoppingWeight (M (some i) none) lam) *
        ∑ c ∈ Finset.univ \ V,
          candTransProb M i c * (1 + termRemLen M lam n (insert c V) c) := by
  rfl

lemma termRemLen_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), 0 ≤ termRemLen M lam n V i
  | 0, _, _ => le_rfl
  | n + 1, V, i => by
    simp only [termRemLen]
    refine mul_nonneg ?_ (Finset.sum_nonneg fun c _ ↦ ?_)
    · linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) hlam]
    · exact mul_nonneg (candTransProb_nonneg hstoch hT1 i c)
        (by linarith [termRemLen_nonneg hstoch hT1 hlam n (insert c V) c])

lemma termRemLen_le_nat [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), termRemLen M lam n V i ≤ (n : ℝ)
  | 0, _, _ => by simp [termRemLen]
  | n + 1, V, i => by
    simp only [termRemLen, Nat.cast_add, Nat.cast_one]
    have hstop_le : 1 - tunedStoppingWeight (M (some i) none) lam ≤ 1 := by
      linarith [tunedStoppingWeight_nonneg (hstoch.1 (some i) none) (hT1 i) hlam]
    have hstop_nn : 0 ≤ 1 - tunedStoppingWeight (M (some i) none) lam := by
      linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) hlam]
    have hsum_le :
        (∑ c ∈ Finset.univ \ V,
          candTransProb M i c * (1 + termRemLen M lam n (insert c V) c)) ≤ (n : ℝ) + 1 := by
      calc
        ∑ c ∈ Finset.univ \ V, candTransProb M i c * (1 + termRemLen M lam n (insert c V) c)
          ≤ ∑ c ∈ Finset.univ \ V, candTransProb M i c * (1 + (n : ℝ)) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (by linarith [termRemLen_le_nat hstoch hT1 hlam n (insert c V) c])
              (candTransProb_nonneg hstoch hT1 i c)
        _ = (∑ c ∈ Finset.univ \ V, candTransProb M i c) * (1 + (n : ℝ)) :=
            (Finset.sum_mul ..).symm
        _ ≤ 1 * (1 + (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (sum_candTransProb_sdiff_le_one hstoch hT1 V i) (by positivity)
        _ = (n : ℝ) + 1 := by ring
    nlinarith

lemma continuousOn_termRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C), ContinuousOn (fun lam ↦ termRemLen M lam n V i) (Set.Ici 0)
  | 0, _, _ => continuousOn_const
  | n + 1, V, i => by
    simp only [termRemLen]
    refine (continuousOn_const.sub
      (continuousOn_tunedStoppingWeight (hstoch.1 (some i) none) (hT1 i))).mul ?_
    refine continuousOn_finset_sum _ fun c _ ↦ continuousOn_const.mul ?_
    exact continuousOn_const.add (continuousOn_termRemLen hstoch hT1 n (insert c V) c)

lemma antitoneOn_termRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C), AntitoneOn (fun lam ↦ termRemLen M lam n V i) (Set.Ici 0)
  | 0, _, _ => fun _ _ _ _ _ ↦ le_rfl
  | n + 1, V, i => by
    intro a ha b hb hab
    simp only [termRemLen]
    have h1a : 0 ≤ 1 - tunedStoppingWeight (M (some i) none) a := by
      linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) ha]
    have h1ab : 1 - tunedStoppingWeight (M (some i) none) b ≤
        1 - tunedStoppingWeight (M (some i) none) a :=
      sub_le_sub_left (monotoneOn_tunedStoppingWeight (hstoch.1 (some i) none) (hT1 i) ha hb hab) 1
    have hsum_b_nn : 0 ≤ ∑ c ∈ Finset.univ \ V,
        candTransProb M i c * (1 + termRemLen M b n (insert c V) c) :=
      Finset.sum_nonneg fun c _ ↦ mul_nonneg (candTransProb_nonneg hstoch hT1 i c)
        (by linarith [termRemLen_nonneg hstoch hT1 hb n (insert c V) c])
    have hsum_le : (∑ c ∈ Finset.univ \ V,
        candTransProb M i c * (1 + termRemLen M b n (insert c V) c)) ≤
        ∑ c ∈ Finset.univ \ V,
        candTransProb M i c * (1 + termRemLen M a n (insert c V) c) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (by linarith [antitoneOn_termRemLen hstoch hT1 n (insert c V) c ha hb hab])
        (candTransProb_nonneg hstoch hT1 i c)
    exact mul_le_mul h1ab hsum_le hsum_b_nn h1a

lemma tendsto_termRemLen_atTop [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C),
      Filter.Tendsto (fun lam ↦ termRemLen M lam n V i) Filter.atTop (nhds 0)
  | 0, _, _ => tendsto_const_nhds
  | n + 1, V, i => by
    have htwo' := (isTwoSided_iff M).mp htwo
    have h0 : Filter.Tendsto (fun lam ↦ 1 - tunedStoppingWeight (M (some i) none) lam)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_tunedStoppingWeight_atTop (htwo'.2 i) (hT1 i))
    have hbound : Filter.Tendsto
        (fun lam ↦ (1 - tunedStoppingWeight (M (some i) none) lam) * ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      simpa using h0.mul_const ((n : ℝ) + 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
      exact termRemLen_nonneg hstoch hT1 hlam (n + 1) V i
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
      simp only [termRemLen]
      have h1_nn : 0 ≤ 1 - tunedStoppingWeight (M (some i) none) lam := by
        linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) hlam]
      have hsum_le : (∑ c ∈ Finset.univ \ V,
          candTransProb M i c * (1 + termRemLen M lam n (insert c V) c)) ≤ (n : ℝ) + 1 := by
        calc
          ∑ c ∈ Finset.univ \ V, candTransProb M i c * (1 + termRemLen M lam n (insert c V) c)
            ≤ ∑ c ∈ Finset.univ \ V, candTransProb M i c * (1 + (n : ℝ)) := by
              refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
                (by linarith [termRemLen_le_nat hstoch hT1 hlam n (insert c V) c])
                (candTransProb_nonneg hstoch hT1 i c)
          _ = (∑ c ∈ Finset.univ \ V, candTransProb M i c) * (1 + (n : ℝ)) :=
              (Finset.sum_mul ..).symm
          _ ≤ 1 * (1 + (n : ℝ)) := mul_le_mul_of_nonneg_right
              (sum_candTransProb_sdiff_le_one hstoch hT1 V i) (by positivity)
          _ = (n : ℝ) + 1 := by ring
      exact mul_le_mul_of_nonneg_left hsum_le h1_nn

/-- Bounded-depth recursive remaining expected ballot length after reaching candidate `i` with
already-visited set `V` under `.sarw` (`L504`). -/
noncomputable def sarwRemLen [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) : ℕ → Finset C → C → ℝ
  | 0, _, _ => 0
  | n + 1, V, i =>
      let u := ∑ c ∈ Finset.univ \ V, candTransProb M i c
      if u = 0 then 0
      else
        let t := tunedStoppingWeight (M (some i) none) lam
        (((1 - t) * u) / (t + (1 - t) * u)) *
          ∑ c ∈ Finset.univ \ V, (candTransProb M i c / u) * (1 + sarwRemLen M lam n (insert c V) c)

@[simp]
lemma sarwRemLen_zero [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i : C) :
    sarwRemLen M lam 0 V i = 0 := by
  rfl

@[simp]
lemma sarwRemLen_succ [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (n : ℕ) (V : Finset C) (i : C) :
    sarwRemLen M lam (n + 1) V i =
      let u := ∑ c ∈ Finset.univ \ V, candTransProb M i c
      if u = 0 then 0
      else
        let t := tunedStoppingWeight (M (some i) none) lam
        (((1 - t) * u) / (t + (1 - t) * u)) *
          ∑ c ∈ Finset.univ \ V,
            (candTransProb M i c / u) * (1 + sarwRemLen M lam n (insert c V) c) := by
  rfl

lemma sarwStopFactor_denom_pos {T u lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hu : 0 < u) (hlam : 0 ≤ lam) :
    0 < tunedStoppingWeight T lam + (1 - tunedStoppingWeight T lam) * u := by
  have ht_nn := tunedStoppingWeight_nonneg hT0 hT1 hlam
  have h1t_pos : 0 < 1 - tunedStoppingWeight T lam := by
    linarith [tunedStoppingWeight_lt_one hT0 hT1 hlam]
  linarith [mul_pos h1t_pos hu]

lemma sarwStopFactor_nonneg {T u lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hu : 0 < u) (hlam : 0 ≤ lam) :
    0 ≤ ((1 - tunedStoppingWeight T lam) * u) /
      (tunedStoppingWeight T lam + (1 - tunedStoppingWeight T lam) * u) := by
  have h1t_nn : 0 ≤ 1 - tunedStoppingWeight T lam := by
    linarith [tunedStoppingWeight_lt_one hT0 hT1 hlam]
  exact div_nonneg (mul_nonneg h1t_nn hu.le) (sarwStopFactor_denom_pos hT0 hT1 hu hlam).le

lemma sarwStopFactor_le_one {T u lam : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hu : 0 < u) (hlam : 0 ≤ lam) :
    ((1 - tunedStoppingWeight T lam) * u) /
      (tunedStoppingWeight T lam + (1 - tunedStoppingWeight T lam) * u) ≤ 1 := by
  rw [div_le_one (sarwStopFactor_denom_pos hT0 hT1 hu hlam)]
  linarith [tunedStoppingWeight_nonneg hT0 hT1 hlam]

lemma sarwStopFactor_antitoneOn {T u : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hu : 0 < u) :
    AntitoneOn (fun lam ↦ ((1 - tunedStoppingWeight T lam) * u) /
      (tunedStoppingWeight T lam + (1 - tunedStoppingWeight T lam) * u)) (Set.Ici 0) := by
  intro a ha b hb hab
  have hda := sarwStopFactor_denom_pos hT0 hT1 hu ha
  have hdb := sarwStopFactor_denom_pos hT0 hT1 hu hb
  rw [div_le_div_iff₀ hdb hda]
  have hta := tunedStoppingWeight_nonneg hT0 hT1 ha
  have htb := tunedStoppingWeight_nonneg hT0 hT1 hb
  have htab := monotoneOn_tunedStoppingWeight hT0 hT1 ha hb hab
  nlinarith

lemma sarwRemLen_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), 0 ≤ sarwRemLen M lam n V i
  | 0, _, _ => le_rfl
  | n + 1, V, i => by
    simp only [sarwRemLen]
    split_ifs with hu
    · exact le_rfl
    · have hu_pos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 i c)
          (Ne.symm hu)
      refine mul_nonneg (sarwStopFactor_nonneg (hstoch.1 (some i) none) (hT1 i) hu_pos hlam) ?_
      refine Finset.sum_nonneg fun c _ ↦ mul_nonneg
        (div_nonneg (candTransProb_nonneg hstoch hT1 i c) hu_pos.le)
        (by linarith [sarwRemLen_nonneg hstoch hT1 hlam n (insert c V) c])

lemma sarwRemLen_le_nat [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), sarwRemLen M lam n V i ≤ (n : ℝ)
  | 0, _, _ => by simp [sarwRemLen]
  | n + 1, V, i => by
    simp only [sarwRemLen, Nat.cast_add, Nat.cast_one]
    split_ifs with hu
    · positivity
    · have hu_pos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 i c)
          (Ne.symm hu)
      have hf_nn := sarwStopFactor_nonneg (hstoch.1 (some i) none) (hT1 i) hu_pos hlam
      have hf_le := sarwStopFactor_le_one (hstoch.1 (some i) none) (hT1 i) hu_pos hlam
      have hsum_le :
          (∑ c ∈ Finset.univ \ V,
            (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
              (1 + sarwRemLen M lam n (insert c V) c)) ≤ (n : ℝ) + 1 := by
        calc
          ∑ c ∈ Finset.univ \ V,
              (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
                (1 + sarwRemLen M lam n (insert c V) c)
            ≤ ∑ c ∈ Finset.univ \ V,
                (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
                  (1 + (n : ℝ)) := by
              refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
                (by linarith [sarwRemLen_le_nat hstoch hT1 hlam n (insert c V) c])
                (div_nonneg (candTransProb_nonneg hstoch hT1 i c) hu_pos.le)
          _ = ((∑ c ∈ Finset.univ \ V, candTransProb M i c) /
                (∑ d ∈ Finset.univ \ V, candTransProb M i d)) * (1 + (n : ℝ)) := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
          _ = 1 * (1 + (n : ℝ)) := by rw [div_self hu]
          _ = (n : ℝ) + 1 := by ring
      nlinarith

lemma continuousOn_sarwRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C), ContinuousOn (fun lam ↦ sarwRemLen M lam n V i) (Set.Ici 0)
  | 0, _, _ => continuousOn_const
  | n + 1, V, i => by
    simp only [sarwRemLen]
    split_ifs with hu
    · exact continuousOn_const
    · have hu_pos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 i c)
          (Ne.symm hu)
      have ht_cont := continuousOn_tunedStoppingWeight (hstoch.1 (some i) none) (hT1 i)
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.div ((continuousOn_const.sub ht_cont).mul continuousOn_const)
          (ht_cont.add ((continuousOn_const.sub ht_cont).mul continuousOn_const))
          fun lam hlam ↦ ?_
        exact (sarwStopFactor_denom_pos (hstoch.1 (some i) none) (hT1 i) hu_pos hlam).ne'
      · refine continuousOn_finset_sum _ fun c _ ↦ continuousOn_const.mul ?_
        exact continuousOn_const.add (continuousOn_sarwRemLen hstoch hT1 n (insert c V) c)

lemma antitoneOn_sarwRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C), AntitoneOn (fun lam ↦ sarwRemLen M lam n V i) (Set.Ici 0)
  | 0, _, _ => fun _ _ _ _ _ ↦ le_rfl
  | n + 1, V, i => by
    intro a ha b hb hab
    simp only [sarwRemLen]
    split_ifs with hu
    · exact le_rfl
    · have hu_pos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 i c)
          (Ne.symm hu)
      have hfa := sarwStopFactor_nonneg (hstoch.1 (some i) none) (hT1 i) hu_pos ha
      have hfab := sarwStopFactor_antitoneOn (hstoch.1 (some i) none) (hT1 i) hu_pos ha hb hab
      have hsum_b_nn : 0 ≤ ∑ c ∈ Finset.univ \ V,
          (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
            (1 + sarwRemLen M b n (insert c V) c) :=
        Finset.sum_nonneg fun c _ ↦ mul_nonneg
          (div_nonneg (candTransProb_nonneg hstoch hT1 i c) hu_pos.le)
          (by linarith [sarwRemLen_nonneg hstoch hT1 hb n (insert c V) c])
      have hsum_le :
          (∑ c ∈ Finset.univ \ V,
            (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
              (1 + sarwRemLen M b n (insert c V) c)) ≤
          ∑ c ∈ Finset.univ \ V,
            (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
              (1 + sarwRemLen M a n (insert c V) c) := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (by linarith [antitoneOn_sarwRemLen hstoch hT1 n (insert c V) c ha hb hab])
          (div_nonneg (candTransProb_nonneg hstoch hT1 i c) hu_pos.le)
      exact mul_le_mul hfab hsum_le hsum_b_nn hfa

lemma tendsto_sarwRemLen_atTop [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C),
      Filter.Tendsto (fun lam ↦ sarwRemLen M lam n V i) Filter.atTop (nhds 0)
  | 0, _, _ => tendsto_const_nhds
  | n + 1, V, i => by
    simp only [sarwRemLen]
    split_ifs with hu
    · exact tendsto_const_nhds
    · have htwo' := (isTwoSided_iff M).mp htwo
      have hu_pos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 i c)
          (Ne.symm hu)
      have ht_lim := tendsto_tunedStoppingWeight_atTop (htwo'.2 i) (hT1 i)
      have hnum : Filter.Tendsto
          (fun lam ↦ (1 - tunedStoppingWeight (M (some i) none) lam) *
            ∑ c ∈ Finset.univ \ V, candTransProb M i c)
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const _
      have hden : Filter.Tendsto
          (fun lam ↦ tunedStoppingWeight (M (some i) none) lam +
            (1 - tunedStoppingWeight (M (some i) none) lam) *
              ∑ c ∈ Finset.univ \ V, candTransProb M i c)
          Filter.atTop (nhds 1) := by
        simpa using ht_lim.add hnum
      have hfac : Filter.Tendsto
          (fun lam ↦ ((1 - tunedStoppingWeight (M (some i) none) lam) *
            ∑ c ∈ Finset.univ \ V, candTransProb M i c) /
            (tunedStoppingWeight (M (some i) none) lam +
              (1 - tunedStoppingWeight (M (some i) none) lam) *
                ∑ c ∈ Finset.univ \ V, candTransProb M i c))
          Filter.atTop (nhds 0) := by
        have hdiv := hnum.div hden one_ne_zero
        rw [zero_div] at hdiv
        exact hdiv
      have hbound : Filter.Tendsto
          (fun lam ↦ (((1 - tunedStoppingWeight (M (some i) none) lam) *
            ∑ c ∈ Finset.univ \ V, candTransProb M i c) /
            (tunedStoppingWeight (M (some i) none) lam +
              (1 - tunedStoppingWeight (M (some i) none) lam) *
                ∑ c ∈ Finset.univ \ V, candTransProb M i c)) * ((n : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa using hfac.mul_const ((n : ℝ) + 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
        have h1 := sarwRemLen_nonneg hstoch hT1 hlam (n + 1) V i
        unfold sarwRemLen at h1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)] at h1
        exact h1
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
        have h1 := sarwRemLen_le_nat hstoch hT1 hlam (n + 1) V i
        have hfac_nn := sarwStopFactor_nonneg (hstoch.1 (some i) none) (hT1 i) hu_pos hlam
        have hsum_le :
            (∑ c ∈ Finset.univ \ V,
              (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
                (1 + sarwRemLen M lam n (insert c V) c)) ≤ (n : ℝ) + 1 := by
          calc
            ∑ c ∈ Finset.univ \ V,
                (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
                  (1 + sarwRemLen M lam n (insert c V) c)
              ≤ ∑ c ∈ Finset.univ \ V,
                  (candTransProb M i c / ∑ d ∈ Finset.univ \ V, candTransProb M i d) *
                    (1 + (n : ℝ)) := by
                refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
                  (by linarith [sarwRemLen_le_nat hstoch hT1 hlam n (insert c V) c])
                  (div_nonneg (candTransProb_nonneg hstoch hT1 i c) hu_pos.le)
            _ = ((∑ c ∈ Finset.univ \ V, candTransProb M i c) /
                  (∑ d ∈ Finset.univ \ V, candTransProb M i d)) * (1 + (n : ℝ)) := by
                rw [← Finset.sum_mul, ← Finset.sum_div]
            _ = 1 * (1 + (n : ℝ)) := by rw [div_self hu]
            _ = (n : ℝ) + 1 := by ring
        exact mul_le_mul_of_nonneg_left hsum_le hfac_nn

/-- Submatrix of tuned transition probabilities on the already-visited set `V` for `.keepFirst`. -/
noncomputable def kfSubMat
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (1 - tunedStoppingWeight (M (some u.1) none) lam) * candTransProb M u.1 v.1

@[simp]
lemma kfSubMat_apply
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (u v : V) :
    kfSubMat M lam V u v =
      (1 - tunedStoppingWeight (M (some u.1) none) lam) * candTransProb M u.1 v.1 := by
  rfl

/-- Single-step exit probability vector from states in `V` to an unvisited candidate `c` under
`.keepFirst`. -/
noncomputable def kfExitVec
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (c : C) : V → ℝ :=
  fun u ↦ (1 - tunedStoppingWeight (M (some u.1) none) lam) * candTransProb M u.1 c

@[simp]
lemma kfExitVec_apply
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (c : C) (u : V) :
    kfExitVec M lam V c u =
      (1 - tunedStoppingWeight (M (some u.1) none) lam) * candTransProb M u.1 c := by
  rfl

/-- Absorption probability into unvisited candidate `c` starting from `i ∈ V` for `λ > 0` under
`.keepFirst`. -/
noncomputable def kfExitProbPos [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i c : C) : ℝ :=
  if hi : i ∈ V then ∑' k : ℕ, ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩
  else 0

lemma kfExitProbPos_def [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i c : C) :
    kfExitProbPos M lam V i c =
      if hi : i ∈ V then ∑' k : ℕ, ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩
      else 0 := by
  unfold kfExitProbPos; rfl

/-- Absorption probability into unvisited candidate `c` starting from `i ∈ V` under `.keepFirst`,
continuously extended to `λ = 0` via the supremum over `λ > 0`. -/
noncomputable def kfExitProb [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i c : C) : ℝ :=
  if lam ≤ 0 then sSup ((fun s ↦ kfExitProbPos M s V i c) '' Set.Ioi 0)
  else kfExitProbPos M lam V i c

lemma kfExitProb_def [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i c : C) :
    kfExitProb M lam V i c =
      if lam ≤ 0 then sSup ((fun s ↦ kfExitProbPos M s V i c) '' Set.Ioi 0)
      else kfExitProbPos M lam V i c := by
  unfold kfExitProb; rfl

lemma kfSubMat_pow_nonneg_and_le [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) (V : Finset C)
    {r : ℝ} (hr : ∀ u : V, 1 - tunedStoppingWeight (M (some u.1) none) lam ≤ r) (k : ℕ) :
    (∀ u v : V, 0 ≤ (kfSubMat M lam V ^ k) u v) ∧
    (∀ u : V, ∑ v : V, (kfSubMat M lam V ^ k) u v ≤ r ^ k) := by
  by_cases hV : Nonempty V
  · obtain ⟨u₀⟩ := hV
    have hr_nn : 0 ≤ r := by
      have h1 : 0 ≤ 1 - tunedStoppingWeight (M (some u₀.1) none) lam := by
        linarith [tunedStoppingWeight_lt_one (hstoch.1 (some u₀.1) none) (hT1 u₀.1) hlam]
      linarith [hr u₀]
    induction k with
    | zero =>
      refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
      · simp only [pow_zero, Matrix.one_apply]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact le_rfl
    | succ k ih =>
      rcases ih with ⟨hnn, hrow⟩
      refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (hnn u w) ?_
        simp only [kfSubMat, Matrix.of_apply]
        exact mul_nonneg
          (by linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1) hlam])
          (candTransProb_nonneg hstoch hT1 w.1 v.1)
      · rw [pow_succ]
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        have hstep : ∀ w : V, ∑ v : V, kfSubMat M lam V w v ≤ r := fun w ↦ by
          simp only [kfSubMat, Matrix.of_apply, ← Finset.mul_sum]
          have hsum_le : ∑ v : V, candTransProb M w.1 v.1 ≤ 1 := by
            calc
              ∑ v : V, candTransProb M w.1 v.1 =
                  ∑ x ∈ V, candTransProb M w.1 x := Finset.sum_coe_sort V (candTransProb M w.1)
              _ ≤ ∑ x : C, candTransProb M w.1 x :=
                  Finset.sum_le_univ_sum_of_nonneg (candTransProb_nonneg hstoch hT1 w.1)
              _ = 1 := sum_candTransProb_eq_one hstoch hT1 w.1
          have h1_nn : 0 ≤ 1 - tunedStoppingWeight (M (some w.1) none) lam := by
            linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1) hlam]
          calc
            (1 - tunedStoppingWeight (M (some w.1) none) lam) * ∑ v : V, candTransProb M w.1 v.1
              ≤ (1 - tunedStoppingWeight (M (some w.1) none) lam) * 1 :=
                mul_le_mul_of_nonneg_left hsum_le h1_nn
            _ = 1 - tunedStoppingWeight (M (some w.1) none) lam := mul_one _
            _ ≤ r := hr w
        calc
          ∑ w : V, ∑ v : V, (kfSubMat M lam V ^ k) u w * kfSubMat M lam V w v
            = ∑ w : V, (kfSubMat M lam V ^ k) u w * ∑ v : V, kfSubMat M lam V w v :=
              Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum ..).symm
          _ ≤ ∑ w : V, (kfSubMat M lam V ^ k) u w * r :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hstep w) (hnn u w)
          _ = (∑ w : V, (kfSubMat M lam V ^ k) u w) * r := (Finset.sum_mul ..).symm
          _ ≤ r ^ k * r := mul_le_mul_of_nonneg_right (hrow u) hr_nn
          _ = r ^ (k + 1) := (pow_succ ..).symm
  · exact ⟨fun u ↦ absurd ⟨u⟩ hV, fun u ↦ absurd ⟨u⟩ hV⟩

lemma kfSubMat_pow_antitoneOn [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) (V : Finset C) (k : ℕ) (u v : V) :
    AntitoneOn (fun lam ↦ (kfSubMat M lam V ^ k) u v) (Set.Ici 0) := by
  induction k generalizing u v with
  | zero => intro a _ b _ _; simp
  | succ k ih =>
    intro a ha b hb hab
    dsimp only
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hnn_a : 0 ≤ (kfSubMat M a V ^ k) u w :=
      (kfSubMat_pow_nonneg_and_le hstoch hT1 ha V (r := 1) (fun z ↦ by
        linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z.1) none) (hT1 z.1) ha]) k).1 u w
    have hmat_b_nn : 0 ≤ kfSubMat M b V w v := by
      simp only [kfSubMat, Matrix.of_apply]
      exact mul_nonneg
        (by linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1) hb])
        (candTransProb_nonneg hstoch hT1 w.1 v.1)
    have hmat_le : kfSubMat M b V w v ≤ kfSubMat M a V w v := by
      simp only [kfSubMat, Matrix.of_apply]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_left
          (monotoneOn_tunedStoppingWeight (hstoch.1 (some w.1) none) (hT1 w.1) ha hb hab) 1)
        (candTransProb_nonneg hstoch hT1 w.1 v.1)
    exact mul_le_mul (ih u w ha hb hab) hmat_le hmat_b_nn hnn_a

lemma continuousOn_kfSubMat_pow [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) (V : Finset C) (k : ℕ) (u v : V) :
    ContinuousOn (fun lam ↦ (kfSubMat M lam V ^ k) u v) (Set.Ici 0) := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero]
    exact continuousOn_const
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    refine continuousOn_finset_sum _ fun w _ ↦ (ih u w).mul ?_
    simp only [kfSubMat, Matrix.of_apply]
    exact (continuousOn_const.sub
      (continuousOn_tunedStoppingWeight (hstoch.1 (some w.1) none) (hT1 w.1))).mul
      continuousOn_const

lemma kfExitTerm_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) (V : Finset C) (c : C)
    (k : ℕ) (u : V) :
    0 ≤ ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) u := by
  simp only [Matrix.mulVec, dotProduct, kfExitVec]
  refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ?_ ?_
  · exact (kfSubMat_pow_nonneg_and_le hstoch hT1 hlam V (r := 1) (fun z ↦ by
      linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z.1) none) (hT1 z.1) hlam]) k).1 u w
  · exact mul_nonneg
      (by linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1) hlam])
      (candTransProb_nonneg hstoch hT1 w.1 c)

lemma sum_kfExitVec_le [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) (V : Finset C) (w : V) :
    ∑ c ∈ Finset.univ \ V, kfExitVec M lam V c w ≤ 1 := by
  simp only [kfExitVec, ← Finset.mul_sum]
  have h1_nn : 0 ≤ 1 - tunedStoppingWeight (M (some w.1) none) lam := by
    linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1) hlam]
  have h1_le : 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ 1 := by
    linarith [tunedStoppingWeight_nonneg (hstoch.1 (some w.1) none) (hT1 w.1) hlam]
  calc
    (1 - tunedStoppingWeight (M (some w.1) none) lam) *
        ∑ c ∈ Finset.univ \ V, candTransProb M w.1 c
      ≤ 1 * 1 := mul_le_mul h1_le (sum_candTransProb_sdiff_le_one hstoch hT1 V w.1)
        (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 w.1 c) zero_le_one
    _ = 1 := mul_one 1

lemma sum_kfExitTerm_bound [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) (V : Finset C)
    {r : ℝ} (hr : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ r)
    (k : ℕ) (u : V) :
    ∑ c ∈ Finset.univ \ V, ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) u ≤ r ^ k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hpow := kfSubMat_pow_nonneg_and_le hstoch hT1 hlam V hr k
  calc
    ∑ w : V, ∑ c ∈ Finset.univ \ V, (kfSubMat M lam V ^ k) u w * kfExitVec M lam V c w
      = ∑ w : V, (kfSubMat M lam V ^ k) u w * ∑ c ∈ Finset.univ \ V, kfExitVec M lam V c w :=
        Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑ w : V, (kfSubMat M lam V ^ k) u w * 1 :=
        Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_left (sum_kfExitVec_le hstoch hT1 hlam V w) (hpow.1 u w)
    _ = ∑ w : V, (kfSubMat M lam V ^ k) u w := by simp
    _ ≤ r ^ k := hpow.2 u

lemma sum_kfExitProbPos_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 < lam)
    (V : Finset C) (i : C) :
    ∑ c ∈ Finset.univ \ V, kfExitProbPos M lam V i c ≤ 1 := by
  simp only [kfExitProbPos]
  split_ifs with hi
  · have htwo' := (isTwoSided_iff M).mp htwo
    by_cases hV : Nonempty V
    · let r := Finset.univ.sup' Finset.univ_nonempty
        fun w : V ↦ 1 - tunedStoppingWeight (M (some w.1) none) lam
      have hr : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ r := fun w ↦
        Finset.le_sup' (f := fun z : V ↦ 1 - tunedStoppingWeight (M (some z.1) none) lam)
          (Finset.mem_univ w)
      have hr_lt : r < 1 := by
        rw [Finset.sup'_lt_iff]
        intro w _
        linarith [tunedStoppingWeight_pos (htwo'.2 w.1) (hT1 w.1) hlam]
      have hr_nn : 0 ≤ r := by
        obtain ⟨w₀⟩ := hV
        have h1 : 0 ≤ 1 - tunedStoppingWeight (M (some w₀.1) none) lam := by
          linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w₀.1) none) (hT1 w₀.1) hlam.le]
        linarith [hr w₀]
      have hsum_k : ∀ c ∈ Finset.univ \ V,
          Summable fun k : ℕ ↦ ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩ := by
        intro c hc
        refine Summable.of_nonneg_of_le
          (kfExitTerm_nonneg hstoch hT1 hlam.le V c · ⟨i, hi⟩) (fun k ↦ ?_)
          (summable_geometric_of_lt_one hr_nn hr_lt)
        calc
          ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩
            ≤ ∑ d ∈ Finset.univ \ V,
                ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V d) ⟨i, hi⟩ :=
              Finset.single_le_sum
                (fun d _ ↦ kfExitTerm_nonneg hstoch hT1 hlam.le V d k ⟨i, hi⟩) hc
          _ ≤ r ^ k := sum_kfExitTerm_bound hstoch hT1 hlam.le V hr k ⟨i, hi⟩
      rw [← Summable.tsum_finsetSum hsum_k]
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          ∑ c ∈ Finset.univ \ V,
            ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩ ≤ 1 := by
        intro N
        have h1step : ∀ k : ℕ,
            (∑ c ∈ Finset.univ \ V,
              ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩) +
            (∑ v : V, (kfSubMat M lam V ^ (k + 1)) ⟨i, hi⟩ v) ≤
            ∑ v : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ v := by
          intro k
          have hpow := kfSubMat_pow_nonneg_and_le hstoch hT1 hlam.le V (r := 1) (fun z ↦ by
            linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z.1) none) (hT1 z.1) hlam.le]) k
          have hleft :
              (∑ c ∈ Finset.univ \ V,
                ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩) +
              (∑ v : V, (kfSubMat M lam V ^ (k + 1)) ⟨i, hi⟩ v) =
              ∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w *
                ((∑ c ∈ Finset.univ \ V, kfExitVec M lam V c w) +
                  ∑ v : V, kfSubMat M lam V w v) := by
            simp only [Matrix.mulVec, dotProduct, pow_succ, Matrix.mul_apply]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; rw [Finset.sum_comm]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          rw [hleft]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hrow_w : (∑ c ∈ Finset.univ \ V, kfExitVec M lam V c w) +
              ∑ v : V, kfSubMat M lam V w v ≤ 1 := by
            simp only [kfExitVec, kfSubMat, Matrix.of_apply, ← Finset.mul_sum]
            have hcand : (∑ c ∈ Finset.univ \ V, candTransProb M w.1 c) +
                ∑ v : V, candTransProb M w.1 v.1 = 1 := by
              rw [Finset.sum_coe_sort V (fun x ↦ candTransProb M w.1 x),
                Finset.sum_sdiff (Finset.subset_univ V), sum_candTransProb_eq_one hstoch hT1 w.1]
            have h1_le : 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ 1 := by
              linarith [tunedStoppingWeight_nonneg (hstoch.1 (some w.1) none) (hT1 w.1) hlam.le]
            nlinarith
          calc
            (kfSubMat M lam V ^ k) ⟨i, hi⟩ w *
                ((∑ c ∈ Finset.univ \ V, kfExitVec M lam V c w) +
                  ∑ v : V, kfSubMat M lam V w v)
              ≤ (kfSubMat M lam V ^ k) ⟨i, hi⟩ w * 1 :=
                mul_le_mul_of_nonneg_left hrow_w (hpow.1 ⟨i, hi⟩ w)
            _ = (kfSubMat M lam V ^ k) ⟨i, hi⟩ w := mul_one _
        have htel : (∑ k ∈ Finset.range N,
            ∑ c ∈ Finset.univ \ V,
              ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩) +
            (∑ v : V, (kfSubMat M lam V ^ N) ⟨i, hi⟩ v) ≤ 1 := by
          induction N with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
              Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_refl]
          | succ N ihN =>
            rw [Finset.sum_range_succ]
            linarith [h1step N]
        have hnn_N : 0 ≤ ∑ v : V, (kfSubMat M lam V ^ N) ⟨i, hi⟩ v :=
          Finset.sum_nonneg fun v _ ↦
            (kfSubMat_pow_nonneg_and_le hstoch hT1 hlam.le V (r := 1) (fun z ↦ by
              linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z.1) none) (hT1 z.1) hlam.le])
              N).1 ⟨i, hi⟩ v
        linarith
      exact le_of_tendsto'
        ((Summable.of_nonneg_of_le
          (fun k ↦ Finset.sum_nonneg fun c _ ↦
            kfExitTerm_nonneg hstoch hT1 hlam.le V c k ⟨i, hi⟩)
          (sum_kfExitTerm_bound hstoch hT1 hlam.le V hr · ⟨i, hi⟩)
          (summable_geometric_of_lt_one hr_nn hr_lt)).hasSum.tendsto_sum_nat)
        hpart
    · exact absurd ⟨⟨i, hi⟩⟩ hV
  · simp

lemma kfExitProbPos_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (V : Finset C) (i c : C) : 0 ≤ kfExitProbPos M lam V i c := by
  simp only [kfExitProbPos]
  split_ifs with hi
  · exact tsum_nonneg fun k ↦ kfExitTerm_nonneg hstoch hT1 hlam V c k ⟨i, hi⟩
  · exact le_rfl

lemma kfExitProbPos_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 < lam)
    (V : Finset C) (i : C) {c : C} (hc : c ∈ Finset.univ \ V) :
    kfExitProbPos M lam V i c ≤ 1 := by
  calc
    kfExitProbPos M lam V i c ≤ ∑ d ∈ Finset.univ \ V, kfExitProbPos M lam V i d :=
      Finset.single_le_sum (fun d _ ↦ kfExitProbPos_nonneg hstoch hT1 hlam.le V i d) hc
    _ ≤ 1 := sum_kfExitProbPos_le_one hstoch htwo hT1 hlam V i

lemma kfExitProbPos_antitoneOn [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1)
    (V : Finset C) (i : C) {c : C} (hc : c ∈ Finset.univ \ V) :
    AntitoneOn (fun lam ↦ kfExitProbPos M lam V i c) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [kfExitProbPos]
  split_ifs with hi
  · have : Nonempty V := ⟨⟨i, hi⟩⟩
    have htwo' := (isTwoSided_iff M).mp htwo
    let r := Finset.univ.sup' Finset.univ_nonempty
      fun w : V ↦ 1 - tunedStoppingWeight (M (some w.1) none) a
    have hr : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) a ≤ r := fun w ↦
      Finset.le_sup' (f := fun z : V ↦ 1 - tunedStoppingWeight (M (some z.1) none) a)
        (Finset.mem_univ w)
    have hr_lt : r < 1 := by
      rw [Finset.sup'_lt_iff]
      intro w _
      linarith [tunedStoppingWeight_pos (htwo'.2 w.1) (hT1 w.1) ha]
    have hr_nn : 0 ≤ r := by
      have h1 : 0 ≤ 1 - tunedStoppingWeight (M (some i) none) a := by
        linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) ha.le]
      linarith [hr ⟨i, hi⟩]
    have hsum_a : Summable fun k : ℕ ↦ ((kfSubMat M a V ^ k) *ᵥ kfExitVec M a V c) ⟨i, hi⟩ := by
      refine Summable.of_nonneg_of_le
        (kfExitTerm_nonneg hstoch hT1 ha.le V c · ⟨i, hi⟩) (fun k ↦ ?_)
        (summable_geometric_of_lt_one hr_nn hr_lt)
      calc
        ((kfSubMat M a V ^ k) *ᵥ kfExitVec M a V c) ⟨i, hi⟩
          ≤ ∑ d ∈ Finset.univ \ V, ((kfSubMat M a V ^ k) *ᵥ kfExitVec M a V d) ⟨i, hi⟩ :=
            Finset.single_le_sum (fun d _ ↦ kfExitTerm_nonneg hstoch hT1 ha.le V d k ⟨i, hi⟩) hc
        _ ≤ r ^ k := sum_kfExitTerm_bound hstoch hT1 ha.le V hr k ⟨i, hi⟩
    have hterm_le : ∀ k : ℕ,
        ((kfSubMat M b V ^ k) *ᵥ kfExitVec M b V c) ⟨i, hi⟩ ≤
        ((kfSubMat M a V ^ k) *ᵥ kfExitVec M a V c) ⟨i, hi⟩ := by
      intro k
      simp only [Matrix.mulVec, dotProduct, kfExitVec]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hpow_a_nn : 0 ≤ (kfSubMat M a V ^ k) ⟨i, hi⟩ w :=
        (kfSubMat_pow_nonneg_and_le hstoch hT1 ha.le V (r := 1) (fun z ↦ by
          linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z.1) none) (hT1 z.1) ha.le])
          k).1 ⟨i, hi⟩ w
      have hv_b_nn : 0 ≤ (1 - tunedStoppingWeight (M (some w.1) none) b) * candTransProb M w.1 c :=
        mul_nonneg
          (by linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1) hb.le])
          (candTransProb_nonneg hstoch hT1 w.1 c)
      have hv_le : (1 - tunedStoppingWeight (M (some w.1) none) b) * candTransProb M w.1 c ≤
          (1 - tunedStoppingWeight (M (some w.1) none) a) * candTransProb M w.1 c :=
        mul_le_mul_of_nonneg_right
          (sub_le_sub_left
            (monotoneOn_tunedStoppingWeight (hstoch.1 (some w.1) none) (hT1 w.1) ha.le hb.le hab) 1)
          (candTransProb_nonneg hstoch hT1 w.1 c)
      exact mul_le_mul (kfSubMat_pow_antitoneOn hstoch hT1 V k ⟨i, hi⟩ w ha.le hb.le hab)
        hv_le hv_b_nn hpow_a_nn
    have hsum_b : Summable fun k : ℕ ↦ ((kfSubMat M b V ^ k) *ᵥ kfExitVec M b V c) ⟨i, hi⟩ :=
      Summable.of_nonneg_of_le (kfExitTerm_nonneg hstoch hT1 hb.le V c · ⟨i, hi⟩) hterm_le hsum_a
    exact hsum_b.tsum_le_tsum hterm_le hsum_a
  · exact le_rfl

lemma continuousOn_kfExitProb [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1)
    (V : Finset C) (i : C) {c : C} (hc : c ∈ Finset.univ \ V) :
    ContinuousOn (fun lam ↦ kfExitProb M lam V i c) (Set.Ici 0) := by
  have htwo' := (isTwoSided_iff M).mp htwo
  have hcont_pos : ContinuousOn (fun lam ↦ kfExitProbPos M lam V i c) (Set.Ioi 0) := by
    intro lam₀ hlam₀
    have hδ : 0 < lam₀ / 2 := half_pos hlam₀
    have hnhds : Set.Ici (lam₀ / 2) ∈ nhdsWithin lam₀ (Set.Ioi 0) :=
      nhdsWithin_le_nhds (Ici_mem_nhds (half_lt_self hlam₀))
    simp only [ContinuousWithinAt, kfExitProbPos]
    split_ifs with hi
    · have : Nonempty V := ⟨⟨i, hi⟩⟩
      let r := Finset.univ.sup' Finset.univ_nonempty
        fun w : V ↦ 1 - tunedStoppingWeight (M (some w.1) none) (lam₀ / 2)
      have hr : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) (lam₀ / 2) ≤ r := fun w ↦
        Finset.le_sup' (f := fun z : V ↦ 1 - tunedStoppingWeight (M (some z.1) none) (lam₀ / 2))
          (Finset.mem_univ w)
      have hr_lt : r < 1 := by
        rw [Finset.sup'_lt_iff]
        intro w _
        linarith [tunedStoppingWeight_pos (htwo'.2 w.1) (hT1 w.1) hδ]
      have hr_nn : 0 ≤ r := by
        have h1 : 0 ≤ 1 - tunedStoppingWeight (M (some i) none) (lam₀ / 2) := by
          linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) hδ.le]
        linarith [hr ⟨i, hi⟩]
      refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hr_nn hr_lt)
        (fun k ↦ ?_) ?_
      · have hterm_cont : ContinuousOn
            (fun lam ↦ ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩) (Set.Ici 0) := by
          simp only [Matrix.mulVec, dotProduct, kfExitVec]
          refine continuousOn_finset_sum _ fun w _ ↦
            (continuousOn_kfSubMat_pow hstoch hT1 V k ⟨i, hi⟩ w).mul ?_
          exact (continuousOn_const.sub
            (continuousOn_tunedStoppingWeight (hstoch.1 (some w.1) none) (hT1 w.1))).mul
            continuousOn_const
        exact (hterm_cont lam₀ hlam₀.le).mono Set.Ioi_subset_Ici_self
      · filter_upwards [hnhds] with lam hlam k
        have hlam_pos : 0 < lam := lt_of_lt_of_le hδ hlam
        rw [Real.norm_eq_abs,
          abs_of_nonneg (kfExitTerm_nonneg hstoch hT1 hlam_pos.le V c k ⟨i, hi⟩)]
        have hr_lam : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ r := fun w ↦
          le_trans (sub_le_sub_left
            (monotoneOn_tunedStoppingWeight (hstoch.1 (some w.1) none) (hT1 w.1) hδ.le hlam_pos.le
              hlam) 1) (hr w)
        calc
          ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩
            ≤ ∑ d ∈ Finset.univ \ V, ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V d) ⟨i, hi⟩ :=
              Finset.single_le_sum
                (fun d _ ↦ kfExitTerm_nonneg hstoch hT1 hlam_pos.le V d k ⟨i, hi⟩) hc
          _ ≤ r ^ k := sum_kfExitTerm_bound hstoch hT1 hlam_pos.le V hr_lam k ⟨i, hi⟩
    · exact tendsto_const_nhds
  intro lam hlam
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let S := (fun s ↦ kfExitProbPos M s V i c) '' Set.Ioi 0
    have hS_ne : S.Nonempty := ⟨kfExitProbPos M 1 V i c, 1, zero_lt_one, rfl⟩
    have hS_bdd : BddAbove S := ⟨1, by
      rintro _ ⟨s, hs, rfl⟩; exact kfExitProbPos_le_one hstoch htwo hT1 hs V i hc⟩
    have h0_eq : kfExitProb M 0 V i c = sSup S := by simp [kfExitProb, S]
    have hlt_sup : kfExitProb M 0 V i c - ε < sSup S := by linarith [h0_eq]
    obtain ⟨y, hyS, hy_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt_sup
    obtain ⟨δ, hδ_pos, rfl⟩ := hyS
    refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simpa using hε
    · have hx_lt_δ : x < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
        exact hdist
      have hfx_eq : kfExitProb M x V i c = kfExitProbPos M x V i c := by
        simp [kfExitProb, not_le.mpr hx_pos]
      rw [hfx_eq, h0_eq, Real.dist_eq, abs_lt]
      have hle_sup : kfExitProbPos M x V i c ≤ sSup S :=
        le_csSup hS_bdd ⟨x, hx_pos, rfl⟩
      have hge_δ : kfExitProbPos M δ V i c ≤ kfExitProbPos M x V i c :=
        kfExitProbPos_antitoneOn hstoch htwo hT1 V i hc hx_pos hδ_pos hx_lt_δ.le
      exact ⟨by linarith, by linarith⟩
  · have hnhds : Set.Ioi 0 ∈ nhdsWithin lam (Set.Ici 0) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlam_pos)
    refine ContinuousWithinAt.congr_of_eventuallyEq
      ((hcont_pos lam hlam_pos).mono_left (nhdsWithin_le_of_mem hnhds)) ?_
      (by simp [kfExitProb, not_le.mpr hlam_pos])
    filter_upwards [hnhds] with x hx
    simp [kfExitProb, not_le.mpr hx]

lemma antitoneOn_kfExitProb [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1)
    (V : Finset C) (i : C) {c : C} (hc : c ∈ Finset.univ \ V) :
    AntitoneOn (fun lam ↦ kfExitProb M lam V i c) (Set.Ici 0) := by
  let S := (fun s ↦ kfExitProbPos M s V i c) '' Set.Ioi 0
  have hS_bdd : BddAbove S := ⟨1, by
    rintro _ ⟨s, hs, rfl⟩; exact kfExitProbPos_le_one hstoch htwo hT1 hs V i hc⟩
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact le_rfl
    · simp only [kfExitProb, le_refl, ↓reduceIte, not_le.mpr hb_pos]
      exact le_csSup hS_bdd ⟨b, hb_pos, rfl⟩
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    simp only [kfExitProb, not_le.mpr ha_pos, not_le.mpr hb_pos, ↓reduceIte]
    exact kfExitProbPos_antitoneOn hstoch htwo hT1 V i hc ha_pos hb_pos hab

lemma kfExitProb_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (V : Finset C) (i c : C) : 0 ≤ kfExitProb M lam V i c := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [kfExitProb, le_refl, ↓reduceIte]
    exact Real.sSup_nonneg (by
      rintro _ ⟨s, hs, rfl⟩; exact kfExitProbPos_nonneg hstoch hT1 hs.le V i c)
  · simp only [kfExitProb, not_le.mpr hlam_pos, ↓reduceIte]
    exact kfExitProbPos_nonneg hstoch hT1 hlam_pos.le V i c

lemma sum_kfExitProb_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (V : Finset C) (i : C) :
    ∑ c ∈ Finset.univ \ V, kfExitProb M lam V i c ≤ 1 := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · by_cases hsdiff : (Finset.univ \ V).Nonempty
    · have hcont_sum : ContinuousOn
          (fun s ↦ ∑ c ∈ Finset.univ \ V, kfExitProb M s V i c) (Set.Ici 0) :=
        continuousOn_finset_sum _ fun c hc ↦ continuousOn_kfExitProb hstoch htwo hT1 V i hc
      have hlim : Filter.Tendsto (fun s ↦ ∑ c ∈ Finset.univ \ V, kfExitProb M s V i c)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ c ∈ Finset.univ \ V, kfExitProb M 0 V i c)) :=
        (hcont_sum 0 le_rfl).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := hs
      simp only [kfExitProb, not_le.mpr hs_pos, ↓reduceIte]
      exact sum_kfExitProbPos_le_one hstoch htwo hT1 hs_pos V i
    · rw [Finset.not_nonempty_iff_eq_empty] at hsdiff
      simp [hsdiff]
  · simp only [kfExitProb, not_le.mpr hlam_pos, ↓reduceIte]
    exact sum_kfExitProbPos_le_one hstoch htwo hT1 hlam_pos V i

lemma tendsto_kfExitProb_atTop [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1)
    (V : Finset C) (i : C) {c : C} (hc : c ∈ Finset.univ \ V) :
    Filter.Tendsto (fun lam ↦ kfExitProb M lam V i c) Filter.atTop (nhds 0) := by
  have htwo' := (isTwoSided_iff M).mp htwo
  by_cases hi : i ∈ V
  · have hV : V.Nonempty := ⟨i, hi⟩
    have : Nonempty V := ⟨⟨i, hi⟩⟩
    let r1 := V.sup' hV fun x ↦ 1 - M (some x) none
    have hr1_raw : ∀ w : V, 1 - M (some w.1) none ≤ r1 := fun w ↦
      Finset.le_sup' (f := fun x ↦ 1 - M (some x) none) w.2
    have hr1 : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) 1 ≤ r1 := fun w ↦ by
      rw [tunedStoppingWeight_one]
      exact hr1_raw w
    have hr1_lt : r1 < 1 := by
      dsimp only [r1]
      rw [Finset.sup'_lt_iff]
      intro x _
      linarith [htwo'.2 x]
    have hr1_nn : 0 ≤ r1 := by
      have h1 : 0 ≤ 1 - M (some i) none := sub_nonneg.mpr (hT1 i).le
      linarith [hr1_raw ⟨i, hi⟩]
    let m_stop : ℝ → ℝ := fun lam ↦ ∑ w : V, (1 - tunedStoppingWeight (M (some w.1) none) lam)
    have hm_lim : Filter.Tendsto m_stop Filter.atTop (nhds 0) := by
      have h0 : (∑ _w : V, (1 - (1 : ℝ))) = 0 := by simp
      have hsum : Filter.Tendsto
          (fun lam ↦ ∑ w ∈ (Finset.univ : Finset V),
            (1 - tunedStoppingWeight (M (some w.1) none) lam))
          Filter.atTop (nhds (∑ _w ∈ (Finset.univ : Finset V), (1 - (1 : ℝ)))) :=
        tendsto_finset_sum Finset.univ fun w _ ↦
          (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_tunedStoppingWeight_atTop (htwo'.2 w.1) (hT1 w.1))
      rw [h0] at hsum
      exact hsum
    have hbound : Filter.Tendsto
        (fun lam ↦ m_stop lam * ∑' k : ℕ, r1 ^ k) Filter.atTop (nhds 0) := by
      rw [← zero_mul (∑' k : ℕ, r1 ^ k)]
      exact hm_lim.mul_const (∑' k : ℕ, r1 ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with lam hlam
      exact kfExitProb_nonneg hstoch hT1 (by linarith) V i c
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := by linarith
      simp only [kfExitProb, not_le.mpr hlam_pos, ↓reduceIte, kfExitProbPos, hi, ↓reduceDIte]
      have hterm_le : ∀ k : ℕ,
          ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩ ≤ m_stop lam * r1 ^ k := by
        intro k
        simp only [Matrix.mulVec, dotProduct, kfExitVec]
        calc
          ∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w *
              ((1 - tunedStoppingWeight (M (some w.1) none) lam) * candTransProb M w.1 c)
            ≤ ∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w * (m_stop lam * 1) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              have hpow_nn : 0 ≤ (kfSubMat M lam V ^ k) ⟨i, hi⟩ w :=
                (kfSubMat_pow_nonneg_and_le hstoch hT1 hlam_pos.le V (r := 1) (fun z ↦ by
                  linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z.1) none) (hT1 z.1)
                    hlam_pos.le]) k).1 ⟨i, hi⟩ w
              have h1_nn : 0 ≤ 1 - tunedStoppingWeight (M (some w.1) none) lam := by
                linarith [tunedStoppingWeight_lt_one (hstoch.1 (some w.1) none) (hT1 w.1)
                  hlam_pos.le]
              have hcand_le : candTransProb M w.1 c ≤ 1 := by
                calc
                  candTransProb M w.1 c ≤ ∑ d ∈ Finset.univ \ V, candTransProb M w.1 d :=
                    Finset.single_le_sum (fun d _ ↦ candTransProb_nonneg hstoch hT1 w.1 d) hc
                  _ ≤ 1 := sum_candTransProb_sdiff_le_one hstoch hT1 V w.1
              have hmw : 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ m_stop lam :=
                Finset.single_le_sum
                  (f := fun z : V ↦ 1 - tunedStoppingWeight (M (some z.1) none) lam)
                  (fun z _ ↦ by
                    linarith [tunedStoppingWeight_lt_one (hstoch.1 (some z.1) none) (hT1 z.1)
                      hlam_pos.le])
                  (Finset.mem_univ w)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hmw hcand_le (candTransProb_nonneg hstoch hT1 w.1 c)
                  (le_trans h1_nn hmw))
                hpow_nn
          _ = (∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w) * m_stop lam := by
              simp_rw [mul_one, ← Finset.sum_mul]
          _ ≤ r1 ^ k * m_stop lam := by
              have hpow1 := kfSubMat_pow_nonneg_and_le hstoch hT1 (lam := 1) zero_le_one V hr1 k
              have hpow_lam : ∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w ≤ r1 ^ k :=
                le_trans (Finset.sum_le_sum fun w _ ↦
                  kfSubMat_pow_antitoneOn hstoch hT1 V k ⟨i, hi⟩ w zero_le_one hlam_pos.le hlam)
                  (hpow1.2 ⟨i, hi⟩)
              have hm_nn : 0 ≤ m_stop lam :=
                Finset.sum_nonneg fun z _ ↦ by
                  linarith [tunedStoppingWeight_lt_one (hstoch.1 (some z.1) none) (hT1 z.1)
                    hlam_pos.le]
              exact mul_le_mul_of_nonneg_right hpow_lam hm_nn
          _ = m_stop lam * r1 ^ k := mul_comm _ _
      have hgeom : Summable fun k : ℕ ↦ r1 ^ k := summable_geometric_of_lt_one hr1_nn hr1_lt
      have hsum_rhs : Summable fun k : ℕ ↦ m_stop lam * r1 ^ k := hgeom.mul_left (m_stop lam)
      have hsum_lhs : Summable fun k : ℕ ↦
          ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩ :=
        Summable.of_nonneg_of_le (kfExitTerm_nonneg hstoch hT1 hlam_pos.le V c · ⟨i, hi⟩)
          hterm_le hsum_rhs
      rw [← hgeom.tsum_mul_left]
      exact hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp [kfExitProb, not_le.mpr hlam, kfExitProbPos, hi]

/-- Bounded-depth recursive remaining expected ballot length after reaching candidate `i` with
already-visited set `V` under `.keepFirst`. -/
noncomputable def kfRemLen [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) : ℕ → Finset C → C → ℝ
  | 0, _, _ => 0
  | n + 1, V, i =>
      ∑ c ∈ Finset.univ \ V, kfExitProb M lam V i c * (1 + kfRemLen M lam n (insert c V) c)

@[simp]
lemma kfRemLen_zero [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (V : Finset C) (i : C) :
    kfRemLen M lam 0 V i = 0 := by
  rfl

@[simp]
lemma kfRemLen_succ [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) (n : ℕ) (V : Finset C) (i : C) :
    kfRemLen M lam (n + 1) V i =
      ∑ c ∈ Finset.univ \ V,
        kfExitProb M lam V i c * (1 + kfRemLen M lam n (insert c V) c) := by
  rfl

lemma kfRemLen_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), 0 ≤ kfRemLen M lam n V i
  | 0, _, _ => le_rfl
  | n + 1, V, i => by
    simp only [kfRemLen]
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (kfExitProb_nonneg hstoch hT1 hlam V i c) ?_
    linarith [kfRemLen_nonneg hstoch hT1 hlam n (insert c V) c]

lemma kfRemLen_le_nat [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), kfRemLen M lam n V i ≤ (n : ℝ)
  | 0, _, _ => by simp [kfRemLen]
  | n + 1, V, i => by
    simp only [kfRemLen, Nat.cast_add, Nat.cast_one]
    calc
      ∑ c ∈ Finset.univ \ V, kfExitProb M lam V i c * (1 + kfRemLen M lam n (insert c V) c)
        ≤ ∑ c ∈ Finset.univ \ V, kfExitProb M lam V i c * (1 + (n : ℝ)) := by
          refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [kfRemLen_le_nat hstoch htwo hT1 hlam n (insert c V) c])
            (kfExitProb_nonneg hstoch hT1 hlam V i c)
      _ = (∑ c ∈ Finset.univ \ V, kfExitProb M lam V i c) * (1 + (n : ℝ)) :=
          (Finset.sum_mul ..).symm
      _ ≤ 1 * (1 + (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_kfExitProb_le_one hstoch htwo hT1 hlam V i)
            (by positivity)
      _ = (n : ℝ) + 1 := by ring

lemma continuousOn_kfRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C), ContinuousOn (fun lam ↦ kfRemLen M lam n V i) (Set.Ici 0)
  | 0, _, _ => continuousOn_const
  | n + 1, V, i => by
    simp only [kfRemLen]
    refine continuousOn_finset_sum _ fun c hc ↦ ?_
    exact (continuousOn_kfExitProb hstoch htwo hT1 V i hc).mul
      (continuousOn_const.add (continuousOn_kfRemLen hstoch htwo hT1 n (insert c V) c))

lemma antitoneOn_kfRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C), AntitoneOn (fun lam ↦ kfRemLen M lam n V i) (Set.Ici 0)
  | 0, _, _ => fun _ _ _ _ _ ↦ le_rfl
  | n + 1, V, i => by
    intro a ha b hb hab
    simp only [kfRemLen]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    exact mul_le_mul
      (antitoneOn_kfExitProb hstoch htwo hT1 V i hc ha hb hab)
      (by linarith [antitoneOn_kfRemLen hstoch htwo hT1 n (insert c V) c ha hb hab])
      (by linarith [kfRemLen_nonneg hstoch hT1 hb n (insert c V) c])
      (kfExitProb_nonneg hstoch hT1 ha V i c)

lemma tendsto_kfRemLen_atTop [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) :
    ∀ (n : ℕ) (V : Finset C) (i : C),
      Filter.Tendsto (fun lam ↦ kfRemLen M lam n V i) Filter.atTop (nhds 0)
  | 0, _, _ => tendsto_const_nhds
  | n + 1, V, i => by
    simp only [kfRemLen]
    have h0 : Filter.Tendsto
        (fun lam ↦ ∑ c ∈ Finset.univ \ V, kfExitProb M lam V i c * ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_finset_sum (Finset.univ \ V) fun c hc ↦
        (tendsto_kfExitProb_atTop hstoch htwo hT1 V i hc).mul_const ((n : ℝ) + 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
      exact kfRemLen_nonneg hstoch hT1 hlam (n + 1) V i
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
      refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [kfRemLen_le_nat hstoch htwo hT1 hlam n (insert c V) c])
        (kfExitProb_nonneg hstoch hT1 hlam V i c)

/-- Expected remaining ballot length after reaching candidate `i` with visited set `V` for rule
`R ∈ {.terminate, .keepFirst, .sarw}`. -/
noncomputable def ruleRemLen [Fintype C] [DecidableEq C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ)
    (V : Finset C) (i : C) : ℝ :=
  match R with
  | .terminate => termRemLen M lam (Finset.univ \ V).card V i
  | .keepFirst => kfRemLen M lam (Finset.univ \ V).card V i
  | .sarw => sarwRemLen M lam (Finset.univ \ V).card V i
  | _ => 0

/-- Expected ballot length `L_R(λ)` obtained by applying generation rule `R` to `tunedMatrix M λ`
(Section 5, L490–491), extended continuously at `λ = 0` when stopping weights are set to zero. -/
noncomputable def tunedExpectedLength [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then distAvgLength (genBallotDist R (tunedMatrix M lam))
  else ∑ c : C, M none (some c) * (1 + ruleRemLen R M 0 {c} c)


lemma candTransProb_def (M : Matrix (Option C) (Option C) ℝ) (i j : C) :
    candTransProb M i j = M (some i) (some j) / (1 - M (some i) none) := by
  unfold candTransProb; rfl

lemma ruleRemLen_def [Fintype C] [DecidableEq C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ)
    (V : Finset C) (i : C) :
    ruleRemLen R M lam V i =
      match R with
      | .terminate => termRemLen M lam (Finset.univ \ V).card V i
      | .keepFirst => kfRemLen M lam (Finset.univ \ V).card V i
      | .sarw => sarwRemLen M lam (Finset.univ \ V).card V i
      | _ => 0 := by
  unfold ruleRemLen; rfl

lemma tunedExpectedLength_def [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) :
    tunedExpectedLength R M lam =
      if 0 < lam then distAvgLength (genBallotDist R (tunedMatrix M lam))
      else ∑ c : C, M none (some c) * (1 + ruleRemLen R M 0 {c} c) := by
  unfold tunedExpectedLength; rfl

end LengthTuningBase

end Papers.arxiv_2610_33035

end
