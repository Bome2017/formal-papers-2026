module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.2 and Appendix C: Configuration LP Framework and `3`-Gap Theorem

This module formalizes Sections 4.1–4.2 (`main.tex:598-761`) and Appendix C (`main.tex:911-924`)
of Kimon Boehmer, *Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- Assignment LP `(A)` and Configuration LP `(P)` (`LP:primals`), plus Dual LPs `(D0)`, `(D1)`,
  `(D2)` (`LP:duals`), weak duality, and Proposition 4.1 (`prop_framework`, `prop:framework`);
- Observation 4.2 (`obs_lower_monotone`, `obs_lower_of_pos`, `obs:lower`) together with a
  counterexample (`obs_lower_general_counterexample`) showing the edge-case behavior for
  non-upward-closed families when `y_{j*} = 0`;
- Lemma 4.3 (`lem_no_big_integral_constrained`, `lem_no_big_integral`, `lem:no-big-integral`);
- Theorem 1.3 (`theorem_integrality_gap_three`, `th:3`): `optLP P J f ≤ 3 * optMin P J f`;
- Proposition 1.4 (`prop_integrality_gap_lower_four_thirds`, `prop:4-3`): explicit 3-player,
  6-item monotone submodular instance with `optMin = 3` and `optLP = 4` (ratio `4/3`).

Section 4.3 (Theorem 1.5, `th:8`, downward-closed and `k`-matroid constraints) is formalized in
`ConfigLPMatroid.lean`.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Primals `(A)`, `(P)` and Duals `(D0)`, `(D1)`, `(D2)` (`LP:primals`, `LP:duals`) -/

section LPDefinitions

variable (P J : Type*) [Fintype P] [Fintype J]

/-- Feasibility of the Assignment LP `(A)` (`LP:primals`, `main.tex:603-608`) with truncated item
values `f'(j) = min (f {j}) T` under identical valuations. -/
@[expose] def AssignmentLPFeasible (f : Finset J → ℝ) (T : ℝ) : Prop :=
  ∃ x : P → J → ℝ,
    (∀ p j, 0 ≤ x p j) ∧
    (∀ j : J, ∑ p : P, x p j = 1) ∧
    (∀ p : P, T ≤ ∑ j : J, min (f {j}) T * x p j)

/-- Feasibility of the Configuration LP `(P)` (`LP:primals`, `main.tex:614-619`) at threshold `T`
under bundle constraint `ℱ : Finset J → Prop`. -/
@[expose] def ConfigLPFeasibleConstrained [DecidableEq J] (f : Finset J → ℝ)
    (ℱ : Finset J → Prop) (T : ℝ) : Prop :=
  ∃ x : P → Finset J → ℝ,
    (∀ p C, 0 ≤ x p C) ∧
    (∀ p C, x p C ≠ 0 → ℱ C ∧ T ≤ f C) ∧
    (∀ p : P, 1 ≤ ∑ C : Finset J, x p C) ∧
    (∀ j : J, ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C), ∑ p : P, x p C ≤ 1)

/-- Feasibility of the unconstrained Configuration LP `(P)` at threshold `T`. -/
@[expose] def ConfigLPFeasible [DecidableEq J] (f : Finset J → ℝ) (T : ℝ) : Prop :=
  ConfigLPFeasibleConstrained P J f (fun _ ↦ True) T

/-- Optimal value `OPT_LP` of the constrained Configuration LP `(P)`. -/
noncomputable def optLPConstrained [DecidableEq J] (f : Finset J → ℝ)
    (ℱ : Finset J → Prop) : ℝ :=
  sSup {T : ℝ | ConfigLPFeasibleConstrained P J f ℱ T}

/-- Optimal value `OPT_LP` of the unconstrained Configuration LP `(P)`. -/
noncomputable def optLP [DecidableEq J] (f : Finset J → ℝ) : ℝ :=
  optLPConstrained P J f (fun _ ↦ True)

/-- Feasibility of Dual LP `(D0)` (`LP:duals`, `main.tex:628-633`) under constraint `ℱ`. -/
@[expose] def DualD0FeasibleConstrained (f : Finset J → ℝ) (ℱ : Finset J → Prop) (T : ℝ)
    (y : J → ℝ) (z : P → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧
  (∀ p, 0 ≤ z p) ∧
  (∀ p : P, ∀ C : Finset J, ℱ C → T ≤ f C → z p ≤ ∑ j ∈ C, y j)

/-- Feasibility of Dual LP `(D1)` (`LP:duals`, `main.tex:638-643`) under constraint `ℱ`. -/
@[expose] def DualD1FeasibleConstrained (f : Finset J → ℝ) (ℱ : Finset J → Prop) (T : ℝ) : Prop :=
  ∃ (y : J → ℝ) (z : P → ℝ),
    DualD0FeasibleConstrained P J f ℱ T y z ∧ ∑ j : J, y j < ∑ p : P, z p

/-- Feasibility of Dual LP `(D2)` (`LP:duals`, `main.tex:649-655`) under constraint `ℱ`. -/
@[expose] def DualD2FeasibleConstrained (f : Finset J → ℝ) (ℱ : Finset J → Prop) (T : ℝ) : Prop :=
  ∃ y : J → ℝ,
    (∀ j, 0 ≤ y j) ∧
    ∑ j : J, y j < (Fintype.card P : ℝ) ∧
    (∀ C : Finset J, ℱ C → T ≤ f C → 1 ≤ ∑ j ∈ C, y j)

/-- Unconstrained Dual LP `(D2)` feasibility. -/
@[expose] def DualD2Feasible (f : Finset J → ℝ) (T : ℝ) : Prop :=
  DualD2FeasibleConstrained P J f (fun _ ↦ True) T

variable {P J}

/-- Under identical valuations, feasibility of `(P)` is equivalent to the aggregated
configuration formulation over `X C = ∑ p, x p C`. -/
theorem configLPFeasibleConstrained_iff_agg [Nonempty P] [DecidableEq J] {f : Finset J → ℝ}
    {ℱ : Finset J → Prop} {T : ℝ} :
    ConfigLPFeasibleConstrained P J f ℱ T ↔
      ∃ X : Finset J → ℝ,
        (∀ C, 0 ≤ X C) ∧
        (∀ C, X C ≠ 0 → ℱ C ∧ T ≤ f C) ∧
        (Fintype.card P : ℝ) ≤ ∑ C : Finset J, X C ∧
        (∀ j : J, ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C), X C ≤ 1) := by
  constructor
  · rintro ⟨x, hx0, hxsupp, hxp, hxj⟩
    refine ⟨fun C ↦ ∑ p : P, x p C, ?_, ?_, ?_, hxj⟩
    · intro C
      exact Finset.sum_nonneg fun p _ ↦ hx0 p C
    · intro C hne
      by_contra hnot
      apply hne
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_contra hpne
      exact hnot (hxsupp p C hpne)
    · rw [Finset.sum_comm]
      calc (Fintype.card P : ℝ) = ∑ _p : P, (1 : ℝ) := by simp
        _ ≤ ∑ p : P, ∑ C : Finset J, x p C := Finset.sum_le_sum fun p _ ↦ hxp p
  · rintro ⟨X, hX0, hXsupp, hXsum, hXj⟩
    have hm_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ C ↦ X C / (Fintype.card P : ℝ), ?_, ?_, ?_, ?_⟩
    · intro _ C
      exact div_nonneg (hX0 C) hm_pos.le
    · intro _ C hne
      refine hXsupp C fun h0 ↦ hne ?_
      simp [h0]
    · intro _
      rw [← Finset.sum_div, one_le_div hm_pos]
      exact hXsum
    · intro j
      have hconst : ∀ C : Finset J,
          ∑ _p : P, X C / (Fintype.card P : ℝ) = X C := fun C ↦ by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
      simpa only [hconst] using hXj j

/-- Monotonicity of Configuration LP feasibility in the threshold `T`. -/
theorem configLPFeasibleConstrained_anti [DecidableEq J] {f : Finset J → ℝ} {ℱ : Finset J → Prop}
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (h2 : ConfigLPFeasibleConstrained P J f ℱ T₂) :
    ConfigLPFeasibleConstrained P J f ℱ T₁ := by
  obtain ⟨x, hx0, hxsupp, hxp, hxj⟩ := h2
  exact ⟨x, hx0, fun p C hne ↦ ⟨(hxsupp p C hne).1, hT.trans (hxsupp p C hne).2⟩, hxp, hxj⟩

/-- Every feasible integral partial allocation `A` yields a feasible solution to `(P)` at
threshold `A.fMin f`. -/
theorem configLPFeasibleConstrained_of_allocation [Nonempty P] [DecidableEq J] {f : Finset J → ℝ}
    {ℱ : Finset J → Prop} {A : PartialAllocation P J} (hA : ∀ p : P, ℱ (A.bundle p)) :
    ConfigLPFeasibleConstrained P J f ℱ (A.fMin f) := by
  refine ⟨fun p C ↦ if C = A.bundle p then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro p C
    dsimp only
    split_ifs <;> norm_num
  · intro p C hne
    have hEq : C = A.bundle p := by
      by_contra h
      exact hne (ite_eq_right h)
    subst hEq
    exact ⟨hA p, A.fMin_le f p⟩
  · intro p
    simp
  · intro j
    have hsum :
        ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C),
          ∑ p : P, (if C = A.bundle p then (1 : ℝ) else 0) =
        ∑ p : P, if j ∈ A.bundle p then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hj : j ∈ A.bundle p
      · have hmem : A.bundle p ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [Finset.sum_eq_single (A.bundle p)]
        · simp [hj]
        · intro C _ hne
          exact ite_eq_right hne
        · intro hnot
          exact absurd hmem hnot
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun C hC ↦ ?_
        have hjC : j ∈ C := (Finset.mem_filter.mp hC).2
        have hne : C ≠ A.bundle p := fun heq ↦ hj (heq ▸ hjC)
        exact ite_eq_right hne
    rw [hsum]
    by_cases halloc : ∃ p : P, j ∈ A.bundle p
    · obtain ⟨p, hp⟩ := halloc
      rw [Finset.sum_eq_single p]
      · simp [hp]
      · intro r _ hrp
        exact ite_eq_right fun hjr ↦ hrp (A.eq_of_mem_bundle hjr hp)
      · intro hnot
        exact absurd (Finset.mem_univ p) hnot
    · push Not at halloc
      have hzero : ∑ p : P, (if j ∈ A.bundle p then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ ite_eq_right (halloc p)
      linarith

/-- The set of feasible Configuration LP thresholds is bounded above by `f univ` when `f` is
monotone and `P` is nonempty. -/
theorem bddAbove_configLPFeasibleConstrained [Nonempty P] [DecidableEq J] {f : Finset J → ℝ}
    (hmono : Monotone f) (ℱ : Finset J → Prop) :
    BddAbove {T : ℝ | ConfigLPFeasibleConstrained P J f ℱ T} := by
  refine ⟨f Finset.univ, ?_⟩
  rintro T ⟨x, _, hxsupp, hxp, _⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hex : ∃ C : Finset J, x p₀ C ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ C : Finset J, x p₀ C = 0 := Finset.sum_eq_zero fun C _ ↦ hall C
    linarith [hxp p₀]
  obtain ⟨C, hC⟩ := hex
  exact (hxsupp p₀ C hC).2.trans (hmono (Finset.subset_univ C))

/-- The set of feasible Configuration LP thresholds is nonempty whenever `ℱ ∅` holds. -/
theorem nonempty_configLPFeasibleConstrained [Nonempty P] [DecidableEq J] {f : Finset J → ℝ}
    {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) :
    {T : ℝ | ConfigLPFeasibleConstrained P J f ℱ T}.Nonempty :=
  ⟨PartialAllocation.empty.fMin f,
    configLPFeasibleConstrained_of_allocation (A := PartialAllocation.empty) (fun _ ↦ hℱ0)⟩

/-- Optimal integral constrained value is at most the Configuration LP optimum. -/
theorem optMinConstrained_le_optLPConstrained [Nonempty P] [DecidableEq J] {f : Finset J → ℝ}
    (hmono : Monotone f) {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) :
    optMinConstrained P J f ℱ ≤ optLPConstrained P J f ℱ := by
  obtain ⟨A, hA, hEq⟩ := exists_optMinConstrained (P := P) (J := J) f hℱ0
  rw [← hEq]
  exact le_csSup (bddAbove_configLPFeasibleConstrained hmono ℱ)
    (configLPFeasibleConstrained_of_allocation hA)

/-- Optimal unconstrained max-min value is at most the unconstrained Configuration LP optimum. -/
theorem optMin_le_optLP [Nonempty P] [DecidableEq J] {f : Finset J → ℝ} (hmono : Monotone f) :
    optMin P J f ≤ optLP P J f := by
  rw [optMin_eq_optMinConstrained_true hmono]
  exact optMinConstrained_le_optLPConstrained hmono trivial

/-- `(D2)` feasibility implies `(D1)` feasibility (setting `z p = 1`, `main.tex:680`). -/
theorem dualD2_implies_dualD1 {f : Finset J → ℝ} {ℱ : Finset J → Prop} {T : ℝ}
    (h : DualD2FeasibleConstrained P J f ℱ T) :
    DualD1FeasibleConstrained P J f ℱ T := by
  obtain ⟨y, hy0, hysum, hycov⟩ := h
  refine ⟨y, fun _ ↦ 1, ⟨hy0, fun _ ↦ zero_le_one, fun _ C hℱ hT ↦ hycov C hℱ hT⟩, ?_⟩
  simpa using hysum

/-- `(D1)` feasibility implies `(D0)` is unbounded above (`main.tex:676-678`). -/
theorem dualD1_implies_dualD0_unbounded {f : Finset J → ℝ} {ℱ : Finset J → Prop} {T : ℝ}
    (h : DualD1FeasibleConstrained P J f ℱ T) (M : ℝ) :
    ∃ (y : J → ℝ) (z : P → ℝ),
      DualD0FeasibleConstrained P J f ℱ T y z ∧ M < ∑ p : P, z p - ∑ j : J, y j := by
  obtain ⟨y, z, ⟨hy0, hz0, hcov⟩, hlt⟩ := h
  have hdiff : 0 < ∑ p : P, z p - ∑ j : J, y j := sub_pos.mpr hlt
  let c : ℝ := max 1 ((M + 1) / (∑ p : P, z p - ∑ j : J, y j))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨fun j ↦ c * y j, fun p ↦ c * z p, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j; exact mul_nonneg hc_pos.le (hy0 j)
  · intro p; exact mul_nonneg hc_pos.le (hz0 p)
  · intro p C hℱ hT
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcov p C hℱ hT) hc_pos.le
  · rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    have hge : (M + 1) / (∑ p : P, z p - ∑ j : J, y j) ≤ c := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hge hdiff.le
    rw [div_mul_cancel₀ _ hdiff.ne'] at hmul
    linarith

/-- Weak duality (`main.tex:677-683`): feasibility of `(D1)` implies infeasibility of `(P)`. -/
theorem dualD1_implies_primal_infeasible [DecidableEq J] {f : Finset J → ℝ}
    {ℱ : Finset J → Prop} {T : ℝ}
    (hd : DualD1FeasibleConstrained P J f ℱ T) :
    ¬ ConfigLPFeasibleConstrained P J f ℱ T := by
  rintro ⟨x, hx0, hxsupp, hxp, hxj⟩
  obtain ⟨y, z, ⟨hy0, hz0, hcov⟩, hlt⟩ := hd
  have h1 : ∑ p : P, z p ≤ ∑ p : P, ∑ C : Finset J, x p C * (∑ j ∈ C, y j) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    calc z p = z p * 1 := (mul_one _).symm
      _ ≤ z p * ∑ C : Finset J, x p C := mul_le_mul_of_nonneg_left (hxp p) (hz0 p)
      _ = ∑ C : Finset J, z p * x p C := Finset.mul_sum _ _ _
      _ ≤ ∑ C : Finset J, x p C * (∑ j ∈ C, y j) := by
          refine Finset.sum_le_sum fun C _ ↦ ?_
          by_cases h0 : x p C = 0
          · simp [h0]
          · have hCT := hxsupp p C h0
            rw [mul_comm (z p)]
            exact mul_le_mul_of_nonneg_left (hcov p C hCT.1 hCT.2) (hx0 p C)
  have hswap : ∑ p : P, ∑ C : Finset J, x p C * (∑ j ∈ C, y j) =
      ∑ j : J, y j * (∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C), ∑ p : P, x p C) := by
    calc ∑ p : P, ∑ C : Finset J, x p C * (∑ j ∈ C, y j)
        = ∑ C : Finset J, (∑ p : P, x p C) * (∑ j ∈ C, y j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun C _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ C : Finset J, ∑ j : J,
            if j ∈ C then y j * (∑ p : P, x p C) else 0 := by
            refine Finset.sum_congr rfl fun C _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun j : J ↦ j ∈ C) = C := by
              ext j; simp
            rw [hfilt]
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j : J, ∑ C : Finset J, if j ∈ C then y j * (∑ p : P, x p C) else 0 :=
            Finset.sum_comm
      _ = ∑ j : J, y j * (∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C),
            ∑ p : P, x p C) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
  have h2 : ∑ j : J, y j * (∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C),
        ∑ p : P, x p C) ≤ ∑ j : J, y j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc y j * (∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j ∈ C), ∑ p : P, x p C)
        ≤ y j * 1 := mul_le_mul_of_nonneg_left (hxj j) (hy0 j)
      _ = y j := mul_one _
  linarith

/-- Weak duality corollary: feasibility of `(D2)` implies infeasibility of `(P)`. -/
theorem dualD2_implies_primal_infeasible [DecidableEq J] {f : Finset J → ℝ}
    {ℱ : Finset J → Prop} {T : ℝ}
    (hd : DualD2FeasibleConstrained P J f ℱ T) :
    ¬ ConfigLPFeasibleConstrained P J f ℱ T :=
  dualD1_implies_primal_infeasible (dualD2_implies_dualD1 hd)

/-- Proposition 4.1 (`prop:framework`, `main.tex:684-687`): if `(D2)` is feasible at every
threshold `T > B`, then `optLPConstrained P J f ℱ ≤ B`. -/
theorem prop_framework [Nonempty P] [DecidableEq J] {f : Finset J → ℝ} {ℱ : Finset J → Prop}
    (hℱ0 : ℱ ∅) {B : ℝ} (hdual : ∀ T : ℝ, B < T → DualD2FeasibleConstrained P J f ℱ T) :
    optLPConstrained P J f ℱ ≤ B := by
  refine csSup_le (nonempty_configLPFeasibleConstrained hℱ0) ?_
  intro T hT
  by_contra hgt
  exact dualD2_implies_primal_infeasible (hdual T (lt_of_not_ge hgt)) hT

/-- Direct version of Proposition 4.1 (`prop:framework`): if `(D2)` is feasible at threshold `B`,
then `(D2)` is feasible for all `T ≥ B`, so `optLPConstrained P J f ℱ ≤ B`. -/
theorem prop_framework_of_dualD2 [Nonempty P] [DecidableEq J] {f : Finset J → ℝ}
    {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) {B : ℝ} (hB : DualD2FeasibleConstrained P J f ℱ B) :
    optLPConstrained P J f ℱ ≤ B := by
  refine prop_framework hℱ0 fun T hBT ↦ ?_
  obtain ⟨y, hy0, hysum, hycov⟩ := hB
  exact ⟨y, hy0, hysum, fun C hℱ hT ↦ hycov C hℱ (hBT.le.trans hT)⟩

/-! ### Observation 4.2 (`obs:lower`) and Lemma 4.3 (`lem:no-big-integral`) -/

/-- Observation (`obs:lower`, `main.tex:690-695`), general family form: if `y ≥ 0` satisfies the
configuration constraints with `∑ y ≤ m` and some item `jStar` has `0 < y jStar` and belongs only
to strictly non-tight configurations, then lowering `y jStar` yields a feasible solution to `(D2)`.
-/
theorem obs_lower_of_pos {f : Finset J → ℝ} {ℱ : Finset J → Prop} {T : ℝ} {y : J → ℝ}
    (hy0 : ∀ j, 0 ≤ y j) (hysum : ∑ j : J, y j ≤ (Fintype.card P : ℝ))
    (hycov : ∀ C : Finset J, ℱ C → T ≤ f C → 1 ≤ ∑ j ∈ C, y j)
    {jStar : J} (hjPos : 0 < y jStar)
    (hstrict : ∀ C : Finset J, ℱ C → T ≤ f C → jStar ∈ C → 1 < ∑ j ∈ C, y j) :
    DualD2FeasibleConstrained P J f ℱ T := by
  classical
  let hit : Finset (Finset J) := Finset.univ.filter fun C ↦ ℱ C ∧ T ≤ f C ∧ jStar ∈ C
  let ε : ℝ := if h : hit.Nonempty then
      min (y jStar) (hit.inf' h fun C ↦ (∑ j ∈ C, y j) - 1)
    else y jStar
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · refine lt_min hjPos ?_
      rw [Finset.lt_inf'_iff]
      intro C hC
      obtain ⟨hℱ, hT, hjC⟩ := (Finset.mem_filter.mp hC).2
      linarith [hstrict C hℱ hT hjC]
    · exact hjPos
  have hε_le_y : ε ≤ y jStar := by
    dsimp only [ε]
    split_ifs with h
    · exact min_le_left _ _
    · exact le_rfl
  let y' : J → ℝ := fun j ↦ if j = jStar then y jStar - ε else y j
  refine ⟨y', ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = jStar
    · subst hj; dsimp only [y']; rw [ite_eq_left rfl]; linarith
    · dsimp only [y']; rw [ite_eq_right hj]; exact hy0 j
  · have hsum_eq : ∑ j : J, y' j = (∑ j : J, y j) - ε := by
      rw [← Finset.add_sum_erase _ y' (Finset.mem_univ jStar),
        ← Finset.add_sum_erase _ y (Finset.mem_univ jStar)]
      have hrest : ∑ j ∈ Finset.univ.erase jStar, y' j =
          ∑ j ∈ Finset.univ.erase jStar, y j :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [y']; rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      rw [hrest]
      dsimp only [y']; rw [ite_eq_left rfl]; ring
    linarith
  · intro C hℱ hT
    by_cases hjC : jStar ∈ C
    · have hC_hit : C ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hℱ, hT, hjC⟩
      have hne : hit.Nonempty := ⟨C, hC_hit⟩
      have hε_le_slack : ε ≤ (∑ j ∈ C, y j) - 1 := by
        dsimp only [ε]
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact (min_le_right _ _).trans
          (Finset.inf'_le (fun D : Finset J ↦ (∑ j ∈ D, y j) - 1) hC_hit)
      have hsumC : ∑ j ∈ C, y' j = (∑ j ∈ C, y j) - ε := by
        rw [← Finset.add_sum_erase _ y' hjC, ← Finset.add_sum_erase _ y hjC]
        have hrest : ∑ j ∈ C.erase jStar, y' j = ∑ j ∈ C.erase jStar, y j :=
          Finset.sum_congr rfl fun j hj ↦ by
            dsimp only [y']; rw [ite_eq_right (Finset.mem_erase.mp hj).1]
        rw [hrest]
        dsimp only [y']; rw [ite_eq_left rfl]; ring
      linarith
    · have hsumC : ∑ j ∈ C, y' j = ∑ j ∈ C, y j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : j ≠ jStar := fun h ↦ hjC (h ▸ hj)
          dsimp only [y']; exact ite_eq_right hne
      rw [hsumC]
      exact hycov C hℱ hT

/-- Observation (`obs:lower`, `main.tex:690-695`), unconditional unconstrained monotone form:
even if `y jStar = 0`, monotonicity forces every configuration `C` with `T ≤ f C` to have
`∑_{j ∈ C} y j > 1`, so `(D2)` is feasible unconditionally. -/
theorem obs_lower_monotone [Nonempty P] {f : Finset J → ℝ} (hmono : Monotone f) {T : ℝ}
    {y : J → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hysum : ∑ j : J, y j ≤ (Fintype.card P : ℝ))
    (hycov : ∀ C : Finset J, T ≤ f C → 1 ≤ ∑ j ∈ C, y j)
    {jStar : J} (hstrict : ∀ C : Finset J, T ≤ f C → jStar ∈ C → 1 < ∑ j ∈ C, y j) :
    DualD2Feasible P J f T := by
  classical
  by_cases hlt : ∑ j : J, y j < (Fintype.card P : ℝ)
  · exact ⟨y, hy0, hlt, fun C _ hT ↦ hycov C hT⟩
  · have hEq : ∑ j : J, y j = (Fintype.card P : ℝ) := le_antisymm hysum (le_of_not_gt hlt)
    by_cases hjPos : 0 < y jStar
    · exact obs_lower_of_pos hy0 hysum (fun C _ hT ↦ hycov C hT) hjPos
        (fun C _ hT hjC ↦ hstrict C hT hjC)
    · have hjZero : y jStar = 0 := le_antisymm (le_of_not_gt hjPos) (hy0 jStar)
      have hall_strict : ∀ C : Finset J, T ≤ f C → 1 < ∑ j ∈ C, y j := by
        intro C hT
        have hT' : T ≤ f (insert jStar C) := hT.trans (hmono (Finset.subset_insert jStar C))
        have hgt := hstrict (insert jStar C) hT' (Finset.mem_insert_self jStar C)
        by_cases hjC : jStar ∈ C
        · rwa [Finset.insert_eq_of_mem hjC] at hgt
        · rw [Finset.sum_insert hjC, hjZero, zero_add] at hgt
          exact hgt
      have hm_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hex_pos : ∃ j₁ : J, 0 < y j₁ := by
        by_contra hall
        push Not at hall
        have hzero : ∑ j : J, y j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
        linarith
      obtain ⟨j₁, hj₁⟩ := hex_pos
      exact obs_lower_of_pos hy0 hysum (fun C _ hT ↦ hycov C hT) hj₁
        (fun C _ hT _ ↦ hall_strict C hT)

/-- Edge-case counterexample for Observation 4.2 (`obs:lower`, `main.tex:690-695`) on a
non-upward-closed configuration family when `y jStar = 0`: on `1` player, `2` items,
`ℱ C ↔ C.card ≤ 1`, `f = modularSum [1, 0]`, `T = 1`, `y = [1, 0]`, item `jStar = 1` vacuously
belongs only to strict configurations, yet `(D2)` is infeasible because `{0}` forces `y 0 ≥ 1`. -/
theorem obs_lower_general_counterexample :
    ∃ (f : Finset (Fin 2) → ℝ) (ℱ : Finset (Fin 2) → Prop) (y : Fin 2 → ℝ),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧ ℱ ∅ ∧ (∀ S T, S ⊆ T → ℱ T → ℱ S) ∧
      (∀ j, 0 ≤ y j) ∧ ∑ j : Fin 2, y j ≤ (Fintype.card (Fin 1) : ℝ) ∧
      (∀ C : Finset (Fin 2), ℱ C → 1 ≤ f C → 1 ≤ ∑ j ∈ C, y j) ∧
      (∀ C : Finset (Fin 2), ℱ C → 1 ≤ f C → (1 : Fin 2) ∈ C → 1 < ∑ j ∈ C, y j) ∧
      ¬ DualD2FeasibleConstrained (Fin 1) (Fin 2) f ℱ 1 := by
  let w : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let f : Finset (Fin 2) → ℝ := modularSum w
  let ℱ : Finset (Fin 2) → Prop := fun C ↦ C.card ≤ 1
  refine ⟨f, ℱ, w, isSubmodular_modularSum w,
    monotone_modularSum (fun j ↦ by fin_cases j <;> simp [w]),
    by simp [f], by simp [ℱ], fun S T hST hT ↦ (Finset.card_le_card hST).trans hT,
    fun j ↦ by fin_cases j <;> simp [w],
    by simp [w], ?_, ?_, ?_⟩
  · intro C _ h1
    simpa [f, modularSum] using h1
  · intro C hℱ h1 hmem
    have hEq : C = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx ↦ by
      by_contra hne
      have hsub : ({x, 1} : Finset (Fin 2)) ⊆ C := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hx
        · exact Finset.mem_singleton.mp ha' ▸ hmem
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at h2
      omega⟩
    subst hEq
    simp [f, modularSum, w] at h1
    linarith
  · rintro ⟨y', hy'0, hy'sum, hy'cov⟩
    have h0 : 1 ≤ y' 0 := by
      have h := hy'cov {0} (by simp [ℱ]) (by simp [f, modularSum, w])
      simpa using h
    have h1 : 0 ≤ y' 1 := hy'0 1
    simp [Fin.sum_univ_two] at hy'sum
    linarith

/-- Lemma 4.3 (`lem:no-big-integral`, `main.tex:706-716`), constrained form: if item `j₀` satisfies
`ℱ {j₀}` and `optMinConstrained P J f ℱ < f {j₀}`, then removing `j₀` and one player `p₀` leaves
a nonempty smaller instance `(P', J', f', ℱ')` with `optMin' ≤ optMin` and `optLP ≤ optLP'`. -/
theorem lem_no_big_integral_constrained [Nonempty P] [DecidableEq P] [DecidableEq J]
    {f : Finset J → ℝ} (hmono : Monotone f) {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅)
    (p₀ : P) {j₀ : J} (hℱj₀ : ℱ {j₀}) (hbig : optMinConstrained P J f ℱ < f {j₀}) :
    let P' := {p : P // p ≠ p₀}
    let J' := Finset.univ.erase j₀
    let f' := restrictVal f J'
    let ℱ' : Finset {j : J // j ∈ J'} → Prop := fun S ↦ ℱ (S.image Subtype.val)
    Nonempty P' ∧
    (∀ (_ : Nonempty P'),
      optMinConstrained P' {j : J // j ∈ J'} f' ℱ' ≤ optMinConstrained P J f ℱ ∧
      optLPConstrained P J f ℱ ≤ optLPConstrained P' {j : J // j ∈ J'} f' ℱ') := by
  intro P' J' f' ℱ'
  have hP'_ne : Nonempty P' := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    let A0 : PartialAllocation P J :=
      { bundle := fun _ ↦ {j₀}
        pairwiseDisjoint := fun p₁ p₂ hne ↦ by
          have h1 : p₁ = p₀ := by
            by_contra h1ne; exact hEmpty.false ⟨p₁, h1ne⟩
          have h2 : p₂ = p₀ := by
            by_contra h2ne; exact hEmpty.false ⟨p₂, h2ne⟩
          exact absurd (h1.trans h2.symm) hne }
    have hle : f {j₀} ≤ optMinConstrained P J f ℱ := by
      have hmin : A0.fMin f = f {j₀} := by
        apply le_antisymm
        · exact A0.fMin_le f p₀
        · rw [PartialAllocation.le_fMin_iff]
          intro p; exact le_rfl
      rw [← hmin]
      exact fMin_le_optMinConstrained f (fun _ ↦ hℱj₀)
    linarith
  refine ⟨hP'_ne, fun _ ↦ ⟨?_, ?_⟩⟩
  · -- Part 1: `optMin' ≤ optMin`.
    refine optMinConstrained_le (by simpa [ℱ'] using hℱ0) fun A' hA' ↦ ?_
    let A : PartialAllocation P J :=
      { bundle := fun p ↦ if h : p = p₀ then {j₀} else (A'.bundle ⟨p, h⟩).image Subtype.val
        pairwiseDisjoint := fun p₁ p₂ hne ↦ by
          dsimp only
          by_cases h1 : p₁ = p₀ <;> by_cases h2 : p₂ = p₀
          · exact absurd (h1.trans h2.symm) hne
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
            rw [Finset.disjoint_singleton_left]
            intro hmem
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_erase.mp x.2).1 hx
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
            rw [Finset.disjoint_singleton_right]
            intro hmem
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_erase.mp x.2).1 hx
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hj₁
            obtain ⟨x₂, hx₂, hx12⟩ := Finset.mem_image.mp hj₂
            have hxeq : x₂ = x₁ := Subtype.ext hx12
            exact Finset.disjoint_left.mp
              (A'.pairwiseDisjoint (by intro heq; exact hne (congrArg Subtype.val heq)))
              hx₁ (hxeq ▸ hx₂) }
    have hA_feas : ∀ p : P, ℱ (A.bundle p) := fun p ↦ by
      by_cases hp : p = p₀
      · simp only [A, dite_eq_left_of_eq_true (eq_true hp)]; exact hℱj₀
      · simp only [A, dite_eq_right_of_eq_false (eq_false hp)]; exact hA' ⟨p, hp⟩
    have hA_le : A.fMin f ≤ optMinConstrained P J f ℱ := fMin_le_optMinConstrained f hA_feas
    by_contra hgt
    have hlt : optMinConstrained P J f ℱ < A'.fMin f' := lt_of_not_ge hgt
    have hmin_gt : optMinConstrained P J f ℱ < A.fMin f := by
      have : ∀ p : P, optMinConstrained P J f ℱ < f (A.bundle p) := fun p ↦ by
        by_cases hp : p = p₀
        · simp only [A, dite_eq_left_of_eq_true (eq_true hp)]; exact hbig
        · simp only [A, dite_eq_right_of_eq_false (eq_false hp)]
          rw [← restrictVal_eq_val_image f J']
          exact lt_of_lt_of_le hlt (A'.fMin_le f' ⟨p, hp⟩)
      obtain ⟨p_min, hp_min⟩ := A.exists_min_player f
      rw [← hp_min]
      exact this p_min
    linarith
  · -- Part 2: `optLP ≤ optLP'` via aggregated configuration projection dropping `C ∋ j₀`.
    refine csSup_le (nonempty_configLPFeasibleConstrained hℱ0) fun T hT ↦ ?_
    refine le_csSup (bddAbove_configLPFeasibleConstrained (monotone_restrictVal hmono J') ℱ') ?_
    change ConfigLPFeasibleConstrained P' {j : J // j ∈ J'} f' ℱ' T
    change ConfigLPFeasibleConstrained P J f ℱ T at hT
    rw [configLPFeasibleConstrained_iff_agg] at hT ⊢
    obtain ⟨X, hX0, hXsupp, hXsum, hXj⟩ := hT
    let lift : Finset {j : J // j ∈ J'} → Finset J := fun C' ↦ C'.image Subtype.val
    have hlift_inj : Function.Injective lift := by
      intro C₁ C₂ heq
      ext x
      have hx : x.1 ∈ lift C₁ ↔ x.1 ∈ lift C₂ := by rw [heq]
      simpa [lift] using hx
    have hlift_img : Finset.univ.image lift =
        Finset.univ.filter (fun C : Finset J ↦ j₀ ∉ C) := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨C', rfl⟩ hmem
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_erase.mp x.2).1 hx
      · intro hj₀C
        refine ⟨C.attach.map ⟨fun (x : {j : J // j ∈ C}) ↦
            (⟨x.1, Finset.mem_erase.mpr ⟨fun h ↦ hj₀C (h ▸ x.2), Finset.mem_univ _⟩⟩ :
              {j : J // j ∈ J'}),
          fun a b h ↦ Subtype.ext (congrArg (fun z : {j : J // j ∈ J'} ↦ z.1) h)⟩, ?_⟩
        ext j
        simp only [lift, Finset.mem_image, Finset.mem_map, Subtype.exists]
        constructor
        · rintro ⟨x, _, ⟨y, hy, _, heq⟩, rfl⟩
          cases heq
          exact hy
        · intro hjC
          exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hj₀C (h ▸ hjC), Finset.mem_univ _⟩,
            ⟨j, hjC, Finset.mem_attach _ _, rfl⟩, rfl⟩
    refine ⟨fun C' ↦ X (lift C'), fun C' ↦ hX0 (lift C'), ?_, ?_, ?_⟩
    · intro C' hne
      have h := hXsupp (lift C') hne
      refine ⟨h.1, ?_⟩
      dsimp only [f']
      rw [restrictVal_eq_val_image]
      exact h.2
    · dsimp only
      have hsum_not : ∑ C' : Finset {j : J // j ∈ J'}, X (lift C') =
          ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j₀ ∉ C), X C := by
        rw [← hlift_img, Finset.sum_image (fun a _ b _ h ↦ hlift_inj h)]
      have hsplit : ∑ C : Finset J, X C =
          ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j₀ ∈ C), X C +
            ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j₀ ∉ C), X C :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun C : Finset J ↦ j₀ ∈ C) X).symm
      have hcardP' : (Fintype.card P' : ℝ) = (Fintype.card P : ℝ) - 1 := by
        have hnat : Fintype.card P' + 1 = Fintype.card P := by
          have hsub : Fintype.card {p : P // ¬ p = p₀} =
              Fintype.card P - Fintype.card {p : P // p = p₀} :=
            Fintype.card_subtype_compl (fun p : P ↦ p = p₀)
          rw [Fintype.card_unique (α := {p : P // p = p₀})] at hsub
          have h1 : 1 ≤ Fintype.card P := Fintype.card_pos
          change Fintype.card {p : P // ¬ p = p₀} + 1 = Fintype.card P
          omega
        have : (Fintype.card P' : ℝ) + 1 = (Fintype.card P : ℝ) := by exact_mod_cast hnat
        linarith
      have hXj0 : ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j₀ ∈ C), X C ≤ 1 := by
        convert hXj j₀
      linarith
    · intro j'
      dsimp only
      have hfilt_sub : (Finset.univ.filter (fun C' : Finset {j : J // j ∈ J'} ↦ j' ∈ C')).image
          lift ⊆ Finset.univ.filter (fun C : Finset J ↦ j'.1 ∈ C) := by
        intro C hC
        obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr ⟨j', (Finset.mem_filter.mp hC').2, rfl⟩
      have hle1 : ∑ C' ∈ Finset.univ.filter (fun C' : Finset {j : J // j ∈ J'} ↦ j' ∈ C'),
          X (lift C') ≤ 1 := by
        calc ∑ C' ∈ Finset.univ.filter (fun C' : Finset {j : J // j ∈ J'} ↦ j' ∈ C'), X (lift C')
            = ∑ C ∈ (Finset.univ.filter (fun C' : Finset {j : J // j ∈ J'} ↦ j' ∈ C')).image lift,
                X C := (Finset.sum_image (fun a _ b _ h ↦ hlift_inj h)).symm
          _ ≤ ∑ C ∈ Finset.univ.filter (fun C : Finset J ↦ j'.1 ∈ C), X C :=
              Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun C _ _ ↦ hX0 C
          _ ≤ 1 := by convert hXj j'.1
      convert hle1

/-- Lemma 4.3 (`lem:no-big-integral`, `main.tex:706-716`), unconstrained form. -/
theorem lem_no_big_integral [Nonempty P] [DecidableEq P] [DecidableEq J]
    {f : Finset J → ℝ} (hmono : Monotone f) (p₀ : P) {j₀ : J} (hbig : optMin P J f < f {j₀}) :
    let P' := {p : P // p ≠ p₀}
    let J' := Finset.univ.erase j₀
    let f' := restrictVal f J'
    Nonempty P' ∧
    (∀ (_ : Nonempty P'),
      optMin P' {j : J // j ∈ J'} f' ≤ optMin P J f ∧
      optLP P J f ≤ optLP P' {j : J // j ∈ J'} f') := by
  have hbig' : optMinConstrained P J f (fun _ ↦ True) < f {j₀} := by
    rwa [← optMin_eq_optMinConstrained_true hmono]
  obtain ⟨hne, hres⟩ :=
    lem_no_big_integral_constrained hmono (ℱ := fun _ ↦ True) trivial p₀ trivial hbig'
  refine ⟨hne, fun h ↦ ?_⟩
  have ⟨h1, h2⟩ := hres h
  refine ⟨?_, h2⟩
  rwa [optMin_eq_optMinConstrained_true (monotone_restrictVal hmono _),
    optMin_eq_optMinConstrained_true hmono]

end LPDefinitions

/-! ### Zero-OPT and Positive Scaling Helpers -/

section ScalingAndZero

variable {P J : Type*} [Fintype P] [Nonempty P] [Fintype J] [DecidableEq J]

/-- For any downward-closed family `ℱ` with `ℱ ∅`, if `optMinConstrained P J f ℱ = 0`, then
`optLPConstrained P J f ℱ ≤ 0` (and in fact equals `0`). -/
theorem optLPConstrained_le_zero_of_optMinConstrained_eq_zero {f : Finset J → ℝ}
    (hf : IsSubmodular f) (h0 : f ∅ = 0) {ℱ : Finset J → Prop}
    (hℱ0 : ℱ ∅) (hdown : ∀ S T : Finset J, S ⊆ T → ℱ T → ℱ S)
    (hopt0 : optMinConstrained P J f ℱ = 0) :
    optLPConstrained P J f ℱ ≤ 0 := by
  classical
  let Jpos : Finset J := Finset.univ.filter fun j ↦ ℱ {j} ∧ 0 < f {j}
  have hcard_lt : Jpos.card < Fintype.card P := by
    by_contra hge
    have hle : Fintype.card P ≤ Fintype.card {j : J // j ∈ Jpos} := by
      rw [Fintype.card_coe]
      omega
    obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le hle
    let A : PartialAllocation P J :=
      { bundle := fun p ↦ {(σ p).1}
        pairwiseDisjoint := fun p₁ p₂ hne ↦
          Finset.disjoint_singleton.mpr fun heq ↦ hne (σ.injective (Subtype.ext heq)) }
    have hA_feas : ∀ p : P, ℱ (A.bundle p) := fun p ↦ (Finset.mem_filter.mp (σ p).2).2.1
    obtain ⟨p_min, hp_min⟩ := A.exists_min_player f
    have hpos : 0 < A.fMin f := by
      rw [← hp_min]
      exact (Finset.mem_filter.mp (σ p_min).2).2.2
    linarith [fMin_le_optMinConstrained f hA_feas]
  refine prop_framework hℱ0 fun T hTpos ↦ ?_
  refine ⟨fun j ↦ if j ∈ Jpos then 1 else 0, ?_, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> norm_num
  · have hsum : ∑ j : J, (if j ∈ Jpos then (1 : ℝ) else 0) = (Jpos.card : ℝ) := by
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun j : J ↦ j ∈ Jpos) = Jpos := by ext j; simp
      simp [this]
    rw [hsum]
    exact_mod_cast hcard_lt
  · intro C hℱC hTC
    have hex : ∃ j ∈ C, j ∈ Jpos := by
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ j ∈ C, f {j} ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        have hℱj : ℱ {j} := hdown {j} C (Finset.singleton_subset_iff.mpr hj) hℱC
        by_contra hpos
        exact hnone j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hℱj, lt_of_not_ge hpos⟩)
      linarith [val_le_sum_singleton hf h0 C]
    obtain ⟨j, hjC, hjPos⟩ := hex
    have h1 : (1 : ℝ) ≤ (fun x : J ↦ if x ∈ Jpos then (1 : ℝ) else 0) j := by simp [hjPos]
    exact h1.trans (Finset.single_le_sum (f := fun x : J ↦ if x ∈ Jpos then (1 : ℝ) else 0)
      (fun x _ ↦ by split_ifs <;> norm_num) hjC)

omit [Nonempty P] in
/-- Positive scaling of `(P)` feasibility. -/
theorem configLPFeasibleConstrained_smul {f : Finset J → ℝ} {ℱ : Finset J → Prop}
    {c T : ℝ} (hc : 0 < c) :
    ConfigLPFeasibleConstrained P J (fun S ↦ c * f S) ℱ (c * T) ↔
      ConfigLPFeasibleConstrained P J f ℱ T := by
  constructor <;> rintro ⟨x, hx0, hxsupp, hxp, hxj⟩ <;>
    refine ⟨x, hx0, fun p C hne ↦ ⟨(hxsupp p C hne).1, ?_⟩, hxp, hxj⟩
  · exact (mul_le_mul_iff_right₀ hc).mp (hxsupp p C hne).2
  · exact mul_le_mul_of_nonneg_left (hxsupp p C hne).2 hc.le

/-- Positive scaling of `optLPConstrained`. -/
theorem optLPConstrained_smul {f : Finset J → ℝ} (hmono : Monotone f)
    {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) {c : ℝ} (hc : 0 < c) :
    optLPConstrained P J (fun S ↦ c * f S) ℱ = c * optLPConstrained P J f ℱ := by
  have hmono_c : Monotone (fun S ↦ c * f S) := fun A B hAB ↦
    mul_le_mul_of_nonneg_left (hmono hAB) hc.le
  apply le_antisymm
  · refine csSup_le (nonempty_configLPFeasibleConstrained hℱ0) fun T hT ↦ ?_
    have hT' : ConfigLPFeasibleConstrained P J f ℱ (T / c) := by
      rw [← configLPFeasibleConstrained_smul hc, mul_div_cancel₀ _ hc.ne']
      exact hT
    have hle := le_csSup (bddAbove_configLPFeasibleConstrained hmono ℱ) hT'
    have := mul_le_mul_of_nonneg_left hle hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  · rw [← le_div_iff₀' hc]
    refine csSup_le (nonempty_configLPFeasibleConstrained hℱ0) fun T hT ↦ ?_
    rw [le_div_iff₀' hc]
    exact le_csSup (bddAbove_configLPFeasibleConstrained hmono_c ℱ)
      ((configLPFeasibleConstrained_smul hc).mpr hT)

end ScalingAndZero

/-- Positive scaling of `optMinConstrained`. -/
theorem optMinConstrained_smul {P J : Type*} [Fintype P] [Nonempty P] [Finite J]
    {f : Finset J → ℝ} {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) {c : ℝ} (hc : 0 < c) :
    optMinConstrained P J (fun S ↦ c * f S) ℱ = c * optMinConstrained P J f ℱ := by
  have hfMin_smul : ∀ A : PartialAllocation P J, A.fMin (fun S ↦ c * f S) = c * A.fMin f := by
    intro A
    apply le_antisymm
    · obtain ⟨p, hp⟩ := A.exists_min_player f
      rw [← hp]
      exact A.fMin_le (fun S ↦ c * f S) p
    · rw [PartialAllocation.le_fMin_iff]
      intro p
      exact mul_le_mul_of_nonneg_left (A.fMin_le f p) hc.le
  apply le_antisymm
  · refine optMinConstrained_le hℱ0 fun A hA ↦ ?_
    rw [hfMin_smul]
    exact mul_le_mul_of_nonneg_left (fMin_le_optMinConstrained f hA) hc.le
  · obtain ⟨A, hA, hEq⟩ := exists_optMinConstrained (P := P) (J := J) f hℱ0
    rw [← hEq, ← hfMin_smul]
    exact fMin_le_optMinConstrained (fun S ↦ c * f S) hA

/-! ### Theorem 1.3 (`th:3`): Integrality Gap at Most `3` for Submodular Valuations -/

section IntegralityGapThree

private theorem optLP_le_three_of_optMin_le_one_aux.{u, v} :
    ∀ (m : ℕ) {P : Type u} {J : Type v} [Fintype P] [Nonempty P] [Fintype J] [DecidableEq J]
      (_hm : Fintype.card P = m) {f : Finset J → ℝ},
      IsSubmodular f → Monotone f → f ∅ = 0 →
      optMin P J f ≤ 1 → optLP P J f ≤ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P J _ _ _ _ hm f hf hmono h0 hopt1
    classical
    by_cases hbig : ∃ j₀ : J, 1 < f {j₀}
    · obtain ⟨j₀, hj₀⟩ := hbig
      obtain ⟨p₀⟩ := ‹Nonempty P›
      have hstrict : optMin P J f < f {j₀} := lt_of_le_of_lt hopt1 hj₀
      obtain ⟨hne', hred⟩ := lem_no_big_integral hmono p₀ hstrict
      obtain ⟨hopt', hlp'⟩ := hred hne'
      have hcard' : Fintype.card {p : P // p ≠ p₀} < m := by
        have hsub : Fintype.card {p : P // ¬ p = p₀} =
            Fintype.card P - Fintype.card {p : P // p = p₀} :=
          Fintype.card_subtype_compl (fun p : P ↦ p = p₀)
        rw [Fintype.card_unique (α := {p : P // p = p₀})] at hsub
        have hpos : 0 < Fintype.card P := Fintype.card_pos
        change Fintype.card {p : P // ¬ p = p₀} < m
        omega
      have hle3 : optLP {p : P // p ≠ p₀} {j : J // j ∈ Finset.univ.erase j₀}
          (restrictVal f (Finset.univ.erase j₀)) ≤ 3 :=
        ih (Fintype.card {p : P // p ≠ p₀}) hcard' rfl
          (isSubmodular_restrictVal hf _) (monotone_restrictVal hmono _)
          (restrictVal_empty h0 _) (hopt'.trans hopt1)
      exact hlp'.trans hle3
    · push Not at hbig
      -- Base case: `∀ j, f {j} ≤ 1`. Maximize `∑ p, fBar (A_p)` for `fBar S = min (f S) 2`.
      let fBar : Finset J → ℝ := fun S ↦ min (f S) 2
      have hfBar_sub : IsSubmodular fBar := hf.min_const hmono 2
      have hfBar_mono : Monotone fBar := monotone_min_const hmono 2
      have hfBar_0 : fBar ∅ = 0 := by simp [fBar, h0]
      have hfBar_le2 : ∀ S : Finset J, fBar S ≤ 2 := fun S ↦ min_le_right (f S) 2
      have hAlloc_fin : Finite (PartialAllocation P J) := PartialAllocation.instFinite
      have _ : Fintype (PartialAllocation P J) := Fintype.ofFinite (PartialAllocation P J)
      have hne_all : (Finset.univ : Finset (PartialAllocation P J)).Nonempty :=
        ⟨PartialAllocation.empty, Finset.mem_univ _⟩
      obtain ⟨A, _, hAmax⟩ := Finset.exists_max_image Finset.univ
        (fun B : PartialAllocation P J ↦ B.fSum fBar) hne_all
      obtain ⟨q, hq_min⟩ := A.exists_min_player f
      have hfq_le1 : f (A.bundle q) ≤ 1 := by
        rw [hq_min]
        exact (fMin_le_optMin_of_monotone hmono A).trans hopt1
      let TBar : P → ℝ := fun p ↦ ∑ j ∈ A.bundle p, removeMarginal fBar j (A.bundle p)
      have hTBar_nonneg : ∀ p : P, 0 ≤ TBar p := fun p ↦
        Finset.sum_nonneg fun j _ ↦ removeMarginal_nonneg hfBar_mono j (A.bundle p)
      have hTBar_le2 : ∀ p : P, TBar p ≤ 2 := fun p ↦
        (sum_removeMarginal_le hfBar_sub hfBar_0 (A.bundle p)).trans (hfBar_le2 (A.bundle p))
      let y : J → ℝ := fun j ↦
        if h : ∃ p : P, j ∈ A.bundle p then
          if TBar h.choose = 0 then 0 else removeMarginal fBar j (A.bundle h.choose) / TBar h.choose
        else 0
      have hy_of_mem : ∀ {p : P} {j : J}, j ∈ A.bundle p →
          y j = if TBar p = 0 then 0 else removeMarginal fBar j (A.bundle p) / TBar p := by
        intro p j hj
        have hex : ∃ r : P, j ∈ A.bundle r := ⟨p, hj⟩
        dsimp only [y]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hpeq : hex.choose = p := A.eq_of_mem_bundle hex.choose_spec hj
        rw [hpeq]
      have hy_of_notMem : ∀ {j : J}, j ∉ A.allocated → y j = 0 := by
        intro j hj
        have hnot : ¬ ∃ r : P, j ∈ A.bundle r := fun ⟨r, hr⟩ ↦
          hj (PartialAllocation.mem_allocated.mpr ⟨r, hr⟩)
        dsimp only [y]
        exact dite_eq_right_of_eq_false (eq_false hnot)
      have hy0 : ∀ j : J, 0 ≤ y j := by
        intro j
        by_cases hj : j ∈ A.allocated
        · obtain ⟨p, hp⟩ := PartialAllocation.mem_allocated.mp hj
          rw [hy_of_mem hp]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (removeMarginal_nonneg hfBar_mono j (A.bundle p)) (hTBar_nonneg p)
        · rw [hy_of_notMem hj]
      have hy_mul_TBar : ∀ {p : P} {j : J}, j ∈ A.bundle p →
          removeMarginal fBar j (A.bundle p) = y j * TBar p := by
        intro p j hj
        rw [hy_of_mem hj]
        by_cases hT0 : TBar p = 0
        · rw [ite_eq_left hT0, zero_mul]
          have h0_all := (Finset.sum_eq_zero_iff_of_nonneg
            (fun x _ ↦ removeMarginal_nonneg hfBar_mono x (A.bundle p))).mp hT0
          exact h0_all j hj
        · rw [ite_eq_right hT0, div_mul_cancel₀ _ hT0]
      have hysum : ∑ j : J, y j ≤ (Fintype.card P : ℝ) := by
        have hsplit : ∑ j : J, y j = ∑ j ∈ A.allocated, y j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hy_of_notMem hj).symm
        rw [hsplit, A.sum_allocated]
        calc ∑ p : P, ∑ j ∈ A.bundle p, y j
            ≤ ∑ _p : P, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hcong : ∑ j ∈ A.bundle p, y j =
                  ∑ j ∈ A.bundle p,
                    if TBar p = 0 then 0 else removeMarginal fBar j (A.bundle p) / TBar p :=
                Finset.sum_congr rfl fun j hj ↦ hy_of_mem hj
              rw [hcong]
              by_cases hT0 : TBar p = 0
              · simp [hT0]
              · simp only [hT0, ↓reduceIte, ← Finset.sum_div]
                change TBar p / TBar p ≤ 1
                rw [div_self hT0]
          _ = (Fintype.card P : ℝ) := by simp
      refine prop_framework (ℱ := fun _ ↦ True) trivial fun T hT3 ↦ ?_
      have hstrict : ∀ C : Finset J, T ≤ f C → 1 < ∑ j ∈ C, y j := by
        intro C hTC
        by_contra hle1
        have hyC : ∑ j ∈ C, y j ≤ 1 := le_of_not_gt hle1
        have hmg_gt : 2 < ∑ j ∈ C, marginalGain f (A.bundle q) j := by
          have hsub := val_sub_le_sum_marginalGain hf hmono C (A.bundle q)
          linarith
        have hsum_2y : ∑ j ∈ C, 2 * y j < ∑ j ∈ C, marginalGain f (A.bundle q) j := by
          rw [← Finset.mul_sum]
          linarith
        have hex : ∃ jStar ∈ C, 2 * y jStar < marginalGain f (A.bundle q) jStar := by
          by_contra hall
          push Not at hall
          linarith [Finset.sum_le_sum hall]
        obtain ⟨jStar, _, hjStar⟩ := hex
        have hjStar_not_q : jStar ∉ A.bundle q := by
          intro hmem
          rw [marginalGain_of_mem hmem] at hjStar
          linarith [hy0 jStar]
        have hf_ins_le2 : f (insert jStar (A.bundle q)) ≤ 2 := by
          have h1 : f (insert jStar (A.bundle q)) ≤ f {jStar} + f (A.bundle q) := by
            simpa [Finset.singleton_union] using val_union_le_add hf hmono h0 {jStar} (A.bundle q)
          linarith [hbig jStar]
        have hmg_eq : marginalGain fBar (A.bundle q) jStar = marginalGain f (A.bundle q) jStar := by
          simp only [marginalGain, fBar, min_eq_left hf_ins_le2,
            min_eq_left (hfq_le1.trans (by norm_num : (1 : ℝ) ≤ 2))]
        by_cases halloc : jStar ∈ A.allocated
        · obtain ⟨p, hp⟩ := PartialAllocation.mem_allocated.mp halloc
          have hpq : p ≠ q := fun h ↦ hjStar_not_q (h ▸ hp)
          let A' := A.transferItem p q jStar hp
          have hmax_le : A'.fSum fBar ≤ A.fSum fBar := hAmax A' (Finset.mem_univ A')
          have hsum_diff : A'.fSum fBar - A.fSum fBar =
              marginalGain fBar (A.bundle q) jStar - removeMarginal fBar jStar (A.bundle p) :=
            A.fSum_transferItem fBar jStar hpq hp
          have hloss_le : removeMarginal fBar jStar (A.bundle p) ≤ 2 * y jStar := by
            rw [hy_mul_TBar hp]
            nlinarith [hy0 jStar, hTBar_le2 p]
          linarith
        · have hj_not_all : ∀ r : P, jStar ∉ A.bundle r := fun r hr ↦
            halloc (PartialAllocation.mem_allocated.mpr ⟨r, hr⟩)
          let A' := A.giveItem q jStar hj_not_all
          have hmax_le : A'.fSum fBar ≤ A.fSum fBar := hAmax A' (Finset.mem_univ A')
          have hsum_diff : A'.fSum fBar - A.fSum fBar = marginalGain fBar (A.bundle q) jStar :=
            A.fSum_giveItem fBar q jStar hj_not_all
          rw [hy_of_notMem halloc] at hjStar
          linarith
      by_cases hlt : ∑ j : J, y j < (Fintype.card P : ℝ)
      · exact ⟨y, hy0, hlt, fun C _ hTC ↦ (hstrict C hTC).le⟩
      · have hEq : ∑ j : J, y j = (Fintype.card P : ℝ) := le_antisymm hysum (le_of_not_gt hlt)
        have hm_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hex_pos : ∃ j₁ : J, 0 < y j₁ := by
          by_contra hall
          push Not at hall
          linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ hall j]
        obtain ⟨j₁, hj₁⟩ := hex_pos
        exact obs_lower_of_pos hy0 hysum (fun C _ hTC ↦ (hstrict C hTC).le) hj₁
          (fun C _ hTC _ ↦ hstrict C hTC)

/-- Theorem 1.3 (`th:3`, `main.tex:190-192` & `718-759`): for identical monotone submodular
valuations (`f ∅ = 0`), the integrality gap of the configuration LP is at most `3`, i.e.,
`optLP P J f ≤ 3 * optMin P J f`. -/
theorem theorem_integrality_gap_three {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) :
    optLP P J f ≤ 3 * optMin P J f := by
  have hopt_nonneg : 0 ≤ optMin P J f := optMin_nonneg hmono h0
  rcases hopt_nonneg.eq_or_lt with hzero | hpos
  · have hzero' : optMinConstrained P J f (fun _ ↦ True) = 0 := by
      rw [← optMin_eq_optMinConstrained_true hmono, ← hzero]
    have hle0 := optLPConstrained_le_zero_of_optMinConstrained_eq_zero hf h0 trivial
      (fun _ _ _ _ ↦ trivial) hzero'
    rw [← hzero, mul_zero]
    exact hle0
  · let c : ℝ := (optMin P J f)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hpos
    let g : Finset J → ℝ := fun S ↦ c * f S
    have hg_sub : IsSubmodular g := fun A B ↦ by
      dsimp only [g]
      have := mul_le_mul_of_nonneg_left (hf A B) hc_pos.le
      linarith
    have hg_mono : Monotone g := fun A B hAB ↦ mul_le_mul_of_nonneg_left (hmono hAB) hc_pos.le
    have hg_0 : g ∅ = 0 := by simp [g, h0]
    have hg_opt : optMin P J g = 1 := by
      rw [optMin_eq_optMinConstrained_true hg_mono, optMinConstrained_smul trivial hc_pos,
        ← optMin_eq_optMinConstrained_true hmono]
      exact inv_mul_cancel₀ hpos.ne'
    have hg_lp : optLP P J g ≤ 3 :=
      optLP_le_three_of_optMin_le_one_aux (Fintype.card P) rfl hg_sub hg_mono hg_0 hg_opt.le
    have hscale : optLP P J g = c * optLP P J f :=
      optLPConstrained_smul hmono trivial hc_pos
    rw [hscale] at hg_lp
    have hmul := mul_le_mul_of_nonneg_left hg_lp hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith

end IntegralityGapThree

/-! ### Proposition 1.4 (`prop:4-3`, Appendix C): `4/3` Lower Bound on the Integrality Gap -/

section IntegralityGapLower

private noncomputable def gapFourThirdsVal (S : Finset (Fin 2 × Fin 3)) : ℝ :=
  if S.card = 0 then 0
  else if S.card = 1 then 2
  else if S.card = 2 then
    if (∀ x ∈ S, x.1 = 0) ∨ (∀ x ∈ S, x.1 = 1) then 4 else 3
  else 4

private theorem gapFourThirdsVal_empty : gapFourThirdsVal ∅ = 0 := by
  simp [gapFourThirdsVal]

private theorem gapFourThirdsVal_le_four (S : Finset (Fin 2 × Fin 3)) :
    gapFourThirdsVal S ≤ 4 := by
  unfold gapFourThirdsVal
  split_ifs <;> norm_num

private theorem gapFourThirdsVal_monotone : Monotone gapFourThirdsVal := by
  intro A B hAB
  have hcard : A.card ≤ B.card := Finset.card_le_card hAB
  by_cases hA0 : A.card = 0
  · rw [Finset.card_eq_zero.mp hA0, gapFourThirdsVal_empty]
    unfold gapFourThirdsVal; split_ifs <;> norm_num
  · by_cases hA1 : A.card = 1
    · unfold gapFourThirdsVal
      have hB0 : B.card ≠ 0 := by omega
      simp only [hA1, hB0, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hA2 : A.card = 2
      · by_cases hB2 : B.card = 2
        · have hEq : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
          rw [hEq]
        · unfold gapFourThirdsVal
          have hB0 : B.card ≠ 0 := by omega
          have hB1 : B.card ≠ 1 := by omega
          simp only [hA2, hB0, hB1, hB2, ↓reduceIte]
          split_ifs <;> norm_num
      · have hB3 : B.card ≠ 0 ∧ B.card ≠ 1 ∧ B.card ≠ 2 := by omega
        unfold gapFourThirdsVal
        simp only [hA0, hA1, hA2, hB3.1, hB3.2.1, hB3.2.2, ↓reduceIte, le_refl]

private theorem gapFourThirdsVal_isSubmodular : IsSubmodular gapFourThirdsVal := by
  intro A B
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hleB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  by_cases hsub1 : A ⊆ B
  · rw [Finset.union_eq_right.mpr hsub1, Finset.inter_eq_left.mpr hsub1]; linarith
  · by_cases hsub2 : B ⊆ A
    · rw [Finset.union_eq_left.mpr hsub2, Finset.inter_eq_right.mpr hsub2]
    · have hltA : (A ∩ B).card < A.card := by
        refine lt_of_le_of_ne hleA fun heq ↦ hsub1 ?_
        have hEq : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq.ge
        rw [← hEq]; exact Finset.inter_subset_right
      have hltB : (A ∩ B).card < B.card := by
        refine lt_of_le_of_ne hleB fun heq ↦ hsub2 ?_
        have hEq : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq.ge
        rw [← hEq]; exact Finset.inter_subset_left
      have hu_le4 : gapFourThirdsVal (A ∪ B) ≤ 4 := gapFourThirdsVal_le_four (A ∪ B)
      by_cases hi0 : (A ∩ B).card = 0
      · have hi_val : gapFourThirdsVal (A ∩ B) = 0 := by
          rw [Finset.card_eq_zero.mp hi0, gapFourThirdsVal_empty]
        have hA_ge2 : 2 ≤ gapFourThirdsVal A := by
          unfold gapFourThirdsVal
          have hA0 : A.card ≠ 0 := by omega
          simp only [hA0, ↓reduceIte]; split_ifs <;> norm_num
        have hB_ge2 : 2 ≤ gapFourThirdsVal B := by
          unfold gapFourThirdsVal
          have hB0 : B.card ≠ 0 := by omega
          simp only [hB0, ↓reduceIte]; split_ifs <;> norm_num
        linarith
      · by_cases hi1 : (A ∩ B).card = 1
        · have hi_val : gapFourThirdsVal (A ∩ B) = 2 := by
            unfold gapFourThirdsVal; simp [hi1]
          have hA_ge3 : 3 ≤ gapFourThirdsVal A := by
            unfold gapFourThirdsVal
            have hA0 : A.card ≠ 0 := by omega
            have hA1 : A.card ≠ 1 := by omega
            simp only [hA0, hA1, ↓reduceIte]; split_ifs <;> norm_num
          have hB_ge3 : 3 ≤ gapFourThirdsVal B := by
            unfold gapFourThirdsVal
            have hB0 : B.card ≠ 0 := by omega
            have hB1 : B.card ≠ 1 := by omega
            simp only [hB0, hB1, ↓reduceIte]; split_ifs <;> norm_num
          linarith
        · have hA_val : gapFourThirdsVal A = 4 := by
            unfold gapFourThirdsVal
            have h1 : A.card ≠ 0 := by omega
            have h2 : A.card ≠ 1 := by omega
            have h3 : A.card ≠ 2 := by omega
            simp [h1, h2, h3]
          have hB_val : gapFourThirdsVal B = 4 := by
            unfold gapFourThirdsVal
            have h1 : B.card ≠ 0 := by omega
            have h2 : B.card ≠ 1 := by omega
            have h3 : B.card ≠ 2 := by omega
            simp [h1, h2, h3]
          have hi_le4 : gapFourThirdsVal (A ∩ B) ≤ 4 := gapFourThirdsVal_le_four (A ∩ B)
          linarith

/-- Proposition 1.4 (`prop:4-3`, `main.tex:194-196` & `911-924`): there exists a 3-player, 6-item
monotone submodular instance (`f ∅ = 0`) with `optMin = 3` and `optLP = 4`, so the integrality gap
of the configuration LP for identical submodular valuations is at least `4 / 3`. -/
theorem prop_integrality_gap_lower_four_thirds :
    ∃ f : Finset (Fin 2 × Fin 3) → ℝ,
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      optMin (Fin 3) (Fin 2 × Fin 3) f = 3 ∧
      optLP (Fin 3) (Fin 2 × Fin 3) f = 4 ∧
      optLP (Fin 3) (Fin 2 × Fin 3) f = (4 / 3) * optMin (Fin 3) (Fin 2 × Fin 3) f := by
  refine ⟨gapFourThirdsVal, gapFourThirdsVal_isSubmodular, gapFourThirdsVal_monotone,
    gapFourThirdsVal_empty, ?_⟩
  have hoptMin : optMin (Fin 3) (Fin 2 × Fin 3) gapFourThirdsVal = 3 := by
    apply le_antisymm
    · refine optMin_le fun A _ ↦ ?_
      by_contra hgt
      have hgt3 : ∀ p : Fin 3, 3 < gapFourThirdsVal (A.bundle p) := fun p ↦
        lt_of_lt_of_le (lt_of_not_ge hgt) (A.fMin_le gapFourThirdsVal p)
      have hcard_ge2 : ∀ p : Fin 3, 2 ≤ (A.bundle p).card := by
        intro p
        by_contra hlt2
        have hle2 : gapFourThirdsVal (A.bundle p) ≤ 2 := by
          unfold gapFourThirdsVal
          have h01 : (A.bundle p).card = 0 ∨ (A.bundle p).card = 1 := by omega
          rcases h01 with h | h <;> simp [h]
        linarith [hgt3 p]
      have hcard_sum : ∑ p : Fin 3, (A.bundle p).card ≤ 6 := by
        rw [← A.card_allocated]
        exact (Finset.card_le_univ _).trans (by decide)
      have hcard_eq2 : ∀ p : Fin 3, (A.bundle p).card = 2 := by
        intro p
        have h0 := hcard_ge2 0; have h1 := hcard_ge2 1; have h2 := hcard_ge2 2
        rw [Fin.sum_univ_three] at hcard_sum
        match p with
        | 0 => omega
        | 1 => omega
        | 2 => omega
      have halloc_card : A.allocated.card = 6 := by
        rw [A.card_allocated, Fin.sum_univ_three, hcard_eq2 0, hcard_eq2 1, hcard_eq2 2]
      have halloc_univ : A.allocated = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using halloc_card)
      have hmono_bundle : ∀ p : Fin 3,
          (∀ x ∈ A.bundle p, x.1 = 0) ∨ (∀ x ∈ A.bundle p, x.1 = 1) := by
        intro p
        have hp := hgt3 p
        unfold gapFourThirdsVal at hp
        rw [hcard_eq2 p] at hp
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hp
        by_contra hnot
        rw [ite_eq_right hnot] at hp
        linarith
      let S0 : Finset (Fin 2 × Fin 3) := Finset.univ.filter fun x ↦ x.1 = 0
      have hS0_card : S0.card = 3 := by decide
      have hS0_sum : S0.card = ∑ p : Fin 3, ((A.bundle p).filter fun x ↦ x.1 = 0).card := by
        have h1 : S0 = A.allocated.filter fun x ↦ x.1 = 0 := by rw [halloc_univ]
        rw [h1]
        have h2 : (A.allocated.filter fun x ↦ x.1 = 0).card =
            ∑ x ∈ A.allocated, if x.1 = 0 then 1 else 0 := by
          rw [Finset.card_filter]
        rw [h2, A.sum_allocated]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.card_filter _ _).symm
      have heven : ∀ p : Fin 3, Even ((A.bundle p).filter fun x ↦ x.1 = 0).card := by
        intro p
        rcases hmono_bundle p with h0 | h1
        · have heq : ((A.bundle p).filter fun x ↦ x.1 = 0) = A.bundle p :=
            Finset.filter_true_of_mem h0
          rw [heq, hcard_eq2 p]; exact ⟨1, rfl⟩
        · have heq : ((A.bundle p).filter fun x ↦ x.1 = 0) = ∅ :=
            Finset.filter_false_of_mem fun x hx ↦ by rw [h1 x hx]; decide
          rw [heq, Finset.card_empty]; exact ⟨0, rfl⟩
      have h3_even : Even (3 : ℕ) := by
        rw [← hS0_card, hS0_sum, Fin.sum_univ_three]
        exact ((heven 0).add (heven 1)).add (heven 2)
      obtain ⟨k, hk⟩ := h3_even
      omega
    · let A0 : PartialAllocation (Fin 3) (Fin 2 × Fin 3) :=
        { bundle := fun p ↦ {(0, p), (1, p)}
          pairwiseDisjoint := fun p₁ p₂ hne ↦ by
            dsimp only
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
              cases h <;> exact hne rfl }
      have hA0_comp : A0.IsComplete := PartialAllocation.isComplete_iff.mpr fun ⟨b, a⟩ ↦ by
        refine ⟨a, ?_⟩
        fin_cases b <;> simp [A0]
      have hA0_min : 3 ≤ A0.fMin gapFourThirdsVal := by
        rw [PartialAllocation.le_fMin_iff]
        intro p
        have hpair_ne : ((0 : Fin 2), p) ≠ ((1 : Fin 2), p) := by
          intro h; injection h with h1; exact absurd h1 (by decide)
        have hcard : (A0.bundle p).card = 2 := Finset.card_pair hpair_ne
        unfold gapFourThirdsVal
        simp only [hcard, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        split_ifs <;> norm_num
      exact hA0_min.trans (fMin_le_optMin gapFourThirdsVal hA0_comp)
  have hoptLP : optLP (Fin 3) (Fin 2 × Fin 3) gapFourThirdsVal = 4 := by
    apply le_antisymm
    · refine csSup_le (nonempty_configLPFeasibleConstrained trivial) fun T hT ↦ ?_
      have hle : T ≤ gapFourThirdsVal Finset.univ := by
        obtain ⟨x, _, hxsupp, hxp, _⟩ := hT
        have hex : ∃ C, x 0 C ≠ 0 := by
          by_contra hall; push Not at hall
          linarith [hxp 0, Finset.sum_eq_zero fun C (_ : C ∈ Finset.univ) ↦ hall C]
        obtain ⟨C, hC⟩ := hex
        exact (hxsupp 0 C hC).2.trans (gapFourThirdsVal_monotone (Finset.subset_univ C))
      exact hle.trans (gapFourThirdsVal_le_four Finset.univ)
    · refine le_csSup
        (bddAbove_configLPFeasibleConstrained gapFourThirdsVal_monotone (fun _ ↦ True)) ?_
      change ConfigLPFeasibleConstrained (Fin 3) (Fin 2 × Fin 3) gapFourThirdsVal (fun _ ↦ True) 4
      rw [configLPFeasibleConstrained_iff_agg]
      let monoPairs : Finset (Finset (Fin 2 × Fin 3)) :=
        Finset.univ.filter fun C ↦
          C.card = 2 ∧ ((∀ x ∈ C, x.1 = 0) ∨ (∀ x ∈ C, x.1 = 1))
      have hcard_mp : monoPairs.card = 6 := by decide
      refine ⟨fun C ↦ if C ∈ monoPairs then 1 / 2 else 0, ?_, ?_, ?_, ?_⟩
      · intro C; dsimp only; split_ifs <;> norm_num
      · intro C hne
        have hC : C ∈ monoPairs := by
          by_contra hnot; exact hne (ite_eq_right hnot)
        obtain ⟨hcard, hcol⟩ := (Finset.mem_filter.mp hC).2
        refine ⟨trivial, ?_⟩
        unfold gapFourThirdsVal
        simp only [hcard, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hcol]
        norm_num
      · rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun C ↦ C ∈ monoPairs) = monoPairs := by ext C; simp
        rw [hf, Finset.sum_const, hcard_mp]
        norm_num
      · intro j
        have hcount : (monoPairs.filter fun C ↦ j ∈ C).card = 2 := by
          rcases j with ⟨b, a⟩
          fin_cases b <;> fin_cases a <;> decide
        have hsum_eq : ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin 2 × Fin 3) ↦ j ∈ C),
            (if C ∈ monoPairs then (1 / 2 : ℝ) else 0) =
            ((monoPairs.filter fun C ↦ j ∈ C).card : ℝ) * (1 / 2) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter (fun C : Finset (Fin 2 × Fin 3) ↦ j ∈ C)).filter
              (fun C ↦ C ∈ monoPairs) = monoPairs.filter fun C ↦ j ∈ C := by
            ext C; simp [and_comm]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        dsimp only
        have hle1 : ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin 2 × Fin 3) ↦ j ∈ C),
            (if C ∈ monoPairs then (1 / 2 : ℝ) else 0) ≤ 1 := by
          rw [hsum_eq, hcount]
          norm_num
        convert hle1
  refine ⟨hoptMin, hoptLP, ?_⟩
  rw [hoptMin, hoptLP]
  norm_num

end IntegralityGapLower

end Papers.arxiv_2604_12417
