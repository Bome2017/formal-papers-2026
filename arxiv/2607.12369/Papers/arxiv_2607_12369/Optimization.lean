module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12369.Defs

/-!
# Nonlinear and Bilinear Mixed-Integer Formulations of the Clustering-Variance Risk

Formalizes Section 5 and Appendix A.10–A.11 of Banerjee, Lei, and
Mehrotra, *"Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering"*
(`arXiv:2607.12369v1`), establishing the exact bijection between contiguous binary segment
assignments and ordered change-point sequences together with the equivalence of the nonlinear
fractional binary program (`\eqref{nonlinear_model}`) and the bilinear reformulation
(`\eqref{linear_model}`).

## Main declarations

- `orderStatIndicator`: binary order-statistic indicator matrix `a_{i, u} = 1[x_i ≤ X_{(u)}]`.
- `IsFeasibleAssignment`: binary single-assignment, minimum-segment-length (`mMin`), and contiguity
  constraints (`\eqref{st_oneassign}`, `\eqref{st_length}`, `\eqref{st_mono}`).
- `IsMinLenChangePoints`, `inducedChangePoints`, `assignmentOfChangePoints`: explicit mutual
  inverses between `IsFeasibleAssignment n L mMin` and ordered change points with minimum segment
  length `mMin`.
- `nonlinearObj`, `IsOptimalAssignment`, `IsOptimalMinLenChangePoints`,
  `nonlinearObj_eq_mul_clusterVarRisk`, `proposition_optimization_equiv`,
  `proposition_optimization_minLenThree`, `proposition_optimization_unconstrained`: exact scaling
  identity `nonlinearObj x z = n * clusterVarRisk x (inducedChangePoints z)` and optimality
  equivalence for general `mMin ≥ 1`, `mMin = 3`, and unconstrained `mMin = 1`.
- `BilinearVars`, `IsFeasibleBilinear`, `bilinearObj`, `liftToBilinear`, `IsOptimalBilinear`,
  `bilinearObj_eq_nonlinearObj_of_feasible`, `isFeasibleBilinear_liftToBilinear`,
  `proposition_bilinear_equiv`: exact bilinear linearization and optimality equivalence.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Section 5 (`\label{prop:optimization}`, `\eqref{nonlinear_model}`), Appendix A.10
    (`\eqref{st_oneassign}`, `\eqref{st_length}`, `\eqref{st_mono}`): `orderStatIndicator`,
    `IsFeasibleAssignment`, `inducedChangePoints`, `assignmentOfChangePoints`, `nonlinearObj`,
    `nonlinearObj_eq_mul_clusterVarRisk`, `proposition_optimization_equiv`,
    `proposition_optimization_minLenThree`, `proposition_optimization_unconstrained`.
  - Section 5 (`\label{prop:bilinear}`, `\eqref{linear_model}`), Appendix A.11
    (`\eqref{t_set_sum}`): `BilinearVars`, `IsFeasibleBilinear`, `bilinearObj`, `liftToBilinear`,
    `bilinearObj_eq_nonlinearObj_of_feasible`, `isFeasibleBilinear_liftToBilinear`,
    `proposition_bilinear_equiv`.

## Formalization notes

- Scaling factor `n` and minimum segment length `mMin = 3` in `\label{prop:optimization}`
  (`preprint.tex:548–562, 1750–1769`): in `\eqref{eq:risk}`, integrating against `dF̂_n(u)`
  divides the sum over order statistics `X_{(u)}` by `n`, whereas `\eqref{nonlinear_model}` omits
  `n⁻¹`, so the nonlinear objective equals `n * R_n(τ')`; moreover, `\eqref{st_length}` imposes
  minimum segment length `3` whereas `\eqref{eq:risk}` ranges over all `0 < τ'_1 < ... < τ'_L < n`
  (minimum length `1`). Both `mMin = 3` and `mMin = 1` (via general `1 ≤ mMin`) and the exact
  factor `n` are formalized explicitly here (see `Papers/arxiv_2607_12369/README.md`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Finset TauCeti
open scoped BigOperators

/-! ### 1. Binary Assignment Matrix and Change-Point Bijection -/

section AssignmentBijection

/-- Binary indicator `a_{i, u} := 1[x_i ≤ X_{(u)}]` comparing observation `x_i` against the `u`-th
order statistic `orderStatistic u x`. -/
def orderStatIndicator {n : ℕ} (x : Fin n → ℝ) (i u : Fin n) : ℝ :=
  if x i ≤ orderStatistic u x then 1 else 0

lemma orderStatIndicator_def {n : ℕ} (x : Fin n → ℝ) (i u : Fin n) :
    orderStatIndicator x i u = if x i ≤ orderStatistic u x then 1 else 0 :=
  rfl

@[simp, grind =]
theorem orderStatIndicator_apply {n : ℕ} (x : Fin n → ℝ) (i u : Fin n) :
    orderStatIndicator x i u = if x i ≤ orderStatistic u x then 1 else 0 :=
  rfl

theorem orderStatIndicator_nonneg {n : ℕ} (x : Fin n → ℝ) (i u : Fin n) :
    0 ≤ orderStatIndicator x i u := by
  rw [orderStatIndicator_def]
  split_ifs <;> norm_num

theorem orderStatIndicator_le_one {n : ℕ} (x : Fin n → ℝ) (i u : Fin n) :
    orderStatIndicator x i u ≤ 1 := by
  rw [orderStatIndicator_def]
  split_ifs <;> norm_num

/-- Feasibility predicate for binary segment-assignment matrices `z : Fin n → Fin (L + 1) → ℕ`
enforcing binary values, single segment assignment (`\eqref{st_oneassign}`), minimum segment length
`mMin` (`\eqref{st_length}`), and monotone contiguity (`\eqref{st_mono}`). -/
def IsFeasibleAssignment (n L mMin : ℕ) (z : Fin n → Fin (L + 1) → ℕ) : Prop :=
  (∀ (i : Fin n) (l : Fin (L + 1)), z i l = 0 ∨ z i l = 1) ∧
    (∀ i : Fin n, ∑ l : Fin (L + 1), z i l = 1) ∧
    (∀ l : Fin (L + 1), mMin ≤ ∑ i : Fin n, z i l) ∧
    (∀ (i : Fin n) (hi : i.1 + 1 < n) (l : Fin (L + 1)),
      z i l ≤ ∑ l' : Fin (L + 1) with l ≤ l', z ⟨i.1 + 1, hi⟩ l')

lemma isFeasibleAssignment_def (n L mMin : ℕ) (z : Fin n → Fin (L + 1) → ℕ) :
    IsFeasibleAssignment n L mMin z =
      ((∀ (i : Fin n) (l : Fin (L + 1)), z i l = 0 ∨ z i l = 1) ∧
        (∀ i : Fin n, ∑ l : Fin (L + 1), z i l = 1) ∧
        (∀ l : Fin (L + 1), mMin ≤ ∑ i : Fin n, z i l) ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n) (l : Fin (L + 1)),
          z i l ≤ ∑ l' : Fin (L + 1) with l ≤ l', z ⟨i.1 + 1, hi⟩ l')) :=
  rfl

@[simp, grind =]
theorem isFeasibleAssignment_iff {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ} :
    IsFeasibleAssignment n L mMin z ↔
      (∀ (i : Fin n) (l : Fin (L + 1)), z i l = 0 ∨ z i l = 1) ∧
        (∀ i : Fin n, ∑ l : Fin (L + 1), z i l = 1) ∧
        (∀ l : Fin (L + 1), mMin ≤ ∑ i : Fin n, z i l) ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n) (l : Fin (L + 1)),
          z i l ≤ ∑ l' : Fin (L + 1) with l ≤ l', z ⟨i.1 + 1, hi⟩ l') :=
  Iff.rfl

/-- Strictly increasing interior change-point tuples `τ ∈ strictChangePointFinset n L` whose
consecutive segments all have length at least `mMin`. -/
def IsMinLenChangePoints (n L mMin : ℕ) (τ : Fin L → ℕ) : Prop :=
  τ ∈ strictChangePointFinset n L ∧
    ∀ l : Fin (L + 1), mMin ≤ extendEndpoints n τ l.succ - extendEndpoints n τ l.castSucc

@[simp, grind =]
theorem isMinLenChangePoints_iff {n L mMin : ℕ} {τ : Fin L → ℕ} :
    IsMinLenChangePoints n L mMin τ ↔
      τ ∈ strictChangePointFinset n L ∧
        ∀ l : Fin (L + 1), mMin ≤ extendEndpoints n τ l.succ - extendEndpoints n τ l.castSucc :=
  Iff.rfl

/-- Cumulative change-point sequence `τ'_l := ∑_{l' ≤ l} ∑_i z_{i, l'}` induced by a binary
assignment matrix `z`. -/
def inducedChangePoints {n L : ℕ} (z : Fin n → Fin (L + 1) → ℕ) (l : Fin L) : ℕ :=
  ∑ l' : Fin (L + 1) with l'.1 ≤ l.1, ∑ i : Fin n, z i l'

lemma inducedChangePoints_def {n L : ℕ} (z : Fin n → Fin (L + 1) → ℕ) (l : Fin L) :
    inducedChangePoints z l = ∑ l' : Fin (L + 1) with l'.1 ≤ l.1, ∑ i : Fin n, z i l' :=
  rfl

/-- Binary segment-assignment matrix `z_{i, l} := 1[τ'_{l-1} ≤ i < τ'_l]` induced by a change-point
tuple `τ : Fin L → ℕ`. -/
def assignmentOfChangePoints {n L : ℕ} (τ : Fin L → ℕ) (i : Fin n) (l : Fin (L + 1)) : ℕ :=
  if extendEndpoints n τ l.castSucc ≤ i.1 ∧ i.1 < extendEndpoints n τ l.succ then 1 else 0

lemma assignmentOfChangePoints_def {n L : ℕ} (τ : Fin L → ℕ) (i : Fin n) (l : Fin (L + 1)) :
    assignmentOfChangePoints τ i l =
      if extendEndpoints n τ l.castSucc ≤ i.1 ∧ i.1 < extendEndpoints n τ l.succ then 1 else 0 :=
  rfl

private lemma exists_assigned_seg {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (i : Fin n) :
    ∃ l : Fin (L + 1), z i l = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ l : Fin (L + 1), z i l = 0 := fun l ↦
    (hz.1 i l).resolve_right (hnone l)
  have hsum := hz.2.1 i
  simp [hzero] at hsum

private def assignedSeg {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (i : Fin n) : Fin (L + 1) :=
  (exists_assigned_seg hz i).choose

private lemma assignedSeg_spec {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (i : Fin n) :
    z i (assignedSeg hz i) = 1 :=
  (exists_assigned_seg hz i).choose_spec

private lemma eq_ite_assignedSeg {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (i : Fin n) (l : Fin (L + 1)) :
    z i l = if l = assignedSeg hz i then 1 else 0 := by
  by_cases hl : l = assignedSeg hz i
  · rw [ite_eq_left hl, hl]
    exact assignedSeg_spec hz i
  · rw [ite_eq_right hl]
    refine (hz.1 i l).resolve_right fun h1 ↦ ?_
    have hle : z i l + z i (assignedSeg hz i) ≤ ∑ l' : Fin (L + 1), z i l' :=
      Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        (Finset.mem_univ (assignedSeg hz i)) hl
    rw [h1, assignedSeg_spec hz i, hz.2.1 i] at hle
    omega

private lemma assignedSeg_step {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (i : Fin n) (hi : i.1 + 1 < n) :
    assignedSeg hz i ≤ assignedSeg hz ⟨i.1 + 1, hi⟩ := by
  by_contra hlt
  have hle := hz.2.2.2 i hi (assignedSeg hz i)
  rw [assignedSeg_spec hz i] at hle
  have hzero : (∑ l' : Fin (L + 1) with assignedSeg hz i ≤ l', z ⟨i.1 + 1, hi⟩ l') = 0 := by
    refine Finset.sum_eq_zero fun l' hl' ↦ ?_
    rw [Finset.mem_filter] at hl'
    rw [eq_ite_assignedSeg hz ⟨i.1 + 1, hi⟩ l', ite_eq_right]
    rintro rfl
    exact hlt hl'.2
  omega

private lemma assignedSeg_monotone {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) :
    Monotone (assignedSeg hz) := by
  intro i j hij
  suffices h : ∀ (d : ℕ) (hd : i.1 + d < n), assignedSeg hz i ≤ assignedSeg hz ⟨i.1 + d, hd⟩ by
    have hval : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
    have hj : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext hval
    simpa [hj] using h (j.1 - i.1) (by omega)
  intro d
  induction d with
  | zero =>
    intro hd
    have hi : (⟨i.1 + 0, hd⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
    rw [hi]
  | succ d ih =>
    intro hd
    have hd' : i.1 + d < n := by omega
    exact (ih hd').trans (assignedSeg_step hz ⟨i.1 + d, hd'⟩ hd)

private lemma mem_downward_closed_iff_lt_card {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hdown : ∀ i j : Fin n, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ i.1 < (Finset.univ.filter P).card := by
  constructor
  · intro hPi
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) ⊆ Finset.univ.filter P := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, hdown j i hj.2 hPi⟩
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1).card = i.1 + 1 := by
      rw [← Finset.card_range (i.1 + 1)]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnotP
    have hle : (Finset.univ.filter P).card ≤ (Finset.range i.1).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.1) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h)
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hij : i ≤ j := Nat.le_of_not_lt hge
      exact hnotP (hdown i j hij hj.2)
    rw [Finset.card_range] at hle
    omega

private lemma extendEndpoints_inducedChangePoints_eq {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (k : Fin (L + 2)) :
    extendEndpoints n (inducedChangePoints z) k =
      ∑ l' : Fin (L + 1) with l'.1 < k.1, ∑ i : Fin n, z i l' := by
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · simp
  · refine Fin.lastCases ?_ (fun j ↦ ?_) m
    · have hlast : (Fin.last L).succ = Fin.last (L + 1) := by ext; simp
      rw [hlast, extendEndpoints_last]
      have hfilt : (Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 < (Fin.last (L + 1)).1) =
          Finset.univ := Finset.filter_true_of_mem fun l' _ ↦ l'.2
      rw [hfilt, Finset.sum_comm]
      simp [hz.2.1]
    · rw [extendEndpoints_castSucc_succ, inducedChangePoints_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
      omega

/-- Under `IsFeasibleAssignment`, the length of segment `l` of `inducedChangePoints z` equals the
column sum `∑_i z_{i, l}`. -/
theorem extendEndpoints_inducedChangePoints_sub {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) (l : Fin (L + 1)) :
    extendEndpoints n (inducedChangePoints z) l.succ -
      extendEndpoints n (inducedChangePoints z) l.castSucc = ∑ i : Fin n, z i l := by
  rw [extendEndpoints_inducedChangePoints_eq hz l.succ,
    extendEndpoints_inducedChangePoints_eq hz l.castSucc]
  have hins : (Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 < l.succ.1) =
      insert l (Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 < l.castSucc.1) := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotMem : l ∉ Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 < l.castSucc.1 := by
    simp
  rw [hins, Finset.sum_insert hnotMem]
  omega

/-- Every feasible assignment `z` satisfies `(L + 1) * mMin ≤ n` (in particular `0 < n` and
`L < n` whenever `1 ≤ mMin`). -/
theorem mul_le_of_isFeasibleAssignment {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) :
    (L + 1) * mMin ≤ n := by
  calc (L + 1) * mMin
      = ∑ _l : Fin (L + 1), mMin := by simp
    _ ≤ ∑ l : Fin (L + 1), ∑ i : Fin n, z i l := Finset.sum_le_sum fun l _ ↦ hz.2.2.1 l
    _ = ∑ i : Fin n, ∑ l : Fin (L + 1), z i l := Finset.sum_comm
    _ = n := by simp [hz.2.1]

/-- For `1 ≤ mMin`, `inducedChangePoints z` maps `IsFeasibleAssignment n L mMin` into
`IsMinLenChangePoints n L mMin`. -/
theorem isMinLenChangePoints_inducedChangePoints {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hm : 1 ≤ mMin) (hz : IsFeasibleAssignment n L mMin z) :
    IsMinLenChangePoints n L mMin (inducedChangePoints z) := by
  have hlen (l : Fin (L + 1)) :
      mMin ≤ extendEndpoints n (inducedChangePoints z) l.succ -
        extendEndpoints n (inducedChangePoints z) l.castSucc := by
    rw [extendEndpoints_inducedChangePoints_sub hz l]
    exact hz.2.2.1 l
  have hgap : 1 ≤ minSegmentGap n (inducedChangePoints z) := by
    rw [minSegmentGap_def, Finset.le_inf'_iff]
    exact fun l _ ↦ hm.trans (hlen l)
  exact ⟨(mem_strictChangePointFinset_of_one_le_minSegmentGap hgap).2.2, hlen⟩

/-- Left-right inverse identity `assignmentOfChangePoints (inducedChangePoints z) = z` for every
feasible binary assignment `z`. -/
theorem assignmentOfChangePoints_inducedChangePoints {n L mMin : ℕ} {z : Fin n → Fin (L + 1) → ℕ}
    (hz : IsFeasibleAssignment n L mMin z) :
    assignmentOfChangePoints (inducedChangePoints z) = z := by
  have hmono := assignedSeg_monotone hz
  have hlt_iff (i : Fin n) (k : Fin (L + 2)) :
      i.1 < extendEndpoints n (inducedChangePoints z) k ↔ (assignedSeg hz i).1 < k.1 := by
    rw [extendEndpoints_inducedChangePoints_eq hz k, Finset.sum_comm]
    have hcard : (∑ i' : Fin n, ∑ l' : Fin (L + 1) with l'.1 < k.1, z i' l') =
        (Finset.univ.filter fun i' : Fin n ↦ (assignedSeg hz i').1 < k.1).card := by
      calc (∑ i' : Fin n, ∑ l' : Fin (L + 1) with l'.1 < k.1, z i' l')
          = ∑ i' : Fin n, if (assignedSeg hz i').1 < k.1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            simp_rw [eq_ite_assignedSeg hz i']
            by_cases hi' : (assignedSeg hz i').1 < k.1
            · rw [ite_eq_left hi', Finset.sum_eq_single (assignedSeg hz i')]
              · simp
              · intro l' _ hne
                exact ite_eq_right hne
              · intro hmem
                exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩))
            · rw [ite_eq_right hi']
              refine Finset.sum_eq_zero fun l' hl' ↦ ite_eq_right ?_
              rintro rfl
              exact hi' (Finset.mem_filter.mp hl').2
        _ = (Finset.univ.filter fun i' : Fin n ↦ (assignedSeg hz i').1 < k.1).card := by
            simp
    rw [hcard]
    exact (mem_downward_closed_iff_lt_card (P := fun i' : Fin n ↦ (assignedSeg hz i').1 < k.1)
      (fun a b hab hb ↦ lt_of_le_of_lt (hmono hab) hb) i).symm
  ext i l
  rw [assignmentOfChangePoints_def, eq_ite_assignedSeg hz i l]
  have hcond : (extendEndpoints n (inducedChangePoints z) l.castSucc ≤ i.1 ∧
      i.1 < extendEndpoints n (inducedChangePoints z) l.succ) ↔ l = assignedSeg hz i := by
    rw [← not_lt, hlt_iff i l.castSucc, hlt_iff i l.succ]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  by_cases h : l = assignedSeg hz i
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

private lemma strictMono_extendEndpoints_of_pos {n L : ℕ} (hn : 0 < n) {τ : Fin L → ℕ}
    (hτ : τ ∈ strictChangePointFinset n L) :
    StrictMono (extendEndpoints n τ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun l ↦ ?_
  cases L with
  | zero =>
    have hc : l.castSucc = 0 := Fin.ext (by simp)
    have hs : l.succ = Fin.last 1 := Fin.ext (by simp)
    rw [hc, hs, extendEndpoints_zero, extendEndpoints_last]
    exact hn
  | succ m =>
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · have h0 : extendEndpoints n τ (0 : Fin (m + 2)).castSucc = 0 := extendEndpoints_zero n τ
      have h1 : extendEndpoints n τ (0 : Fin (m + 2)).succ = τ 0 :=
        extendEndpoints_castSucc_succ n τ 0
      have hpos := ((mem_strictChangePointFinset_iff.mp hτ).2 0).1
      omega
    · refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · have hlast : (Fin.last m).succ.succ = Fin.last (m + 2) := by ext; simp
        have hcast : (Fin.last m).succ.castSucc = (Fin.last m).castSucc.succ := by ext; simp
        rw [hlast, hcast, extendEndpoints_last, extendEndpoints_castSucc_succ]
        exact ((mem_strictChangePointFinset_iff.mp hτ).2 (Fin.last m)).2
      · have h1 : r.castSucc.succ.castSucc = r.castSucc.castSucc.succ := by ext; simp
        have h2 : r.castSucc.succ.succ = r.succ.castSucc.succ := by ext; simp
        rw [h1, h2, extendEndpoints_castSucc_succ, extendEndpoints_castSucc_succ]
        exact (mem_strictChangePointFinset_iff.mp hτ).1 Fin.castSucc_lt_succ

private lemma monotone_extendEndpoints_of_mem {n L : ℕ} {τ : Fin L → ℕ}
    (hτ : τ ∈ strictChangePointFinset n L) :
    Monotone (extendEndpoints n τ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases L with
    | zero =>
      refine Fin.monotone_iff_le_succ.mpr fun l ↦ ?_
      have hc : l.castSucc = 0 := Fin.ext (by simp)
      have hs : l.succ = Fin.last 1 := Fin.ext (by simp)
      rw [hc, hs, extendEndpoints_zero, extendEndpoints_last]
    | succ m =>
      have hb := ((mem_strictChangePointFinset_iff.mp hτ).2 0).2
      omega
  · exact (strictMono_extendEndpoints_of_pos hn hτ).monotone

private lemma sum_assignmentOfChangePoints_segment {n L : ℕ} {τ : Fin L → ℕ}
    (hτ : τ ∈ strictChangePointFinset n L) (l : Fin (L + 1)) :
    ∑ i : Fin n, assignmentOfChangePoints τ i l =
      extendEndpoints n τ l.succ - extendEndpoints n τ l.castSucc := by
  have hl : extendEndpoints n τ l.succ ≤ n :=
    extendEndpoints_le_of_mem_strictChangePointFinset hτ l.succ
  simp_rw [assignmentOfChangePoints_def]
  rw [Finset.sum_boole, Nat.cast_id, ← Nat.card_Ico (extendEndpoints n τ l.castSucc)
    (extendEndpoints n τ l.succ)]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  · rw [Finset.mem_filter] at hi
    exact Finset.mem_Ico.mpr hi.2
  · rw [Finset.mem_Ico] at hm
    exact ⟨⟨m, lt_of_lt_of_le hm.2 hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

private lemma exists_unique_segment_of_monotone_endpoints {n L : ℕ} {t : Fin (L + 2) → ℕ}
    (ht : Monotone t) (h0 : t 0 = 0) (hlast : t (Fin.last (L + 1)) = n) (i : Fin n) :
    ∃ l₀ : Fin (L + 1), (t l₀.castSucc ≤ i.1 ∧ i.1 < t l₀.succ) ∧
      ∀ l : Fin (L + 1), l ≠ l₀ → ¬ (t l.castSucc ≤ i.1 ∧ i.1 < t l.succ) := by
  let S := Finset.univ.filter fun k : Fin (L + 2) ↦ t k ≤ i.1
  have h0S : (0 : Fin (L + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  let kmax := S.max' ⟨0, h0S⟩
  have hkmax_le : t kmax ≤ i.1 := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hkmax_lt : kmax < Fin.last (L + 1) := by
    refine lt_of_le_of_ne (Fin.le_last kmax) fun heq ↦ ?_
    rw [heq, hlast] at hkmax_le
    exact Nat.not_lt_of_ge hkmax_le i.2
  let l₀ : Fin (L + 1) := ⟨kmax.1, hkmax_lt⟩
  have hl₀_cast : l₀.castSucc = kmax := Fin.ext rfl
  have hl₀_lt : i.1 < t l₀.succ := by
    by_contra hge
    have hmem : l₀.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩
    have hle : l₀.succ ≤ kmax := Finset.le_max' S l₀.succ hmem
    rw [← hl₀_cast] at hle
    exact Fin.castSucc_lt_succ.not_ge hle
  refine ⟨l₀, ⟨by rwa [hl₀_cast], hl₀_lt⟩, fun l hne ⟨h1, h2⟩ ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : l.succ ≤ l₀.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have := ht hle
    rw [hl₀_cast] at this
    omega
  · have hle : l₀.succ ≤ l.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have := ht hle
    omega

/-- `assignmentOfChangePoints` maps `IsMinLenChangePoints n L mMin` into
`IsFeasibleAssignment n L mMin`. -/
theorem isFeasibleAssignment_assignmentOfChangePoints {n L mMin : ℕ} {τ : Fin L → ℕ}
    (hτ : IsMinLenChangePoints n L mMin τ) :
    IsFeasibleAssignment n L mMin (assignmentOfChangePoints τ) := by
  have hmono := monotone_extendEndpoints_of_mem hτ.1
  refine ⟨fun i l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun i hi l ↦ ?_⟩
  · rw [assignmentOfChangePoints_def]
    split_ifs <;> simp
  · obtain ⟨l₀, hl₀, hunique⟩ := exists_unique_segment_of_monotone_endpoints hmono
      (extendEndpoints_zero n τ) (extendEndpoints_last n τ) i
    rw [Finset.sum_eq_single l₀]
    · simp [assignmentOfChangePoints_def, hl₀]
    · intro l _ hne
      simp [assignmentOfChangePoints_def, hunique l hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ l₀))
  · rw [sum_assignmentOfChangePoints_segment hτ.1 l]
    exact hτ.2 l
  · rw [assignmentOfChangePoints_def]
    split_ifs with hseg
    · obtain ⟨l₁, hl₁, _⟩ := exists_unique_segment_of_monotone_endpoints hmono
        (extendEndpoints_zero n τ) (extendEndpoints_last n τ) ⟨i.1 + 1, hi⟩
      have hll₁ : l ≤ l₁ := by
        by_contra hnot
        have hlt : l₁.succ ≤ l.castSucc := Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hnot)
        have htle := hmono hlt
        dsimp at hl₁
        omega
      have hmem : l₁ ∈ Finset.univ.filter (fun l' : Fin (L + 1) ↦ l ≤ l') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l₁, hll₁⟩
      have h1 : assignmentOfChangePoints τ ⟨i.1 + 1, hi⟩ l₁ = 1 := by
        rw [assignmentOfChangePoints_def, ite_eq_left hl₁]
      calc 1 = assignmentOfChangePoints τ ⟨i.1 + 1, hi⟩ l₁ := h1.symm
        _ ≤ ∑ l' : Fin (L + 1) with l ≤ l', assignmentOfChangePoints τ ⟨i.1 + 1, hi⟩ l' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    · exact Nat.zero_le _

/-- Right-left inverse identity `inducedChangePoints (assignmentOfChangePoints τ) = τ` for every
`τ ∈ strictChangePointFinset n L`. -/
theorem inducedChangePoints_assignmentOfChangePoints {n L : ℕ} {τ : Fin L → ℕ}
    (hτ : τ ∈ strictChangePointFinset n L) :
    inducedChangePoints (assignmentOfChangePoints τ : Fin n → Fin (L + 1) → ℕ) = τ := by
  have hmono := monotone_extendEndpoints_of_mem hτ
  ext j
  rw [inducedChangePoints_def]
  have hseg (l' : Fin (L + 1)) :
      (∑ i : Fin n, assignmentOfChangePoints τ i l') =
        extendEndpoints n τ l'.succ - extendEndpoints n τ l'.castSucc :=
    sum_assignmentOfChangePoints_segment hτ l'
  simp_rw [hseg]
  suffices htel : ∀ (m : ℕ) (hm : m < L + 1),
      (∑ l' : Fin (L + 1) with l'.1 ≤ m,
        (extendEndpoints n τ l'.succ - extendEndpoints n τ l'.castSucc)) =
        extendEndpoints n τ ⟨m + 1, Nat.succ_lt_succ hm⟩ - extendEndpoints n τ 0 by
    have hval := htel j.1 (Nat.lt_succ_of_lt j.2)
    have hidx : (⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.2)⟩ : Fin (L + 2)) =
        j.castSucc.succ := Fin.ext rfl
    rw [hval, hidx, extendEndpoints_castSucc_succ, extendEndpoints_zero, Nat.sub_zero]
  intro m
  induction m with
  | zero =>
    intro hm
    have hfilt : (Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 ≤ 0) = {(0 : Fin (L + 1))} := by
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hfilt, Finset.sum_singleton]
    rfl
  | succ m ih =>
    intro hm
    have hm' : m < L + 1 := Nat.lt_of_succ_lt hm
    let lm : Fin (L + 1) := ⟨m + 1, hm⟩
    have hins : (Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 ≤ m + 1) =
        insert lm (Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 ≤ m) := by
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, lm]
      omega
    have hnotMem : lm ∉ Finset.univ.filter fun l' : Fin (L + 1) ↦ l'.1 ≤ m := by
      simp [lm]
    rw [hins, Finset.sum_insert hnotMem, ih hm']
    have hcast : lm.castSucc = ⟨m + 1, Nat.succ_lt_succ hm'⟩ := Fin.ext rfl
    have hsucc : lm.succ = ⟨m + 1 + 1, Nat.succ_lt_succ hm⟩ := Fin.ext rfl
    rw [hcast, hsucc]
    have hle1 : extendEndpoints n τ 0 ≤ extendEndpoints n τ ⟨m + 1, Nat.succ_lt_succ hm'⟩ :=
      hmono (Fin.zero_le _)
    have hle2 : extendEndpoints n τ ⟨m + 1, Nat.succ_lt_succ hm'⟩ ≤
        extendEndpoints n τ ⟨m + 1 + 1, Nat.succ_lt_succ hm⟩ :=
      hmono (Nat.le_succ (m + 1))
    omega

end AssignmentBijection

/-! ### 2. Nonlinear Binary Program and Proposition 1 -/

section NonlinearProgram

/-- Nonlinear fractional binary objective (`\eqref{nonlinear_model}`):
`∑_{l} ∑_{u} (∑_i a_{i,u} z_{i,l}) (1 - (∑_i a_{i,u} z_{i,l}) / (∑_i z_{i,l}))`. -/
def nonlinearObj {n L : ℕ} (x : Fin n → ℝ) (z : Fin n → Fin (L + 1) → ℕ) : ℝ :=
  ∑ l : Fin (L + 1), ∑ u : Fin n,
    (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) *
      (1 - (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) / (∑ i : Fin n, (z i l : ℝ)))

lemma nonlinearObj_def {n L : ℕ} (x : Fin n → ℝ) (z : Fin n → Fin (L + 1) → ℕ) :
    nonlinearObj x z =
      ∑ l : Fin (L + 1), ∑ u : Fin n,
        (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) *
          (1 - (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) /
            (∑ i : Fin n, (z i l : ℝ))) :=
  rfl

/-- Optimality of `z` for `nonlinearObj x` over `IsFeasibleAssignment n L mMin`. -/
def IsOptimalAssignment {n L : ℕ} (mMin : ℕ) (x : Fin n → ℝ)
    (z : Fin n → Fin (L + 1) → ℕ) : Prop :=
  IsFeasibleAssignment n L mMin z ∧
    ∀ z', IsFeasibleAssignment n L mMin z' → nonlinearObj x z ≤ nonlinearObj x z'

/-- Optimality of `τ` for `clusterVarRisk x` over `IsMinLenChangePoints n L mMin`. -/
def IsOptimalMinLenChangePoints {n L : ℕ} (mMin : ℕ) (x : Fin n → ℝ) (τ : Fin L → ℕ) : Prop :=
  IsMinLenChangePoints n L mMin τ ∧
    ∀ τ', IsMinLenChangePoints n L mMin τ' → clusterVarRisk x τ ≤ clusterVarRisk x τ'

/-- Exact objective scaling: for `1 ≤ mMin` and any feasible binary
assignment `z`, `nonlinearObj x z = n * clusterVarRisk x (inducedChangePoints z)`. -/
theorem nonlinearObj_eq_mul_clusterVarRisk {n L mMin : ℕ} (x : Fin n → ℝ)
    {z : Fin n → Fin (L + 1) → ℕ} (hm : 1 ≤ mMin) (hz : IsFeasibleAssignment n L mMin z) :
    nonlinearObj x z = (n : ℝ) * clusterVarRisk x (inducedChangePoints z) := by
  have hn_pos : 0 < n := by
    have hmul := mul_le_of_isFeasibleAssignment hz
    have h1 : 1 ≤ (L + 1) * mMin := Nat.mul_pos (Nat.succ_pos L) hm
    omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hτ := isMinLenChangePoints_inducedChangePoints hm hz
  have hmono := monotone_extendEndpoints_of_mem hτ.1
  have hz_eq := (assignmentOfChangePoints_inducedChangePoints hz).symm
  rw [nonlinearObj_def, clusterVarRisk_def, betweenClusterVar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [singleSegmentVar_eq_sum_orderStatistic]
  let a := extendEndpoints n (inducedChangePoints z) l.castSucc
  let b := extendEndpoints n (inducedChangePoints z) l.succ
  have hab : a ≤ b := hmono (Fin.castSucc_le_succ l)
  have hlen_nat : ∑ i : Fin n, z i l = b - a :=
    (extendEndpoints_inducedChangePoints_sub hz l).symm
  have hlen_real : (∑ i : Fin n, (z i l : ℝ)) = ((b - a : ℕ) : ℝ) := by
    exact_mod_cast hlen_nat
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by
    have hge : 1 ≤ b - a := hm.trans (hτ.2 l)
    exact_mod_cast hge
  have hsum_ind (u : Fin n) :
      (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) =
        ((b - a : ℕ) : ℝ) * segmentEmpiricalCdf x a b (orderStatistic u x) := by
    rw [mul_segmentEmpiricalCdf_eq_sum x hab (orderStatistic u x), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzil : z i l = if a ≤ i.1 ∧ i.1 < b then 1 else 0 := by
      have hcongr : z i l = assignmentOfChangePoints (inducedChangePoints z) i l :=
        congrFun (congrFun hz_eq i) l
      rw [hcongr, assignmentOfChangePoints_def]
    rw [hzil, orderStatIndicator_def]
    by_cases hseg : a ≤ i.1 ∧ i.1 < b
    · rw [ite_eq_left hseg, ite_eq_left hseg]
      simp only [Nat.cast_one, mul_one]
    · rw [ite_eq_right hseg, ite_eq_right hseg]
      simp only [Nat.cast_zero, mul_zero]
  calc ∑ u : Fin n,
        (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) *
          (1 - (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) /
            (∑ i : Fin n, (z i l : ℝ)))
      = ∑ u : Fin n, ((b - a : ℕ) : ℝ) *
          (segmentEmpiricalCdf x a b (orderStatistic u x) *
            (1 - segmentEmpiricalCdf x a b (orderStatistic u x))) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hsum_ind u, hlen_real, mul_div_cancel_left₀ _ hba_pos.ne', mul_assoc]
    _ = ((b - a : ℕ) : ℝ) * ∑ u : Fin n,
          segmentEmpiricalCdf x a b (orderStatistic u x) *
            (1 - segmentEmpiricalCdf x a b (orderStatistic u x)) := by
        rw [Finset.mul_sum]
    _ = (n : ℝ) * (((b - a : ℕ) : ℝ) * ((n : ℝ)⁻¹ * ∑ u : Fin n,
          segmentEmpiricalCdf x a b (orderStatistic u x) *
            (1 - segmentEmpiricalCdf x a b (orderStatistic u x)))) := by
        rw [← mul_assoc, mul_comm (n : ℝ) ((b - a : ℕ) : ℝ), mul_assoc,
          mul_inv_cancel_left₀ hn_ne]

/-- Optimality equivalence for Proposition 1 at any minimum segment
length `1 ≤ mMin`: `z` minimizes `nonlinearObj x` over `IsFeasibleAssignment n L mMin` if and only
if `z` is feasible and `inducedChangePoints z` minimizes `clusterVarRisk x` over
`IsMinLenChangePoints n L mMin`, with
`nonlinearObj x z = n * clusterVarRisk x (inducedChangePoints z)`. -/
theorem proposition_optimization_equiv {n L mMin : ℕ} (x : Fin n → ℝ)
    {z : Fin n → Fin (L + 1) → ℕ} (hm : 1 ≤ mMin) :
    (IsOptimalAssignment mMin x z ↔
      IsFeasibleAssignment n L mMin z ∧
        IsOptimalMinLenChangePoints mMin x (inducedChangePoints z)) ∧
      (IsFeasibleAssignment n L mMin z →
        nonlinearObj x z = (n : ℝ) * clusterVarRisk x (inducedChangePoints z)) := by
  refine ⟨⟨fun ⟨hz, hopt⟩ ↦ ⟨hz, isMinLenChangePoints_inducedChangePoints hm hz, fun τ' hτ' ↦ ?_⟩,
    fun ⟨hz, _, hopt⟩ ↦ ⟨hz, fun z' hz' ↦ ?_⟩⟩,
    fun hz ↦ nonlinearObj_eq_mul_clusterVarRisk x hm hz⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hmul := mul_le_of_isFeasibleAssignment hz
      have h1 : 1 ≤ (L + 1) * mMin := Nat.mul_pos (Nat.succ_pos L) hm
      exact_mod_cast (by omega : 0 < n)
    have hz' := isFeasibleAssignment_assignmentOfChangePoints hτ'
    have hineq := hopt (assignmentOfChangePoints τ') hz'
    rw [nonlinearObj_eq_mul_clusterVarRisk x hm hz,
      nonlinearObj_eq_mul_clusterVarRisk x hm hz',
      inducedChangePoints_assignmentOfChangePoints hτ'.1] at hineq
    exact le_of_mul_le_mul_left hineq hn_pos
  · rw [nonlinearObj_eq_mul_clusterVarRisk x hm hz,
      nonlinearObj_eq_mul_clusterVarRisk x hm hz']
    exact mul_le_mul_of_nonneg_left
      (hopt (inducedChangePoints z') (isMinLenChangePoints_inducedChangePoints hm hz'))
      (Nat.cast_nonneg n)

/-- Converse direction of Proposition 1: `τ` minimizes
`clusterVarRisk x` over `IsMinLenChangePoints n L mMin` (`1 ≤ mMin`) if and only if `τ` satisfies
`IsMinLenChangePoints n L mMin` and `assignmentOfChangePoints τ` minimizes `nonlinearObj x`. -/
theorem isOptimalMinLenChangePoints_iff_assignment {n L mMin : ℕ} (x : Fin n → ℝ)
    {τ : Fin L → ℕ} (hm : 1 ≤ mMin) :
    IsOptimalMinLenChangePoints mMin x τ ↔
      IsMinLenChangePoints n L mMin τ ∧
        IsOptimalAssignment mMin x (assignmentOfChangePoints τ) := by
  constructor
  · intro hopt
    have hz := isFeasibleAssignment_assignmentOfChangePoints hopt.1
    refine ⟨hopt.1, ((proposition_optimization_equiv x hm).1).mpr ⟨hz, ?_⟩⟩
    rwa [inducedChangePoints_assignmentOfChangePoints hopt.1.1]
  · rintro ⟨hτ, hopt⟩
    have h := (((proposition_optimization_equiv x hm).1).mp hopt).2
    rwa [inducedChangePoints_assignmentOfChangePoints hτ.1] at h

/-- Specialization of `proposition_optimization_equiv` to minimum segment length `mMin = 3`
(`\eqref{st_length}` in `preprint.tex:551`). -/
theorem proposition_optimization_minLenThree {n L : ℕ} (x : Fin n → ℝ)
    (z : Fin n → Fin (L + 1) → ℕ) :
    (IsOptimalAssignment 3 x z ↔
      IsFeasibleAssignment n L 3 z ∧
        IsOptimalMinLenChangePoints 3 x (inducedChangePoints z)) ∧
      (IsFeasibleAssignment n L 3 z →
        nonlinearObj x z = (n : ℝ) * clusterVarRisk x (inducedChangePoints z)) :=
  proposition_optimization_equiv x (by omega)

/-- For `mMin = 1` and `0 < n`, `IsMinLenChangePoints n L 1` coincides with the unconstrained
strictly ordered interior change-point set `strictChangePointFinset n L`. -/
theorem isMinLenChangePoints_one_iff {n L : ℕ} (hn : 0 < n) (τ : Fin L → ℕ) :
    IsMinLenChangePoints n L 1 τ ↔ τ ∈ strictChangePointFinset n L := by
  refine ⟨fun h ↦ h.1, fun hτ ↦ ⟨hτ, fun l ↦ ?_⟩⟩
  have hlt : extendEndpoints n τ l.castSucc < extendEndpoints n τ l.succ :=
    strictMono_extendEndpoints_of_pos hn hτ Fin.castSucc_lt_succ
  omega

/-- Specialization of `proposition_optimization_equiv` to `mMin = 1` (`0 < n`), giving exact
equivalence with unconstrained `IsOptimalChangePoints x` (`\eqref{eq:risk}`). -/
theorem proposition_optimization_unconstrained {n L : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (z : Fin n → Fin (L + 1) → ℕ) :
    (IsOptimalAssignment 1 x z ↔
      IsFeasibleAssignment n L 1 z ∧ IsOptimalChangePoints x (inducedChangePoints z)) ∧
      (IsFeasibleAssignment n L 1 z →
        nonlinearObj x z = (n : ℝ) * clusterVarRisk x (inducedChangePoints z)) := by
  have heq := proposition_optimization_equiv (z := z) x (le_refl 1)
  refine ⟨heq.1.trans (and_congr_right fun _ ↦ ?_), heq.2⟩
  simp only [IsOptimalMinLenChangePoints, isOptimalChangePoints_iff,
    isMinLenChangePoints_one_iff hn]

end NonlinearProgram

/-! ### 3. Bilinear Reformulation and Proposition 2 -/

section BilinearProgram

/-- Decision variables `(z, k, f, d, s)` of the bilinear reformulation (`\eqref{linear_model}`). -/
@[ext]
structure BilinearVars (n L : ℕ) where
  /-- Binary segment-assignment matrix `z_{i, l} ∈ {0, 1}`. -/
  z : Fin n → Fin (L + 1) → ℕ
  /-- Reciprocal segment-length variables `k_l`. -/
  k : Fin (L + 1) → ℝ
  /-- Empirical segment distribution variables `f_{u, l}` at order statistics `X_{(u)}`. -/
  f : Fin n → Fin (L + 1) → ℝ
  /-- Complementary variables `d_{u, l} = 1 - f_{u, l}`. -/
  d : Fin n → Fin (L + 1) → ℝ
  /-- Bilinear summand variables `s_{u, l}`. -/
  s : Fin n → Fin (L + 1) → ℝ

/-- Feasibility constraints of the bilinear reformulation (`\eqref{linear_model}`). -/
def IsFeasibleBilinear {n L : ℕ} (mMin : ℕ) (x : Fin n → ℝ) (v : BilinearVars n L) : Prop :=
  IsFeasibleAssignment n L mMin v.z ∧
    (∀ l : Fin (L + 1), ∑ i : Fin n, v.k l * (v.z i l : ℝ) = 1) ∧
    (∀ (u : Fin n) (l : Fin (L + 1)),
      v.f u l = ∑ i : Fin n, orderStatIndicator x i u * v.k l * (v.z i l : ℝ)) ∧
    (∀ (u : Fin n) (l : Fin (L + 1)), v.d u l + v.f u l = 1) ∧
    (∀ (u : Fin n) (l : Fin (L + 1)),
      v.s u l = ∑ i : Fin n, orderStatIndicator x i u * v.d u l * (v.z i l : ℝ)) ∧
    (∀ l : Fin (L + 1), 0 ≤ v.k l) ∧
    (∀ (u : Fin n) (l : Fin (L + 1)), 0 ≤ v.f u l ∧ 0 ≤ v.d u l ∧ 0 ≤ v.s u l)

/-- Linear objective `∑_{l} ∑_{u} s_{u, l}` of the bilinear reformulation
(`\eqref{linear_model}`). -/
def bilinearObj {n L : ℕ} (v : BilinearVars n L) : ℝ :=
  ∑ l : Fin (L + 1), ∑ u : Fin n, v.s u l

lemma bilinearObj_def {n L : ℕ} (v : BilinearVars n L) :
    bilinearObj v = ∑ l : Fin (L + 1), ∑ u : Fin n, v.s u l :=
  rfl

/-- Constructive lifting `z ↦ (z, k^*, f^*, d^*, s^*)` (`\eqref{t_set_sum}`). -/
def liftToBilinear {n L : ℕ} (x : Fin n → ℝ) (z : Fin n → Fin (L + 1) → ℕ) : BilinearVars n L where
  z := z
  k l := (∑ i : Fin n, (z i l : ℝ))⁻¹
  f u l := ∑ i : Fin n, orderStatIndicator x i u * (∑ j : Fin n, (z j l : ℝ))⁻¹ * (z i l : ℝ)
  d u l := 1 - ∑ i : Fin n, orderStatIndicator x i u * (∑ j : Fin n, (z j l : ℝ))⁻¹ * (z i l : ℝ)
  s u l := ∑ i : Fin n, orderStatIndicator x i u *
    (1 - ∑ i' : Fin n, orderStatIndicator x i' u * (∑ j : Fin n, (z j l : ℝ))⁻¹ * (z i' l : ℝ)) *
      (z i l : ℝ)

/-- Optimality of `v` for `bilinearObj` over `IsFeasibleBilinear mMin x`. -/
def IsOptimalBilinear {n L : ℕ} (mMin : ℕ) (x : Fin n → ℝ) (v : BilinearVars n L) : Prop :=
  IsFeasibleBilinear mMin x v ∧
    ∀ v' : BilinearVars n L, IsFeasibleBilinear mMin x v' → bilinearObj v ≤ bilinearObj v'

/-- For `1 ≤ mMin`, lifting any feasible binary assignment `z` produces a feasible solution of the
bilinear program (`\eqref{linear_model}`). -/
theorem isFeasibleBilinear_liftToBilinear {n L mMin : ℕ} (x : Fin n → ℝ)
    {z : Fin n → Fin (L + 1) → ℕ} (hm : 1 ≤ mMin) (hz : IsFeasibleAssignment n L mMin z) :
    IsFeasibleBilinear mMin x (liftToBilinear x z) := by
  have hpos (l : Fin (L + 1)) : (0 : ℝ) < ∑ i : Fin n, (z i l : ℝ) := by
    have hge : 1 ≤ ∑ i : Fin n, z i l := hm.trans (hz.2.2.1 l)
    have hcast : ((∑ i : Fin n, z i l : ℕ) : ℝ) = ∑ i : Fin n, (z i l : ℝ) := Nat.cast_sum _ _
    rw [← hcast]
    exact_mod_cast hge
  have hf_le_one (u : Fin n) (l : Fin (L + 1)) : (liftToBilinear x z).f u l ≤ 1 := by
    dsimp only [liftToBilinear]
    calc (∑ i : Fin n, orderStatIndicator x i u * (∑ j : Fin n, (z j l : ℝ))⁻¹ * (z i l : ℝ))
        = (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) *
            (∑ j : Fin n, (z j l : ℝ))⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (∑ i : Fin n, 1 * (z i l : ℝ)) * (∑ j : Fin n, (z j l : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (hpos l).le)
          exact mul_le_mul_of_nonneg_right (orderStatIndicator_le_one x i u) (Nat.cast_nonneg _)
      _ = 1 := by
          simp only [one_mul]
          exact mul_inv_cancel₀ (hpos l).ne'
  refine ⟨hz, fun l ↦ ?_, fun _ _ ↦ rfl, fun u l ↦ ?_, fun _ _ ↦ rfl, fun l ↦ ?_, fun u l ↦ ?_⟩
  · dsimp only [liftToBilinear]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (hpos l).ne'
  · dsimp only [liftToBilinear]
    ring
  · dsimp only [liftToBilinear]
    exact inv_nonneg.mpr (hpos l).le
  · have hf0 : 0 ≤ (liftToBilinear x z).f u l := by
      dsimp only [liftToBilinear]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (orderStatIndicator_nonneg x i u)
        (inv_nonneg.mpr (hpos l).le)) (Nat.cast_nonneg _)
    have hd0 : 0 ≤ (liftToBilinear x z).d u l := by
      have h1 := hf_le_one u l
      dsimp only [liftToBilinear] at h1 ⊢
      linarith
    refine ⟨hf0, hd0, ?_⟩
    change 0 ≤ ∑ i : Fin n,
      orderStatIndicator x i u * (liftToBilinear x z).d u l * (z i l : ℝ)
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (orderStatIndicator_nonneg x i u) hd0) (Nat.cast_nonneg _)

/-- Every feasible point `v` of the bilinear program coincides with `liftToBilinear x v.z`. -/
theorem eq_liftToBilinear_of_feasible {n L mMin : ℕ} (x : Fin n → ℝ) {v : BilinearVars n L}
    (hv : IsFeasibleBilinear mMin x v) :
    v = liftToBilinear x v.z := by
  have hk (l : Fin (L + 1)) : v.k l = (∑ i : Fin n, (v.z i l : ℝ))⁻¹ := by
    have h1 := hv.2.1 l
    rw [← Finset.mul_sum] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hf (u : Fin n) (l : Fin (L + 1)) : v.f u l = (liftToBilinear x v.z).f u l := by
    rw [hv.2.2.1 u l]
    dsimp only [liftToBilinear]
    simp_rw [hk l]
  have hd (u : Fin n) (l : Fin (L + 1)) : v.d u l = (liftToBilinear x v.z).d u l := by
    have h1 := hv.2.2.2.1 u l
    rw [hf u l] at h1
    dsimp only [liftToBilinear] at h1 ⊢
    linarith
  ext
  · rfl
  · rename_i l
    exact hk l
  · rename_i u l
    exact hf u l
  · rename_i u l
    exact hd u l
  · rename_i u l
    rw [hv.2.2.2.2.1 u l]
    dsimp only [liftToBilinear]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hd u l]
      rfl

/-- Exact objective agreement on `liftToBilinear x z`. -/
theorem bilinearObj_liftToBilinear {n L : ℕ} (x : Fin n → ℝ) (z : Fin n → Fin (L + 1) → ℕ) :
    bilinearObj (liftToBilinear x z) = nonlinearObj x z := by
  rw [bilinearObj_def, nonlinearObj_def]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only [liftToBilinear]
  have hf_eq : (∑ i' : Fin n, orderStatIndicator x i' u *
      (∑ j : Fin n, (z j l : ℝ))⁻¹ * (z i' l : ℝ)) =
      (∑ i' : Fin n, orderStatIndicator x i' u * (z i' l : ℝ)) /
        (∑ j : Fin n, (z j l : ℝ)) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  rw [hf_eq]
  let c := 1 - (∑ i' : Fin n, orderStatIndicator x i' u * (z i' l : ℝ)) /
    (∑ j : Fin n, (z j l : ℝ))
  calc (∑ i : Fin n, orderStatIndicator x i u * c * (z i l : ℝ))
      = ∑ i : Fin n, (orderStatIndicator x i u * (z i l : ℝ)) * c :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin n, orderStatIndicator x i u * (z i l : ℝ)) * c :=
        (Finset.sum_mul _ _ c).symm

/-- For any feasible `v` of `IsFeasibleBilinear mMin x`, `bilinearObj v = nonlinearObj x v.z`. -/
theorem bilinearObj_eq_nonlinearObj_of_feasible {n L mMin : ℕ} (x : Fin n → ℝ)
    {v : BilinearVars n L} (hv : IsFeasibleBilinear mMin x v) :
    bilinearObj v = nonlinearObj x v.z := by
  conv_lhs => rw [eq_liftToBilinear_of_feasible x hv]
  exact bilinearObj_liftToBilinear x v.z

/-- Proposition 2: for any `1 ≤ mMin` (including `mMin = 3` and
`mMin = 1`), `z` is optimal for `nonlinearObj x` over `IsFeasibleAssignment n L mMin` if and only
if `liftToBilinear x z` is optimal for `bilinearObj` over `IsFeasibleBilinear mMin x`, and
conversely every optimal bilinear solution `v` has `v.z` optimal for `nonlinearObj x` with equal
objective value `bilinearObj v = nonlinearObj x v.z`. -/
theorem proposition_bilinear_equiv {n L mMin : ℕ} (x : Fin n → ℝ) (hm : 1 ≤ mMin) :
    (∀ z : Fin n → Fin (L + 1) → ℕ,
      IsOptimalAssignment mMin x z ↔ IsOptimalBilinear mMin x (liftToBilinear x z)) ∧
    (∀ v : BilinearVars n L,
      IsOptimalBilinear mMin x v →
        v = liftToBilinear x v.z ∧ IsOptimalAssignment mMin x v.z ∧
          bilinearObj v = nonlinearObj x v.z) := by
  have hlift (z : Fin n → Fin (L + 1) → ℕ) :
      IsOptimalAssignment mMin x z ↔ IsOptimalBilinear mMin x (liftToBilinear x z) := by
    constructor
    · rintro ⟨hz, hopt⟩
      refine ⟨isFeasibleBilinear_liftToBilinear x hm hz, fun v' hv' ↦ ?_⟩
      rw [bilinearObj_liftToBilinear x z, bilinearObj_eq_nonlinearObj_of_feasible x hv']
      exact hopt v'.z hv'.1
    · rintro ⟨hv, hopt⟩
      refine ⟨hv.1, fun z' hz' ↦ ?_⟩
      have hineq := hopt (liftToBilinear x z') (isFeasibleBilinear_liftToBilinear x hm hz')
      rwa [bilinearObj_liftToBilinear x z, bilinearObj_liftToBilinear x z'] at hineq
  refine ⟨hlift, fun v hopt ↦ ?_⟩
  have heq := eq_liftToBilinear_of_feasible x hopt.1
  have hopt_lift : IsOptimalBilinear mMin x (liftToBilinear x v.z) := by
    rwa [← heq]
  exact ⟨heq, (hlift v.z).mpr hopt_lift, bilinearObj_eq_nonlinearObj_of_feasible x hopt.1⟩

end BilinearProgram

end Papers.arxiv_2607_12369
