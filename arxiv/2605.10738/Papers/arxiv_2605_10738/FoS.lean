module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Decentralized
   Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance",
   arXiv:2605.10738, https://arxiv.org/abs/2605.10738. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10738.Defs

/-!
# Freeze-or-Shift (FoS) Safe-Set Update and Plug-and-Play Geometry

Formalization of the Freeze-or-Shift (`FoS`) local safe-set update rule, its closed-loop
disjointness invariance property, and the history-free plug-and-play (`PnP`) safe-set
reconstruction geometry under standard Lean axioms:

1. **Freeze indicator and `FoS` update**: `freezeIndicator`, exact intersection and Euclidean
   distance characterizations (`freezeIndicator_eq_one_iff`, `freezeIndicator_eq_zero_iff`,
   `freezeIndicator_eq_one_iff_dist`, `freezeIndicator_eq_zero_iff_dist`), and `fosUpdateSafeSet`
   with radius preservation bounds.
2. **Closed-loop rollout and disjointness invariance**: `fosRolloutSafeSets`, one-step
   preservation `fosUpdate_disjoint`, and inductive pairwise disjointness invariance
   `disjoint_invariance`.
3. **Frozen-set overapproximation**: `recRadius`, `recBall`, and `outer_approx_frozen` proving
   `S.set ⊆ (recBall p r Rmax).set` from the footprint-margin bound and radius upper bound.
4. **Plug-and-play (`PnP`) join and leave**: `pnpRepSafeSet`, `IsFeasibleJoinInit`, join
   disjointness preservation (`join_pairwise_disjoint`, `join_disjoint_invariance`), and leave
   disjointness preservation (`leave_pairwise_disjoint`, `leave_disjoint_invariance`).
5. **Counterexamples**: failure of the strict `<` Euclidean distance test for tangent closed
   balls (`freezeIndicator_strict_lt_counterexample`), loss of disjointness under naive updates
   (`naive_update_not_disjoint_counterexample`), and non-inferability of freezing solely from
   candidate overlaps (`cand_disjoint_not_implies_not_frozen`).

## Main declarations

- `Papers.arxiv_2605_10738.freezeIndicator`,
  `Papers.arxiv_2605_10738.freezeIndicator_eq_one_iff`,
  `Papers.arxiv_2605_10738.freezeIndicator_eq_zero_iff`,
  `Papers.arxiv_2605_10738.freezeIndicator_eq_one_iff_dist`.
- `Papers.arxiv_2605_10738.fosUpdateSafeSet`,
  `Papers.arxiv_2605_10738.fosRolloutSafeSets`,
  `Papers.arxiv_2605_10738.fosUpdate_disjoint`,
  `Papers.arxiv_2605_10738.disjoint_invariance`.
- `Papers.arxiv_2605_10738.recRadius`, `Papers.arxiv_2605_10738.recBall`,
  `Papers.arxiv_2605_10738.outer_approx_frozen`.
- `Papers.arxiv_2605_10738.pnpRepSafeSet`,
  `Papers.arxiv_2605_10738.IsFeasibleJoinInit`,
  `Papers.arxiv_2605_10738.join_pairwise_disjoint`,
  `Papers.arxiv_2605_10738.leave_pairwise_disjoint`.

## Source correspondence

`autosam.tex`:
- Section 5: `freezeIndicator`,
  `freezeIndicator_eq_one_iff_dist`, `fosUpdateSafeSet`, `fosRolloutSafeSets`,
  `naive_update_not_disjoint_counterexample`.
- Section 5.1: `recRadius`, `recBall`, `outer_approx_frozen`, `pnpRepSafeSet`,
  `IsFeasibleJoinInit`, `join_pairwise_disjoint`, `leave_pairwise_disjoint`.
- Section 6:
  `disjoint_invariance`, `join_disjoint_invariance`, `leave_disjoint_invariance`.

## Formalization Notes

1. In Section 5 (Eq. (18), lines 721-731), the paper states that the closed-ball intersection
   freeze condition is equivalent to the strict inequality distance tests
   $\|\tilde{c}_i - \tilde{c}_j\| < \tilde{R}_i + \tilde{R}_j$ or
   $\|\tilde{c}_i - c_j\| < \tilde{R}_i + R_j$. For closed balls, non-disjointness holds iff
   the non-strict inequality $\le$ holds (`freezeIndicator_eq_one_iff_dist`); the strict test
   fails when two tangent closed balls touch at distance $\tilde{R}_i + \tilde{R}_j$
   (`freezeIndicator_strict_lt_counterexample`).
2. In Section 5.1 (lines 803-809 and Algorithm 2 Step 1, lines 908-920), it is claimed that
   if no pairwise overlap occurs among the state-induced candidates $\{\Gamma_j(x_j(t))\}$, then
   no freeze occurred and the active safe sets are given by $\Gamma_j(x_j(t))$. An agent can
   freeze due to overlapping another agent's previously active safe set $S_k^\ast(t^-)$ even
   when the new candidates $\{\Gamma_j(x_j(t))\}$ are pairwise disjoint
   (`cand_disjoint_not_implies_not_frozen`). Assumption 6 and Corollary 1 use the actual freeze
   indicator directly, avoiding this inference issue.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2605_10738

/-! ## 1. Freeze Indicator and FoS Safe-Set Update -/

section FosUpdate

/-- Freeze indicator $\chi_i \in \{0, 1\}$ for agent `i` over active set `I`: equals `1` if and
only if candidate safe set `S_tilde i` is not disjoint from `S_tilde j` or `S_cur j` for some
other active agent `j ∈ I` (`j ≠ i`), and `0` otherwise. -/
noncomputable def freezeIndicator {ι : Type*} {np : ℕ} (I : Finset ι)
    (S_tilde S_cur : ι → SafeBall np) (i : ι) : ℕ :=
  @ite ℕ
    (∃ j ∈ I, j ≠ i ∧
      (¬ Disjoint (S_tilde i).set (S_tilde j).set ∨
        ¬ Disjoint (S_tilde i).set (S_cur j).set))
    (Classical.propDecidable _) 1 0

/-- Definitional formula for `freezeIndicator`. -/
theorem freezeIndicator_def {ι : Type*} {np : ℕ} (I : Finset ι)
    (S_tilde S_cur : ι → SafeBall np) (i : ι) :
    freezeIndicator I S_tilde S_cur i =
      @ite ℕ
        (∃ j ∈ I, j ≠ i ∧
          (¬ Disjoint (S_tilde i).set (S_tilde j).set ∨
            ¬ Disjoint (S_tilde i).set (S_cur j).set))
        (Classical.propDecidable _) 1 0 := rfl

/-- The freeze indicator only takes values `0` or `1`. -/
theorem freezeIndicator_zero_or_one {ι : Type*} {np : ℕ} (I : Finset ι)
    (S_tilde S_cur : ι → SafeBall np) (i : ι) :
    freezeIndicator I S_tilde S_cur i = 0 ∨ freezeIndicator I S_tilde S_cur i = 1 := by
  classical
  dsimp only [freezeIndicator]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The freeze indicator is bounded above by `1`. -/
theorem freezeIndicator_le_one {ι : Type*} {np : ℕ} (I : Finset ι)
    (S_tilde S_cur : ι → SafeBall np) (i : ι) :
    freezeIndicator I S_tilde S_cur i ≤ 1 := by
  rcases freezeIndicator_zero_or_one I S_tilde S_cur i with h0 | h1
  · omega
  · omega

/-- Characterization of `freezeIndicator ... = 1` in terms of candidate/active safe-set
non-disjointness with another agent in `I`. -/
@[simp, grind =]
theorem freezeIndicator_eq_one_iff {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι} :
    freezeIndicator I S_tilde S_cur i = 1 ↔
      ∃ j ∈ I, j ≠ i ∧
        (¬ Disjoint (S_tilde i).set (S_tilde j).set ∨
          ¬ Disjoint (S_tilde i).set (S_cur j).set) := by
  classical
  dsimp only [freezeIndicator]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hc ↦ absurd hc h⟩

/-- Characterization of `freezeIndicator ... = 0` in terms of pairwise disjointness of `S_tilde i`
from both `S_tilde j` and `S_cur j` for all `j ∈ I` with `j ≠ i`. -/
@[simp, grind =]
theorem freezeIndicator_eq_zero_iff {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι} :
    freezeIndicator I S_tilde S_cur i = 0 ↔
      ∀ j ∈ I, j ≠ i →
        Disjoint (S_tilde i).set (S_tilde j).set ∧
          Disjoint (S_tilde i).set (S_cur j).set := by
  classical
  dsimp only [freezeIndicator]
  split_ifs with h
  · constructor
    · intro h0
      exact absurd h0 (by decide)
    · intro hall
      rcases h with ⟨j, hjI, hne, hor⟩
      have hpair := hall j hjI hne
      rcases hor with hc | hc
      · exact absurd hpair.1 hc
      · exact absurd hpair.2 hc
  · constructor
    · intro _ j hjI hne
      by_contra hnot
      apply h
      refine ⟨j, hjI, hne, ?_⟩
      tauto
    · intro _
      rfl

/-- Equivalence between `freezeIndicator ... ≠ 1` and `freezeIndicator ... = 0`. -/
theorem freezeIndicator_ne_one_iff {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι} :
    freezeIndicator I S_tilde S_cur i ≠ 1 ↔ freezeIndicator I S_tilde S_cur i = 0 := by
  rcases freezeIndicator_zero_or_one I S_tilde S_cur i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Equivalence between `freezeIndicator ... ≠ 0` and `freezeIndicator ... = 1`. -/
theorem freezeIndicator_ne_zero_iff {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι} :
    freezeIndicator I S_tilde S_cur i ≠ 0 ↔ freezeIndicator I S_tilde S_cur i = 1 := by
  rcases freezeIndicator_zero_or_one I S_tilde S_cur i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact repaired Euclidean-distance characterization of `freezeIndicator ... = 1` for
nonnegative-radius safe balls, using non-strict inequalities `≤`. -/
theorem freezeIndicator_eq_one_iff_dist {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι}
    (hi : 0 ≤ (S_tilde i).radius)
    (htilde : ∀ j ∈ I, 0 ≤ (S_tilde j).radius)
    (hcur : ∀ j ∈ I, 0 ≤ (S_cur j).radius) :
    freezeIndicator I S_tilde S_cur i = 1 ↔
      ∃ j ∈ I, j ≠ i ∧
        (dist (S_tilde i).center (S_tilde j).center ≤
            (S_tilde i).radius + (S_tilde j).radius ∨
          dist (S_tilde i).center (S_cur j).center ≤
            (S_tilde i).radius + (S_cur j).radius) := by
  rw [freezeIndicator_eq_one_iff]
  constructor
  · rintro ⟨j, hjI, hne, hc | hc⟩
    · refine ⟨j, hjI, hne, Or.inl ?_⟩
      exact (not_disjoint_safeBall_iff hi (htilde j hjI)).mp hc
    · refine ⟨j, hjI, hne, Or.inr ?_⟩
      exact (not_disjoint_safeBall_iff hi (hcur j hjI)).mp hc
  · rintro ⟨j, hjI, hne, hc | hc⟩
    · refine ⟨j, hjI, hne, Or.inl ?_⟩
      exact (not_disjoint_safeBall_iff hi (htilde j hjI)).mpr hc
    · refine ⟨j, hjI, hne, Or.inr ?_⟩
      exact (not_disjoint_safeBall_iff hi (hcur j hjI)).mpr hc

/-- Exact Euclidean-distance characterization of `freezeIndicator ... = 0` for nonnegative-radius
safe balls: strict separation `R_i + R_j < dist` from all candidate and active sets of `j ≠ i`. -/
theorem freezeIndicator_eq_zero_iff_dist {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι}
    (hi : 0 ≤ (S_tilde i).radius)
    (htilde : ∀ j ∈ I, 0 ≤ (S_tilde j).radius)
    (hcur : ∀ j ∈ I, 0 ≤ (S_cur j).radius) :
    freezeIndicator I S_tilde S_cur i = 0 ↔
      ∀ j ∈ I, j ≠ i →
        (S_tilde i).radius + (S_tilde j).radius <
            dist (S_tilde i).center (S_tilde j).center ∧
          (S_tilde i).radius + (S_cur j).radius <
            dist (S_tilde i).center (S_cur j).center := by
  rw [freezeIndicator_eq_zero_iff]
  constructor
  · intro h j hjI hne
    have hpair := h j hjI hne
    exact ⟨(safeBall_disjoint_iff hi (htilde j hjI)).mp hpair.1,
      (safeBall_disjoint_iff hi (hcur j hjI)).mp hpair.2⟩
  · intro h j hjI hne
    have hpair := h j hjI hne
    exact ⟨(safeBall_disjoint_iff hi (htilde j hjI)).mpr hpair.1,
      (safeBall_disjoint_iff hi (hcur j hjI)).mpr hpair.2⟩

/-- Whenever two distinct active agents have overlapping candidate safe sets, the freeze
indicator equals `1` for both agents. -/
theorem freezeIndicator_eq_one_of_not_disjoint_cand {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i j : ι}
    (hjI : j ∈ I) (hne : j ≠ i) (hnd : ¬ Disjoint (S_tilde i).set (S_tilde j).set) :
    freezeIndicator I S_tilde S_cur i = 1 :=
  freezeIndicator_eq_one_iff.mpr ⟨j, hjI, hne, Or.inl hnd⟩

/-- Freeze-or-Shift (`FoS`) update rule for the active local safe set of agent `i`: freeze at
`S_cur i` when `freezeIndicator ... = 1`, and shift to `S_tilde i` when
`freezeIndicator ... = 0`. -/
noncomputable def fosUpdateSafeSet {ι : Type*} {np : ℕ} (I : Finset ι)
    (S_tilde S_cur : ι → SafeBall np) (i : ι) : SafeBall np :=
  if freezeIndicator I S_tilde S_cur i = 1 then S_cur i else S_tilde i

/-- Definitional formula for `fosUpdateSafeSet`. -/
theorem fosUpdateSafeSet_def {ι : Type*} {np : ℕ} (I : Finset ι)
    (S_tilde S_cur : ι → SafeBall np) (i : ι) :
    fosUpdateSafeSet I S_tilde S_cur i =
      if freezeIndicator I S_tilde S_cur i = 1 then S_cur i else S_tilde i := rfl

/-- When the freeze indicator is `1`, `fosUpdateSafeSet` freezes to `S_cur i`. -/
theorem fosUpdateSafeSet_of_one {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι}
    (h1 : freezeIndicator I S_tilde S_cur i = 1) :
    fosUpdateSafeSet I S_tilde S_cur i = S_cur i := by
  rw [fosUpdateSafeSet_def, ite_eq_left_iff]
  intro hne
  exact absurd h1 hne

/-- When the freeze indicator is `0`, `fosUpdateSafeSet` shifts to `S_tilde i`. -/
theorem fosUpdateSafeSet_of_zero {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι}
    (h0 : freezeIndicator I S_tilde S_cur i = 0) :
    fosUpdateSafeSet I S_tilde S_cur i = S_tilde i := by
  rw [fosUpdateSafeSet_def, ite_eq_right_iff]
  intro h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- Nonnegativity of safe-set radii is preserved by `fosUpdateSafeSet`. -/
theorem fosUpdateSafeSet_radius_nonneg {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι}
    (hcur : 0 ≤ (S_cur i).radius) (htilde : 0 ≤ (S_tilde i).radius) :
    0 ≤ (fosUpdateSafeSet I S_tilde S_cur i).radius := by
  rcases freezeIndicator_zero_or_one I S_tilde S_cur i with h0 | h1
  · rw [fosUpdateSafeSet_of_zero h0]; exact htilde
  · rw [fosUpdateSafeSet_of_one h1]; exact hcur

/-- Radius upper bounds are preserved by `fosUpdateSafeSet`. -/
theorem fosUpdateSafeSet_radius_le {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np} {i : ι} {Rmax : ℝ}
    (hcur : (S_cur i).radius ≤ Rmax) (htilde : (S_tilde i).radius ≤ Rmax) :
    (fosUpdateSafeSet I S_tilde S_cur i).radius ≤ Rmax := by
  rcases freezeIndicator_zero_or_one I S_tilde S_cur i with h0 | h1
  · rw [fosUpdateSafeSet_of_zero h0]; exact htilde
  · rw [fosUpdateSafeSet_of_one h1]; exact hcur

end FosUpdate

/-! ## 2. Closed-Loop FoS Rollout and Disjointness Invariance -/

section DisjointInvariance

/-- Closed-loop recursive evolution of the active local safe sets under the `FoS` update rule,
starting from `S0` at `t = 0` and updating at each step `t + 1` using candidate safe sets
`S_tilde (t + 1)`. -/
noncomputable def fosRolloutSafeSets {ι : Type*} {np : ℕ} (I : Finset ι)
    (S0 : ι → SafeBall np) (S_tilde : ℕ → ι → SafeBall np) : ℕ → ι → SafeBall np
  | 0 => S0
  | t + 1 => fun i ↦
      fosUpdateSafeSet I (S_tilde (t + 1)) (fosRolloutSafeSets I S0 S_tilde t) i

/-- Initial value of `fosRolloutSafeSets` at `t = 0`. -/
@[simp, grind =]
theorem fosRolloutSafeSets_zero {ι : Type*} {np : ℕ} (I : Finset ι)
    (S0 : ι → SafeBall np) (S_tilde : ℕ → ι → SafeBall np) :
    fosRolloutSafeSets I S0 S_tilde 0 = S0 := rfl

/-- Recursive step of `fosRolloutSafeSets` at `t + 1`. -/
@[simp, grind =]
theorem fosRolloutSafeSets_succ {ι : Type*} {np : ℕ} (I : Finset ι)
    (S0 : ι → SafeBall np) (S_tilde : ℕ → ι → SafeBall np) (t : ℕ) :
    fosRolloutSafeSets I S0 S_tilde (t + 1) =
      fun i ↦ fosUpdateSafeSet I (S_tilde (t + 1)) (fosRolloutSafeSets I S0 S_tilde t) i := rfl

/-- Pointwise evaluation of `fosRolloutSafeSets` at `t + 1`. -/
theorem fosRolloutSafeSets_succ_apply {ι : Type*} {np : ℕ} (I : Finset ι)
    (S0 : ι → SafeBall np) (S_tilde : ℕ → ι → SafeBall np) (t : ℕ) (i : ι) :
    fosRolloutSafeSets I S0 S_tilde (t + 1) i =
      fosUpdateSafeSet I (S_tilde (t + 1)) (fosRolloutSafeSets I S0 S_tilde t) i := rfl

/-- Nonnegativity of safe-set radii along the entire `FoS` rollout. -/
theorem fosRolloutSafeSets_radius_nonneg {ι : Type*} {np : ℕ} {I : Finset ι}
    {S0 : ι → SafeBall np} {S_tilde : ℕ → ι → SafeBall np} {i : ι}
    (h0 : 0 ≤ (S0 i).radius) (htilde : ∀ t : ℕ, 0 ≤ (S_tilde (t + 1) i).radius)
    (t : ℕ) :
    0 ≤ (fosRolloutSafeSets I S0 S_tilde t i).radius := by
  induction t with
  | zero => exact h0
  | succ t ih => exact fosUpdateSafeSet_radius_nonneg ih (htilde t)

/-- Radius upper bounds are preserved along the entire `FoS` rollout. -/
theorem fosRolloutSafeSets_radius_le {ι : Type*} {np : ℕ} {I : Finset ι}
    {S0 : ι → SafeBall np} {S_tilde : ℕ → ι → SafeBall np} {i : ι} {Rmax : ℝ}
    (h0 : (S0 i).radius ≤ Rmax) (htilde : ∀ t : ℕ, (S_tilde (t + 1) i).radius ≤ Rmax)
    (t : ℕ) :
    (fosRolloutSafeSets I S0 S_tilde t i).radius ≤ Rmax := by
  induction t with
  | zero => exact h0
  | succ t ih => exact fosUpdateSafeSet_radius_le ih (htilde t)

/-- One-step preservation of pairwise disjointness by `fosUpdateSafeSet`. -/
theorem fosUpdate_disjoint {ι : Type*} {np : ℕ} {I : Finset ι}
    {S_tilde S_cur : ι → SafeBall np}
    (hcur : IsPairwiseDisjointSafeSets I S_cur) :
    IsPairwiseDisjointSafeSets I (fosUpdateSafeSet I S_tilde S_cur) := by
  intro i hiI j hjI hne
  rcases freezeIndicator_zero_or_one I S_tilde S_cur i with hi0 | hi1 <;>
    rcases freezeIndicator_zero_or_one I S_tilde S_cur j with hj0 | hj1
  · rw [fosUpdateSafeSet_of_zero hi0, fosUpdateSafeSet_of_zero hj0]
    exact ((freezeIndicator_eq_zero_iff.mp hi0) j hjI hne.symm).1
  · rw [fosUpdateSafeSet_of_zero hi0, fosUpdateSafeSet_of_one hj1]
    exact ((freezeIndicator_eq_zero_iff.mp hi0) j hjI hne.symm).2
  · rw [fosUpdateSafeSet_of_one hi1, fosUpdateSafeSet_of_zero hj0]
    exact ((freezeIndicator_eq_zero_iff.mp hj0) i hiI hne).2.symm
  · rw [fosUpdateSafeSet_of_one hi1, fosUpdateSafeSet_of_one hj1]
    exact hcur i hiI j hjI hne

/-- Pairwise disjointness invariance along the closed-loop `FoS` rollout: if the initial active
safe sets are pairwise disjoint on `I`, then they remain pairwise disjoint for all `t : ℕ`. -/
theorem disjoint_invariance {ι : Type*} {np : ℕ} {I : Finset ι}
    {S0 : ι → SafeBall np} (S_tilde : ℕ → ι → SafeBall np)
    (h0 : IsPairwiseDisjointSafeSets I S0) :
    ∀ t : ℕ, IsPairwiseDisjointSafeSets I (fosRolloutSafeSets I S0 S_tilde t)
  | 0 => h0
  | t + 1 => fosUpdate_disjoint (disjoint_invariance S_tilde h0 t)

/-- Specialization of `disjoint_invariance` under the full initial feasibility assumption. -/
theorem disjoint_invariance_of_isInitiallyFeasible {ι : Type*} {np : ℕ} {I : Finset ι}
    {agents : ι → AgentCfg np}
    {X : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).stateDim))}
    {U : ∀ i, Set (EuclideanSpace ℝ (Fin (agents i).inputDim))}
    {x0 : ∀ i, EuclideanSpace ℝ (Fin (agents i).stateDim)}
    {S0 : ι → SafeBall np} {Jhat0 : ι → ℝ} (S_tilde : ℕ → ι → SafeBall np)
    (hinit : IsInitiallyFeasible I agents X U x0 S0 Jhat0) :
    ∀ t : ℕ, IsPairwiseDisjointSafeSets I (fosRolloutSafeSets I S0 S_tilde t) :=
  disjoint_invariance S_tilde hinit.2

end DisjointInvariance

/-! ## 3. History-Free Reconstruction Ball and Frozen-Set Outer Approximation -/

section FrozenOverapprox

/-- Radius $R_j^{\mathrm{rec}} = 2 R_{j,\max} - r_j$ of the history-free reconstruction ball. -/
def recRadius (r Rmax : ℝ) : ℝ :=
  2 * Rmax - r

/-- Definitional formula for `recRadius`. -/
theorem recRadius_def (r Rmax : ℝ) : recRadius r Rmax = 2 * Rmax - r := rfl

/-- Nonnegativity of `recRadius` whenever `r ≤ 2 * Rmax`. -/
theorem recRadius_nonneg {r Rmax : ℝ} (hle : r ≤ 2 * Rmax) : 0 ≤ recRadius r Rmax := by
  rw [recRadius_def]
  linarith

/-- History-free reconstruction ball $S_j^{\mathrm{rec}}(t) = \mathbb{B}(p_j(t),
2 R_{j,\max} - r_j)$ used to overapproximate possibly frozen active safe sets. -/
def recBall {np : ℕ} (p : EuclideanSpace ℝ (Fin np)) (r Rmax : ℝ) : SafeBall np :=
  ⟨p, recRadius r Rmax⟩

/-- Definitional formula for `recBall`. -/
theorem recBall_def {np : ℕ} (p : EuclideanSpace ℝ (Fin np)) (r Rmax : ℝ) :
    recBall p r Rmax = ⟨p, recRadius r Rmax⟩ := rfl

/-- Center of `recBall`. -/
@[simp, grind =]
theorem recBall_center {np : ℕ} (p : EuclideanSpace ℝ (Fin np)) (r Rmax : ℝ) :
    (recBall p r Rmax).center = p := rfl

/-- Radius of `recBall`. -/
@[simp, grind =]
theorem recBall_radius {np : ℕ} (p : EuclideanSpace ℝ (Fin np)) (r Rmax : ℝ) :
    (recBall p r Rmax).radius = 2 * Rmax - r := rfl

/-- Closed-ball set represented by `recBall`. -/
@[simp, grind =]
theorem recBall_set {np : ℕ} (p : EuclideanSpace ℝ (Fin np)) (r Rmax : ℝ) :
    (recBall p r Rmax).set = Metric.closedBall p (2 * Rmax - r) := rfl

/-- Outer approximation of a possibly frozen active safe set: if `dist p S.center ≤ S.radius - r`
and `S.radius ≤ Rmax`, then `S.set` is contained in `(recBall p r Rmax).set`. -/
theorem outer_approx_frozen {np : ℕ} {p : EuclideanSpace ℝ (Fin np)} {S : SafeBall np}
    {r Rmax : ℝ} (hdist : dist p S.center ≤ S.radius - r) (hmax : S.radius ≤ Rmax) :
    S.set ⊆ (recBall p r Rmax).set := by
  intro q hq
  rw [mem_safeBall_set_iff] at hq
  rw [recBall_set, Metric.mem_closedBall]
  have htri : dist q p ≤ dist q S.center + dist S.center p := dist_triangle q S.center p
  rw [dist_comm S.center p] at htri
  linarith

/-- Outer approximation of a frozen active safe set derived directly from body-ball containment
`(bodyBall r p).set ⊆ S.set` in nontrivial position space `np ≥ 1` with `0 ≤ r`. -/
theorem outer_approx_frozen_of_bodyBall_subset {np : ℕ} [NeZero np]
    {p : EuclideanSpace ℝ (Fin np)} {S : SafeBall np} {r Rmax : ℝ}
    (hr : 0 ≤ r) (hbody : (bodyBall r p).set ⊆ S.set) (hmax : S.radius ≤ Rmax) :
    S.set ⊆ (recBall p r Rmax).set :=
  outer_approx_frozen ((bodyBall_subset_safeBall_iff hr).mp hbody) hmax

/-- Outer approximation of a frozen active safe set derived directly from feasibility of a
contingency plan at state `x`. -/
theorem outer_approx_frozen_of_feasibleContPlan {np : ℕ} {A : AgentCfg np}
    {X : Set (EuclideanSpace ℝ (Fin A.stateDim))}
    {U : Set (EuclideanSpace ℝ (Fin A.inputDim))}
    {x : EuclideanSpace ℝ (Fin A.stateDim)} {S : SafeBall np} {c : ContPlan A} {Rmax : ℝ}
    (hc : IsFeasibleContPlan A X U x S c) (hmax : S.radius ≤ Rmax) :
    S.set ⊆ (recBall (A.pos x) A.bodyRadius Rmax).set := by
  have hdist : dist (A.pos x) S.center ≤ S.radius - A.bodyRadius := by
    rw [← hc.1]
    exact hc.2.2.2.2.2.2.2.1 0
  exact outer_approx_frozen hdist hmax

end FrozenOverapprox

/-! ## 4. Plug-and-Play Safe-Set Representations, Join, and Leave Preservation -/

section PlugAndPlay

/-- Safe-set representation $\hat S_j(t_{\mathrm{join}})$ of an active agent `j` seen by a
joining agent: the exact active safe set `S_cur j` when `chi j = 0`, and the history-free
reconstruction ball `recBall (p_cur j) (r_bound j) (Rmax j)` when `chi j ≠ 0`. -/
def pnpRepSafeSet {ι : Type*} {np : ℕ} (chi : ι → ℕ) (S_cur : ι → SafeBall np)
    (p_cur : ι → EuclideanSpace ℝ (Fin np)) (r_bound Rmax : ι → ℝ) (j : ι) : SafeBall np :=
  if chi j = 0 then S_cur j else recBall (p_cur j) (r_bound j) (Rmax j)

/-- Definitional formula for `pnpRepSafeSet`. -/
theorem pnpRepSafeSet_def {ι : Type*} {np : ℕ} (chi : ι → ℕ) (S_cur : ι → SafeBall np)
    (p_cur : ι → EuclideanSpace ℝ (Fin np)) (r_bound Rmax : ι → ℝ) (j : ι) :
    pnpRepSafeSet chi S_cur p_cur r_bound Rmax j =
      if chi j = 0 then S_cur j else recBall (p_cur j) (r_bound j) (Rmax j) := rfl

/-- When `chi j = 0`, `pnpRepSafeSet` reduces to `S_cur j`. -/
theorem pnpRepSafeSet_of_zero {ι : Type*} {np : ℕ} {chi : ι → ℕ} {S_cur : ι → SafeBall np}
    {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ} {j : ι}
    (h0 : chi j = 0) :
    pnpRepSafeSet chi S_cur p_cur r_bound Rmax j = S_cur j := by
  rw [pnpRepSafeSet_def, ite_eq_left_iff]
  intro hne
  exact absurd h0 hne

/-- When `chi j ≠ 0`, `pnpRepSafeSet` reduces to `recBall (p_cur j) (r_bound j) (Rmax j)`. -/
theorem pnpRepSafeSet_of_ne_zero {ι : Type*} {np : ℕ} {chi : ι → ℕ} {S_cur : ι → SafeBall np}
    {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ} {j : ι}
    (hne : chi j ≠ 0) :
    pnpRepSafeSet chi S_cur p_cur r_bound Rmax j =
      recBall (p_cur j) (r_bound j) (Rmax j) := by
  rw [pnpRepSafeSet_def, ite_eq_right_iff]
  intro h0
  exact absurd h0 hne

/-- When `chi j = 1`, `pnpRepSafeSet` reduces to `recBall (p_cur j) (r_bound j) (Rmax j)`. -/
theorem pnpRepSafeSet_of_one {ι : Type*} {np : ℕ} {chi : ι → ℕ} {S_cur : ι → SafeBall np}
    {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ} {j : ι}
    (h1 : chi j = 1) :
    pnpRepSafeSet chi S_cur p_cur r_bound Rmax j =
      recBall (p_cur j) (r_bound j) (Rmax j) :=
  pnpRepSafeSet_of_ne_zero (by omega)

/-- Under the frozen-set outer-approximation inclusion for agents with `chi j ≠ 0`, the true
active safe set `(S_cur j).set` is contained in `(pnpRepSafeSet ... j).set`. -/
theorem safeBall_subset_pnpRepSafeSet {ι : Type*} {np : ℕ} (chi : ι → ℕ)
    (S_cur : ι → SafeBall np) (p_cur : ι → EuclideanSpace ℝ (Fin np))
    (r_bound Rmax : ι → ℝ) {j : ι}
    (hfrozen : chi j ≠ 0 → (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set) :
    (S_cur j).set ⊆ (pnpRepSafeSet chi S_cur p_cur r_bound Rmax j).set := by
  by_cases h0 : chi j = 0
  · rw [pnpRepSafeSet_of_zero h0]
  · rw [pnpRepSafeSet_of_ne_zero h0]
    exact hfrozen h0

/-- Feasible join initialization condition: the joining agent's initial active safe set `S_new`
is disjoint from the safe-set representation `pnpRepSafeSet ... j` of every already active agent
`j ∈ I`. -/
def IsFeasibleJoinInit {ι : Type*} {np : ℕ} (I : Finset ι) (S_new : SafeBall np)
    (chi : ι → ℕ) (S_cur : ι → SafeBall np) (p_cur : ι → EuclideanSpace ℝ (Fin np))
    (r_bound Rmax : ι → ℝ) : Prop :=
  ∀ j ∈ I, Disjoint S_new.set (pnpRepSafeSet chi S_cur p_cur r_bound Rmax j).set

/-- Definitional characterization of `IsFeasibleJoinInit`. -/
theorem isFeasibleJoinInit_def {ι : Type*} {np : ℕ} (I : Finset ι) (S_new : SafeBall np)
    (chi : ι → ℕ) (S_cur : ι → SafeBall np) (p_cur : ι → EuclideanSpace ℝ (Fin np))
    (r_bound Rmax : ι → ℝ) :
    IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax =
      (∀ j ∈ I, Disjoint S_new.set (pnpRepSafeSet chi S_cur p_cur r_bound Rmax j).set) := rfl

/-- Equivalence characterization of `IsFeasibleJoinInit`. -/
@[simp, grind =]
theorem isFeasibleJoinInit_iff {ι : Type*} {np : ℕ} {I : Finset ι} {S_new : SafeBall np}
    {chi : ι → ℕ} {S_cur : ι → SafeBall np} {p_cur : ι → EuclideanSpace ℝ (Fin np)}
    {r_bound Rmax : ι → ℝ} :
    IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax ↔
      ∀ j ∈ I, Disjoint S_new.set (pnpRepSafeSet chi S_cur p_cur r_bound Rmax j).set := Iff.rfl

/-- General join preservation of pairwise disjointness for any updated safe-set map `S_next`
agreeing with `S_new` at `i_new ∉ I` and with `S_cur` on `I`. -/
theorem join_pairwise_disjoint_of_eq {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {i_new : ι} (hnot : i_new ∉ I)
    {S_cur S_next : ι → SafeBall np} {S_new : SafeBall np}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax)
    (hnew : S_next i_new = S_new) (hold : ∀ j ∈ I, S_next j = S_cur j) :
    IsPairwiseDisjointSafeSets (insert i_new I) S_next := by
  intro a ha b hb hne
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | haI <;> rcases hb with rfl | hbI
  · exact absurd rfl hne
  · rw [hnew, hold b hbI]
    exact (hjoin b hbI).mono_right (safeBall_subset_pnpRepSafeSet chi S_cur p_cur r_bound Rmax
      (hfrozen b hbI))
  · rw [hold a haI, hnew]
    exact ((hjoin a haI).mono_right (safeBall_subset_pnpRepSafeSet chi S_cur p_cur r_bound Rmax
      (hfrozen a haI))).symm
  · rw [hold a haI, hold b hbI]
    exact hcur a haI b hbI hne

/-- Pairwise disjointness is preserved when extending `S_cur` via `Function.update S_cur i_new
S_new` over `insert i_new I` under `IsFeasibleJoinInit` and frozen-set containment. -/
theorem join_pairwise_disjoint {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {i_new : ι} (hnot : i_new ∉ I)
    {S_cur : ι → SafeBall np} {S_new : SafeBall np}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax) :
    IsPairwiseDisjointSafeSets (insert i_new I) (Function.update S_cur i_new S_new) :=
  join_pairwise_disjoint_of_eq hnot hcur hfrozen hjoin (Function.update_self i_new S_new S_cur)
    (fun j hjI ↦ by
      have hne : j ≠ i_new := fun h ↦ hnot (h ▸ hjI)
      exact Function.update_of_ne hne S_new S_cur)

/-- Pairwise disjointness preservation for a join extension written as an explicit `if-then-else`
update. -/
theorem join_pairwise_disjoint_ite {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {i_new : ι} (hnot : i_new ∉ I)
    {S_cur : ι → SafeBall np} {S_new : SafeBall np}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax) :
    IsPairwiseDisjointSafeSets (insert i_new I) (fun k ↦ if k = i_new then S_new else S_cur k) :=
  join_pairwise_disjoint_of_eq hnot hcur hfrozen hjoin
    (by simp only [↓reduceIte])
    (fun j hjI ↦ by
      have hne : j ≠ i_new := fun h ↦ hnot (h ▸ hjI)
      simp only [hne, ↓reduceIte])

/-- Pairwise disjointness preservation on a `PnP` join derived directly from the center-distance
and radius upper bounds of frozen agents via `outer_approx_frozen`. -/
theorem join_pairwise_disjoint_of_bounds {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {i_new : ι} (hnot : i_new ∉ I)
    {S_cur : ι → SafeBall np} {S_new : SafeBall np}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (hcur : IsPairwiseDisjointSafeSets I S_cur)
    (hbounds : ∀ j ∈ I, chi j ≠ 0 →
      dist (p_cur j) (S_cur j).center ≤ (S_cur j).radius - r_bound j ∧
        (S_cur j).radius ≤ Rmax j)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax) :
    IsPairwiseDisjointSafeSets (insert i_new I) (Function.update S_cur i_new S_new) :=
  join_pairwise_disjoint hnot hcur
    (fun j hjI hnz ↦ outer_approx_frozen (hbounds j hjI hnz).1 (hbounds j hjI hnz).2) hjoin

/-- After a feasible `PnP` join event, `FoS` rollout preserves pairwise disjointness on the
augmented active set `insert i_new I` for all subsequent steps. -/
theorem join_disjoint_invariance {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {i_new : ι} (hnot : i_new ∉ I)
    {S_cur : ι → SafeBall np} {S_new : SafeBall np}
    {chi : ι → ℕ} {p_cur : ι → EuclideanSpace ℝ (Fin np)} {r_bound Rmax : ι → ℝ}
    (S_tilde : ℕ → ι → SafeBall np)
    (hcur : IsPairwiseDisjointSafeSets I S_cur)
    (hfrozen : ∀ j ∈ I, chi j ≠ 0 →
      (S_cur j).set ⊆ (recBall (p_cur j) (r_bound j) (Rmax j)).set)
    (hjoin : IsFeasibleJoinInit I S_new chi S_cur p_cur r_bound Rmax) :
    ∀ t : ℕ,
      IsPairwiseDisjointSafeSets (insert i_new I)
        (fosRolloutSafeSets (insert i_new I) (Function.update S_cur i_new S_new) S_tilde t) :=
  disjoint_invariance S_tilde (join_pairwise_disjoint hnot hcur hfrozen hjoin)

/-- Pairwise disjointness is monotone under taking subsets of the active index set. -/
theorem pairwiseDisjointSafeSets_mono {ι : Type*} {np : ℕ} {I J : Finset ι}
    {S : ι → SafeBall np} (hJI : J ⊆ I) (hI : IsPairwiseDisjointSafeSets I S) :
    IsPairwiseDisjointSafeSets J S :=
  fun i hi j hj hne ↦ hI i (hJI hi) j (hJI hj) hne

/-- Removing an agent `j` preserves pairwise disjointness of the active safe sets on
`I.erase j`. -/
theorem leave_pairwise_disjoint {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {S : ι → SafeBall np}
    (hcur : IsPairwiseDisjointSafeSets I S) (j : ι) :
    IsPairwiseDisjointSafeSets (I.erase j) S :=
  pairwiseDisjointSafeSets_mono (Finset.erase_subset j I) hcur

/-- After a `PnP` leave event, `FoS` rollout preserves pairwise disjointness on the reduced active
set `I.erase j` for all subsequent steps. -/
theorem leave_disjoint_invariance {ι : Type*} [DecidableEq ι] {np : ℕ}
    {I : Finset ι} {S_cur : ι → SafeBall np} (S_tilde : ℕ → ι → SafeBall np)
    (hcur : IsPairwiseDisjointSafeSets I S_cur) (j : ι) :
    ∀ t : ℕ,
      IsPairwiseDisjointSafeSets (I.erase j)
        (fosRolloutSafeSets (I.erase j) S_cur S_tilde t) :=
  disjoint_invariance S_tilde (leave_pairwise_disjoint hcur j)

end PlugAndPlay

/-! ## 5. Concrete Counterexamples and Sharpness Checks -/

section Counterexamples

private def pt1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ a)

private lemma dist_pt1 (a b : ℝ) : dist (pt1 a) (pt1 b) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
  simp [pt1, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma pair_disjoint {np : ℕ} (S : Fin 2 → SafeBall np)
    (h01 : Disjoint (S 0).set (S 1).set) :
    IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S := by
  intro i _ j _ hne
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact h01
  · exact h01.symm
  · exact absurd rfl hne

/-- Counterexample demonstrating that the strict inequality Euclidean-distance freeze test fails
when two closed candidate safe balls are tangent (`dist = R_i + R_j`). Here `S_cur` is pairwise
disjoint with positive radii, yet the strict `<` test misses the intersection between `S_tilde 0`
and `S_tilde 1`, whereas `freezeIndicator` evaluates to `1`. -/
theorem freezeIndicator_strict_lt_counterexample :
    ∃ (S_cur S_tilde : Fin 2 → SafeBall 1),
      IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S_cur ∧
      (∀ i : Fin 2, 0 < (S_cur i).radius ∧ 0 < (S_tilde i).radius) ∧
      ¬ (∃ j ∈ (Finset.univ : Finset (Fin 2)), j ≠ (0 : Fin 2) ∧
          (dist (S_tilde 0).center (S_tilde j).center <
              (S_tilde 0).radius + (S_tilde j).radius ∨
            dist (S_tilde 0).center (S_cur j).center <
              (S_tilde 0).radius + (S_cur j).radius)) ∧
      freezeIndicator (Finset.univ : Finset (Fin 2)) S_tilde S_cur 0 = 1 ∧
      ¬ Disjoint (S_tilde 0).set (S_tilde 1).set := by
  let S_cur : Fin 2 → SafeBall 1 := ![⟨pt1 (-3), 1⟩, ⟨pt1 3, 1⟩]
  let S_tilde : Fin 2 → SafeBall 1 := ![⟨pt1 0, 1⟩, ⟨pt1 2, 1⟩]
  refine ⟨S_cur, S_tilde, pair_disjoint S_cur ?_, ?_, ?_, ?_, ?_⟩
  · rw [safeBall_disjoint_iff (by norm_num [S_cur]) (by norm_num [S_cur])]
    simp only [S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num
  · rw [Fin.forall_fin_two]
    simp only [S_cur, S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [Fin.exists_fin_two]
    rintro (⟨_, hne, _⟩ | ⟨_, hne, hlt | hlt⟩)
    · exact absurd rfl hne
    · simp only [S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1] at hlt
      norm_num at hlt
    · simp only [S_tilde, S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1] at hlt
      norm_num at hlt
  · refine freezeIndicator_eq_one_of_not_disjoint_cand (Finset.mem_univ 1) (by decide) ?_
    rw [not_disjoint_safeBall_iff (by norm_num [S_tilde]) (by norm_num [S_tilde])]
    simp only [S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num
  · rw [not_disjoint_safeBall_iff (by norm_num [S_tilde]) (by norm_num [S_tilde])]
    simp only [S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num

/-- Two-agent counterexample demonstrating that a naive update `S_tilde` can destroy pairwise
disjointness even when `S_cur` is pairwise disjoint with positive radii, while `fosUpdateSafeSet`
preserves pairwise disjointness. -/
theorem naive_update_not_disjoint_counterexample :
    ∃ (S_cur S_tilde : Fin 2 → SafeBall 1),
      IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S_cur ∧
      (∀ i : Fin 2, 0 < (S_cur i).radius ∧ 0 < (S_tilde i).radius) ∧
      ¬ IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S_tilde ∧
      IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2))
        (fosUpdateSafeSet (Finset.univ : Finset (Fin 2)) S_tilde S_cur) := by
  let S_cur : Fin 2 → SafeBall 1 := ![⟨pt1 (-2), 1⟩, ⟨pt1 2, 1⟩]
  let S_tilde : Fin 2 → SafeBall 1 := ![⟨pt1 0, 1⟩, ⟨pt1 1, 1⟩]
  have hcur : IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S_cur := by
    refine pair_disjoint S_cur ?_
    rw [safeBall_disjoint_iff (by norm_num [S_cur]) (by norm_num [S_cur])]
    simp only [S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num
  refine ⟨S_cur, S_tilde, hcur, ?_, ?_, fosUpdate_disjoint hcur⟩
  · rw [Fin.forall_fin_two]
    simp only [S_cur, S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro hdisj
    have h01 := hdisj 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) (by decide)
    rw [safeBall_disjoint_iff (by norm_num [S_tilde]) (by norm_num [S_tilde])] at h01
    simp only [S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1] at h01
    norm_num at h01

/-- Two-agent counterexample demonstrating that pairwise disjointness of the candidate safe sets
`S_tilde` (even together with body-ball containment in both `S_cur` and `S_tilde`) does not imply
that no agent froze: agent `1` freezes because `S_tilde 1` overlaps `S_cur 0`, so its updated
active safe set is not contained in `S_tilde 1`. -/
theorem cand_disjoint_not_implies_not_frozen :
    ∃ (S_cur S_tilde : Fin 2 → SafeBall 1) (p_next : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S_cur ∧
      IsPairwiseDisjointSafeSets (Finset.univ : Finset (Fin 2)) S_tilde ∧
      (∀ i : Fin 2,
        (bodyBall (1 / 10) (p_next i)).set ⊆ (S_cur i).set ∧
        (bodyBall (1 / 10) (p_next i)).set ⊆ (S_tilde i).set) ∧
      freezeIndicator (Finset.univ : Finset (Fin 2)) S_tilde S_cur 1 = 1 ∧
      ¬ (fosUpdateSafeSet (Finset.univ : Finset (Fin 2)) S_tilde S_cur 1).set ⊆
          (S_tilde 1).set := by
  let S_cur : Fin 2 → SafeBall 1 := ![⟨pt1 0, 1⟩, ⟨pt1 (5 / 2), 1⟩]
  let S_tilde : Fin 2 → SafeBall 1 := ![⟨pt1 (-4 / 5), 1⟩, ⟨pt1 (17 / 10), 1⟩]
  let p_next : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 (-4 / 5), pt1 (17 / 10)]
  have h1 : freezeIndicator (Finset.univ : Finset (Fin 2)) S_tilde S_cur 1 = 1 := by
    refine freezeIndicator_eq_one_iff.mpr ⟨0, Finset.mem_univ 0, by decide, Or.inr ?_⟩
    rw [not_disjoint_safeBall_iff (by norm_num [S_tilde]) (by norm_num [S_cur])]
    simp only [S_tilde, S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num
  refine ⟨S_cur, S_tilde, p_next, pair_disjoint S_cur ?_, pair_disjoint S_tilde ?_, ?_, h1, ?_⟩
  · rw [safeBall_disjoint_iff (by norm_num [S_cur]) (by norm_num [S_cur])]
    simp only [S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num
  · rw [safeBall_disjoint_iff (by norm_num [S_tilde]) (by norm_num [S_tilde])]
    simp only [S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
    norm_num
  · rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [bodyBall_subset_safeBall_iff (by norm_num)]
      simp only [p_next, S_cur, Matrix.cons_val_zero, dist_pt1]
      norm_num
    · rw [bodyBall_subset_safeBall_iff (by norm_num)]
      simp only [p_next, S_tilde, Matrix.cons_val_zero, dist_pt1]
      norm_num
    · rw [bodyBall_subset_safeBall_iff (by norm_num)]
      simp only [p_next, S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
      norm_num
    · rw [bodyBall_subset_safeBall_iff (by norm_num)]
      simp only [p_next, S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
      norm_num
  · rw [fosUpdateSafeSet_of_one h1]
    intro hsub
    have hmem : pt1 (7 / 2) ∈ (S_cur 1).set := by
      rw [mem_safeBall_set_iff]
      simp only [S_cur, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1]
      norm_num
    have hmem' := hsub hmem
    rw [mem_safeBall_set_iff] at hmem'
    simp only [S_tilde, Matrix.cons_val_zero, Matrix.cons_val_one, dist_pt1] at hmem'
    norm_num at hmem'

end Counterexamples

end Papers.arxiv_2605_10738
