module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Robbins, Connor Lawless, Madeleine
   Udell, Ellen Vitercik, "FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving",
   arXiv:2608.25220 (v1), https://arxiv.org/abs/2608.25220. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25220.TSPFormulations

/-!
# TSP Linear-Programming Relaxations and Invalid Cutting Planes

This module formalizes the linear-programming relaxations of the Dantzig-Fulkerson-Johnson (DFJ)
and Miller-Tucker-Zemlin (MTZ) traveling salesman problem formulations, proves under standard Lean
axioms that DFJ is strictly stronger than MTZ in its linear relaxation via a four-city fractional
assignment, and proves that three candidate TSP acceleration cuts are invalid cutting planes for
the MTZ formulation.

## Main declarations

- `Papers.«arxiv-2608.25220».dfjLPFeasible`, `Papers.«arxiv-2608.25220».mtzLPFeasible`,
  `Papers.«arxiv-2608.25220».dfjLPFeasible_of_feasible`,
  `Papers.«arxiv-2608.25220».mtzLPFeasible_of_feasible`,
  `Papers.«arxiv-2608.25220».exists_mtzLPFeasible_not_dfjLPFeasible`: LP-relaxation predicates,
  relaxation soundness, and strict fractional separation of DFJ over MTZ.
- `Papers.«arxiv-2608.25220».tspCutV1EC3`, `Papers.«arxiv-2608.25220».tspCutV2EC1`,
  `Papers.«arxiv-2608.25220».tspCutV2EC2`: candidate TSP cutting-plane families.
- `Papers.«arxiv-2608.25220».tspThreeInstance`, `Papers.«arxiv-2608.25220».tspThreeTourVars`,
  `Papers.«arxiv-2608.25220».mtzFeasible_tspThreeTourVars`,
  `Papers.«arxiv-2608.25220».tspTwoInstance`, `Papers.«arxiv-2608.25220».tspTwoTourVars`,
  `Papers.«arxiv-2608.25220».mtzFeasible_tspTwoTourVars`: feasible three-city and two-city MTZ
  tours.
- `Papers.«arxiv-2608.25220».not_admitsCut_tspCutV1EC3`,
  `Papers.«arxiv-2608.25220».not_admitsCut_tspCutV2EC1`,
  `Papers.«arxiv-2608.25220».not_admitsCut_tspCutV2EC2`: cutting-plane invalidity theorems.

## Source correspondence

- `sections/3_formulations.tex`, `formulations/tsp.tex` (`\label{eq:dfj}`, `\label{eq:mtz}`):
  `dfjLPFeasible`, `mtzLPFeasible`, `dfjLPFeasible_of_feasible`, `mtzLPFeasible_of_feasible`,
  `exists_mtzLPFeasible_not_dfjLPFeasible`.
- `sections/4_reformulations.tex` (`\label{fig:tsp}`): `tspThreeInstance`, `tspThreeTourVars`,
  `mtzFeasible_tspThreeTourVars`.
- `appendix/6_invalid_reformulations.tex`, `formulations/tsp_cuts.tex` (`\label{eq:tsp-v1-ec3}`,
  `\label{eq:tsp-v2-ec1}`, `\label{eq:tsp-v2-ec2}`), `proofs/tsp_v1_ec3_invalid.tex`
  (`\label{prop:tsp-v1-ec3}`), `proofs/tsp_v2_ec1_invalid.tex` (`\label{prop:tsp-v2-ec1}`),
  `proofs/tsp_v2_ec2_invalid.tex` (`\label{prop:tsp-v2-ec2}`): `tspCutV1EC3`, `tspCutV2EC1`,
  `tspCutV2EC2`, `not_admitsCut_tspCutV1EC3`, `not_admitsCut_tspCutV2EC1`,
  `not_admitsCut_tspCutV2EC2`.
-/

public section

namespace Papers.arxiv_2608_25220

private lemma sum_erase_eq_sum_univ {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (hi : f i = 0) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin n, f j := by
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  linarith

/-! ### Linear-programming relaxation strength of DFJ versus MTZ -/

/-- Linear-programming relaxation of `dfjFormulation`, replacing binary off-diagonal arc
constraints `x i j ∈ {0, 1}` with fractional box bounds `0 ≤ x i j ≤ 1`. -/
def dfjLPFeasible (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ) : Prop :=
  (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, x i j = 1) ∧
    (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, x i j = 1) ∧
    (∀ S : Finset (Fin p.n), 2 ≤ S.card → S.card ≤ p.n - 1 →
      ∑ i ∈ S, ∑ j ∈ S, x i j ≤ (S.card : ℝ) - 1) ∧
    (∀ i j : Fin p.n, i ≠ j → 0 ≤ x i j ∧ x i j ≤ 1) ∧
    (∀ i : Fin p.n, x i i = 0)

/-- Definitional unfolding of `dfjLPFeasible`. -/
lemma dfjLPFeasible_def (p : TSPInstance) (x : Fin p.n → Fin p.n → ℝ) :
    dfjLPFeasible p x =
      ((∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, x i j = 1) ∧
        (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, x i j = 1) ∧
        (∀ S : Finset (Fin p.n), 2 ≤ S.card → S.card ≤ p.n - 1 →
          ∑ i ∈ S, ∑ j ∈ S, x i j ≤ (S.card : ℝ) - 1) ∧
        (∀ i j : Fin p.n, i ≠ j → 0 ≤ x i j ∧ x i j ≤ 1) ∧
        (∀ i : Fin p.n, x i i = 0)) := by rfl

/-- Equivalence characterization of `dfjLPFeasible`. -/
@[simp, grind =]
lemma dfjLPFeasible_iff {p : TSPInstance} {x : Fin p.n → Fin p.n → ℝ} :
    dfjLPFeasible p x ↔
      (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, x i j = 1) ∧
        (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, x i j = 1) ∧
        (∀ S : Finset (Fin p.n), 2 ≤ S.card → S.card ≤ p.n - 1 →
          ∑ i ∈ S, ∑ j ∈ S, x i j ≤ (S.card : ℝ) - 1) ∧
        (∀ i j : Fin p.n, i ≠ j → 0 ≤ x i j ∧ x i j ≤ 1) ∧
        (∀ i : Fin p.n, x i i = 0) := by rfl

/-- Every integer-feasible DFJ assignment satisfies the DFJ linear-programming relaxation
`dfjLPFeasible`. -/
theorem dfjLPFeasible_of_feasible {p : TSPInstance} {x : Fin p.n → Fin p.n → ℝ}
    (hx : dfjFormulation.feasible p x) : dfjLPFeasible p x := by
  rw [dfjFormulation_feasible] at hx
  rcases hx with ⟨hout, hin, hsub, hbin, hdiag⟩
  refine ⟨hout, hin, hsub, fun i j hij ↦ ?_, hdiag⟩
  rcases hbin i j hij with h0 | h1 <;> constructor <;> linarith

/-- Linear-programming relaxation of `mtzFormulation`, replacing binary off-diagonal arc
constraints `v.x i j ∈ {0, 1}` with fractional box bounds `0 ≤ v.x i j ≤ 1`. -/
def mtzLPFeasible (p : TSPInstance) (v : MTZVars p) : Prop :=
  (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, v.x i j = 1) ∧
    (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, v.x i j = 1) ∧
    (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
      v.u i - v.u j + (p.n : ℝ) * v.x i j ≤ (p.n : ℝ) - 1) ∧
    v.u ⟨0, p.depot_lt⟩ = 1 ∧
    (∀ i : Fin p.n, i.val ≠ 0 → 2 ≤ v.u i ∧ v.u i ≤ (p.n : ℝ)) ∧
    (∀ i j : Fin p.n, i ≠ j → 0 ≤ v.x i j ∧ v.x i j ≤ 1) ∧
    (∀ i : Fin p.n, v.x i i = 0)

/-- Definitional unfolding of `mtzLPFeasible`. -/
lemma mtzLPFeasible_def (p : TSPInstance) (v : MTZVars p) :
    mtzLPFeasible p v =
      ((∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, v.x i j = 1) ∧
        (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, v.x i j = 1) ∧
        (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
          v.u i - v.u j + (p.n : ℝ) * v.x i j ≤ (p.n : ℝ) - 1) ∧
        v.u ⟨0, p.depot_lt⟩ = 1 ∧
        (∀ i : Fin p.n, i.val ≠ 0 → 2 ≤ v.u i ∧ v.u i ≤ (p.n : ℝ)) ∧
        (∀ i j : Fin p.n, i ≠ j → 0 ≤ v.x i j ∧ v.x i j ≤ 1) ∧
        (∀ i : Fin p.n, v.x i i = 0)) := by rfl

/-- Equivalence characterization of `mtzLPFeasible`. -/
@[simp, grind =]
lemma mtzLPFeasible_iff {p : TSPInstance} {v : MTZVars p} :
    mtzLPFeasible p v ↔
      (∀ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, v.x i j = 1) ∧
        (∀ j : Fin p.n, ∑ i ∈ Finset.univ.erase j, v.x i j = 1) ∧
        (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
          v.u i - v.u j + (p.n : ℝ) * v.x i j ≤ (p.n : ℝ) - 1) ∧
        v.u ⟨0, p.depot_lt⟩ = 1 ∧
        (∀ i : Fin p.n, i.val ≠ 0 → 2 ≤ v.u i ∧ v.u i ≤ (p.n : ℝ)) ∧
        (∀ i j : Fin p.n, i ≠ j → 0 ≤ v.x i j ∧ v.x i j ≤ 1) ∧
        (∀ i : Fin p.n, v.x i i = 0) := by rfl

/-- Every integer-feasible MTZ assignment satisfies the MTZ linear-programming relaxation
`mtzLPFeasible`. -/
theorem mtzLPFeasible_of_feasible {p : TSPInstance} {v : MTZVars p}
    (hv : mtzFormulation.feasible p v) : mtzLPFeasible p v := by
  rw [mtzFormulation_feasible] at hv
  rcases hv with ⟨hout, hin, hmtz, hdep, hbounds, hbin, hdiag⟩
  refine ⟨hout, hin, hmtz, hdep, hbounds, fun i j hij ↦ ?_, hdiag⟩
  rcases hbin i j hij with h0 | h1 <;> constructor <;> linarith

private abbrev lpSepInstance : TSPInstance := ⟨4, by decide, fun _ _ ↦ 0⟩

private noncomputable def lpSepVars : MTZVars lpSepInstance where
  x i j := match i.val, j.val with
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 3 / 4
    | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1 / 4
    | _, _ => 0
  u := ![1, 5 / 2, 5 / 2, 5 / 2]

/-- There exists a four-city TSP instance and fractional MTZ assignment `(x, u)` that is feasible
for the MTZ linear relaxation `mtzLPFeasible` while `x` violates the DFJ linear relaxation
`dfjLPFeasible` on the two-city subtour `{2, 3}`. -/
theorem exists_mtzLPFeasible_not_dfjLPFeasible :
    ∃ (p : TSPInstance) (v : MTZVars p), mtzLPFeasible p v ∧ ¬ dfjLPFeasible p v.x := by
  refine ⟨lpSepInstance, lpSepVars, ?_, ?_⟩
  · have hdiag : ∀ i : Fin lpSepInstance.n, lpSepVars.x i i = 0 := fun i ↦ by fin_cases i <;> rfl
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hi0 hj0 hij ↦ ?_, rfl,
      fun i hi0 ↦ ?_, fun i j _ ↦ ?_, hdiag⟩
    · rw [sum_erase_eq_sum_univ _ i (hdiag i)]
      fin_cases i <;> simp [Fin.sum_univ_four, lpSepVars] <;> norm_num
    · rw [sum_erase_eq_sum_univ (fun i ↦ lpSepVars.x i j) j (hdiag j)]
      fin_cases j <;> simp [Fin.sum_univ_four, lpSepVars] <;> norm_num
    · fin_cases i <;> fin_cases j <;>
        simp_all [lpSepInstance, lpSepVars] <;> norm_num
    · fin_cases i <;> simp_all [lpSepInstance, lpSepVars] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [lpSepVars] <;> norm_num
  · intro hdfj
    rw [dfjLPFeasible_iff] at hdfj
    rcases hdfj with ⟨_, _, hsub, _, _⟩
    let S : Finset (Fin 4) := {2, 3}
    have hne : (2 : Fin 4) ≠ 3 := by decide
    have hScard : S.card = 2 := Finset.card_pair hne
    have hbound := hsub S hScard.ge (by rw [hScard]; decide)
    rw [hScard] at hbound
    simp only [S, Finset.sum_pair hne] at hbound
    norm_num [lpSepVars] at hbound

/-! ### Candidate TSP acceleration cuts and invalidity proofs -/

/-- First candidate TSP acceleration cut for `mtzFormulation`, bounding non-depot triangle arcs
and position differences against `(n - 1) * (2 - x_{1i} - x_{ij})`. -/
def tspCutV1EC3 (p : TSPInstance) (v : MTZVars p) : Prop :=
  ∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
    v.x j ⟨0, p.depot_lt⟩ + v.x j i + (v.u j - v.u i - 1) ≤
      ((p.n : ℝ) - 1) * (2 - v.x ⟨0, p.depot_lt⟩ i - v.x i j)

/-- Definitional unfolding of `tspCutV1EC3`. -/
lemma tspCutV1EC3_def (p : TSPInstance) (v : MTZVars p) :
    tspCutV1EC3 p v =
      (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
        v.x j ⟨0, p.depot_lt⟩ + v.x j i + (v.u j - v.u i - 1) ≤
          ((p.n : ℝ) - 1) * (2 - v.x ⟨0, p.depot_lt⟩ i - v.x i j)) := by rfl

/-- Equivalence characterization of `tspCutV1EC3`. -/
@[simp, grind =]
lemma tspCutV1EC3_iff {p : TSPInstance} {v : MTZVars p} :
    tspCutV1EC3 p v ↔
      ∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
        v.x j ⟨0, p.depot_lt⟩ + v.x j i + (v.u j - v.u i - 1) ≤
          ((p.n : ℝ) - 1) * (2 - v.x ⟨0, p.depot_lt⟩ i - v.x i j) := by rfl

/-- Second candidate TSP acceleration cut for `mtzFormulation`, forbidding simultaneous traversal
of opposite arcs `(i, j)` and `(j, i)` for `i < j`. -/
def tspCutV2EC1 (p : TSPInstance) (v : MTZVars p) : Prop :=
  ∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1

/-- Definitional unfolding of `tspCutV2EC1`. -/
lemma tspCutV2EC1_def (p : TSPInstance) (v : MTZVars p) :
    tspCutV2EC1 p v = (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) := by rfl

/-- Equivalence characterization of `tspCutV2EC1`. -/
@[simp, grind =]
lemma tspCutV2EC1_iff {p : TSPInstance} {v : MTZVars p} :
    tspCutV2EC1 p v ↔ ∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1 := by rfl

/-- Third candidate TSP acceleration cut for `mtzFormulation`, bounding the six directed arcs on
every triangle `{0, i, j}` (`0 < i < j`) by `2`. -/
def tspCutV2EC2 (p : TSPInstance) (v : MTZVars p) : Prop :=
  ∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i < j →
    v.x ⟨0, p.depot_lt⟩ i + v.x i ⟨0, p.depot_lt⟩ +
      v.x ⟨0, p.depot_lt⟩ j + v.x j ⟨0, p.depot_lt⟩ +
      v.x i j + v.x j i ≤ 2

/-- Definitional unfolding of `tspCutV2EC2`. -/
lemma tspCutV2EC2_def (p : TSPInstance) (v : MTZVars p) :
    tspCutV2EC2 p v =
      (∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i < j →
        v.x ⟨0, p.depot_lt⟩ i + v.x i ⟨0, p.depot_lt⟩ +
          v.x ⟨0, p.depot_lt⟩ j + v.x j ⟨0, p.depot_lt⟩ +
          v.x i j + v.x j i ≤ 2) := by rfl

/-- Equivalence characterization of `tspCutV2EC2`. -/
@[simp, grind =]
lemma tspCutV2EC2_iff {p : TSPInstance} {v : MTZVars p} :
    tspCutV2EC2 p v ↔
      ∀ i j : Fin p.n, i.val ≠ 0 → j.val ≠ 0 → i < j →
        v.x ⟨0, p.depot_lt⟩ i + v.x i ⟨0, p.depot_lt⟩ +
          v.x ⟨0, p.depot_lt⟩ j + v.x j ⟨0, p.depot_lt⟩ +
          v.x i j + v.x j i ≤ 2 := by rfl

/-- Canonical three-city TSP instance with zero arc weights. -/
abbrev tspThreeInstance : TSPInstance := ⟨3, by decide, fun _ _ ↦ 0⟩

/-- Directed three-city tour `0 → 1 → 2 → 0` with MTZ positions `u = ![1, 2, 3]`. -/
def tspThreeTourVars : MTZVars tspThreeInstance where
  x i j := match i.val, j.val with
    | 0, 1 | 1, 2 | 2, 0 => 1
    | _, _ => 0
  u := ![1, 2, 3]

/-- The directed three-city tour `0 → 1 → 2 → 0` with `u = ![1, 2, 3]` is MTZ-feasible. -/
theorem mtzFeasible_tspThreeTourVars :
    mtzFormulation.feasible tspThreeInstance tspThreeTourVars := by
  rw [mtzFormulation_feasible]
  have hdiag : ∀ i : Fin tspThreeInstance.n, tspThreeTourVars.x i i = 0 :=
    fun i ↦ by fin_cases i <;> rfl
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hi0 hj0 hij ↦ ?_, rfl,
    fun i hi0 ↦ ?_, fun i j _ ↦ ?_, hdiag⟩
  · rw [sum_erase_eq_sum_univ _ i (hdiag i)]
    fin_cases i <;> simp [Fin.sum_univ_three, tspThreeTourVars]
  · rw [sum_erase_eq_sum_univ (fun i ↦ tspThreeTourVars.x i j) j (hdiag j)]
    fin_cases j <;> simp [Fin.sum_univ_three, tspThreeTourVars]
  · fin_cases i <;> fin_cases j <;>
      simp_all [tspThreeInstance, tspThreeTourVars] <;> norm_num
  · fin_cases i <;> simp_all [tspThreeInstance, tspThreeTourVars] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [tspThreeTourVars]

/-- Canonical two-city TSP instance with zero arc weights. -/
abbrev tspTwoInstance : TSPInstance := ⟨2, by decide, fun _ _ ↦ 0⟩

/-- Directed two-city tour `0 → 1 → 0` with MTZ positions `u = ![1, 2]`. -/
def tspTwoTourVars : MTZVars tspTwoInstance where
  x i j := match i.val, j.val with
    | 0, 1 | 1, 0 => 1
    | _, _ => 0
  u := ![1, 2]

/-- The directed two-city tour `0 → 1 → 0` with `u = ![1, 2]` is MTZ-feasible. -/
theorem mtzFeasible_tspTwoTourVars :
    mtzFormulation.feasible tspTwoInstance tspTwoTourVars := by
  rw [mtzFormulation_feasible]
  have hdiag : ∀ i : Fin tspTwoInstance.n, tspTwoTourVars.x i i = 0 :=
    fun i ↦ by fin_cases i <;> rfl
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hi0 hj0 hij ↦ ?_, rfl,
    fun i hi0 ↦ ?_, fun i j _ ↦ ?_, hdiag⟩
  · rw [sum_erase_eq_sum_univ _ i (hdiag i)]
    fin_cases i <;> simp [Fin.sum_univ_two, tspTwoTourVars]
  · rw [sum_erase_eq_sum_univ (fun i ↦ tspTwoTourVars.x i j) j (hdiag j)]
    fin_cases j <;> simp [Fin.sum_univ_two, tspTwoTourVars]
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp_all [tspTwoInstance, tspTwoTourVars]
  · fin_cases i <;> fin_cases j <;> simp [tspTwoTourVars]

/-- `tspCutV1EC3` is not a valid cutting plane for `mtzFormulation`: on the three-city tour
`0 → 1 → 2 → 0` at `(i, j) = (1, 2)`, the inequality reduces to `1 ≤ 0`. -/
theorem not_admitsCut_tspCutV1EC3 : ¬ mtzFormulation.AdmitsCut tspCutV1EC3 := by
  intro hcut
  have hcut' : tspCutV1EC3 tspThreeInstance tspThreeTourVars :=
    (MILPFormulation.admitsCut_iff.mp hcut)
      tspThreeInstance tspThreeTourVars mtzFeasible_tspThreeTourVars
  rw [tspCutV1EC3_iff] at hcut'
  have h12 := hcut' 1 2 (by decide) (by decide) (by decide)
  norm_num [tspThreeInstance, tspThreeTourVars] at h12

/-- `tspCutV2EC1` is not a valid cutting plane for `mtzFormulation`: on the two-city tour
`0 → 1 → 0` at `(i, j) = (0, 1)`, the inequality reduces to `2 ≤ 1`. -/
theorem not_admitsCut_tspCutV2EC1 : ¬ mtzFormulation.AdmitsCut tspCutV2EC1 := by
  intro hcut
  have hcut' : tspCutV2EC1 tspTwoInstance tspTwoTourVars :=
    (MILPFormulation.admitsCut_iff.mp hcut)
      tspTwoInstance tspTwoTourVars mtzFeasible_tspTwoTourVars
  rw [tspCutV2EC1_iff] at hcut'
  have h01 := hcut' 0 1 (by decide)
  norm_num [tspTwoTourVars] at h01

/-- `tspCutV2EC2` is not a valid cutting plane for `mtzFormulation`: on the three-city tour
`0 → 1 → 2 → 0` at `(i, j) = (1, 2)`, the inequality reduces to `3 ≤ 2`. -/
theorem not_admitsCut_tspCutV2EC2 : ¬ mtzFormulation.AdmitsCut tspCutV2EC2 := by
  intro hcut
  have hcut' : tspCutV2EC2 tspThreeInstance tspThreeTourVars :=
    (MILPFormulation.admitsCut_iff.mp hcut)
      tspThreeInstance tspThreeTourVars mtzFeasible_tspThreeTourVars
  rw [tspCutV2EC2_iff] at hcut'
  have h12 := hcut' 1 2 (by decide) (by decide) (by decide)
  norm_num [tspThreeTourVars] at h12

end Papers.arxiv_2608_25220

end
