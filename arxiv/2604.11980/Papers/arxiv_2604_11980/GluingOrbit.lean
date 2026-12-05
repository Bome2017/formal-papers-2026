module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Cordeiro, Maria José Pacifico,
   Xuan Zhang, "Mean dimension of general iterated function systems", arXiv:2604.11980,
   https://arxiv.org/abs/2604.11980. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.11980/README.md.
-/

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Bases
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2604_11980.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Baire.Lemmas

/-!
# Gluing Orbit Property, Equicontinuity, Rigidity, and Transitivity for Generalized IFS

This module formalizes Section 5 (`MeanIFS_Submeter.tex`, lines 507–630) of `arXiv:2604.11980`
under standard Lean axioms.

Given a generalized function system `𝔙 : FunctionSystem X`, we define finite and infinite orbit
sequences `OrbitSequence 𝔙`, bounded gap sequences `GapSequence M len`, recursive block start
times `orbitSeqStart C G`, `ε`-tracing `IsEpsTraced`, and `HasGluingOrbitProperty 𝔙`. We then
define syndetic sets `IsSyndetic`, return-time sets `returnTimes` and `uniformReturnTimes`,
almost periodic points `IsAlmostPeriodicPoint`, uniformly almost periodic systems
`IsUniformlyAlmostPeriodic`, equicontinuous paths `IsEquicontinuousPath`, and uniformly
continuous paths `IsUniformlyContinuousPath`. We prove Remark 5.4 (paths with finite range, and in
particular all paths of finite systems on compact spaces, are uniformly continuous) and Theorem 5.5
(every uniformly continuous path of a uniformly almost periodic system is equicontinuous).

We next formalize uniformly rigid paths `IsUniformlyRigidPath`, Example 5.7 (adjoining the
identity homeomorphism preserves the gluing orbit property while providing a non-minimal,
equicontinuous, uniformly rigid path when `X` is nontrivial), recurrent points `IsRecurrentPoint`,
Lemma 5.8 (existence of a non-recurrent point under the gluing orbit property when a point stays
uniformly bounded away from an admissible forward orbit), and Lemma 5.9 (existence of a point
whose total forward orbit across admissible paths is dense when maps have open domains and
admissible starting points are open and dense), together with a counterexample on `unitInterval`
showing why closed-domain partial maps can fail density. Finally, we formalize transitive points
`transPoints` and `transPathPoints`, prove the sharp forms of Lemmas 5.10 and 5.11 for constant
paths `constPath hv`, and give a compiling 3-element counterexample on `Fin 3` refuting both
statements for general non-constant paths.

## Main declarations

- `Papers.«arxiv-2604.11980».OrbitSequence`, `Papers.«arxiv-2604.11980».GapSequence`,
  `Papers.«arxiv-2604.11980».orbitSeqStart`, `Papers.«arxiv-2604.11980».IsEpsTraced`,
  `Papers.«arxiv-2604.11980».HasGluingOrbitProperty`.
- `Papers.«arxiv-2604.11980».IsSyndetic`, `Papers.«arxiv-2604.11980».returnTimes`,
  `Papers.«arxiv-2604.11980».uniformReturnTimes`,
  `Papers.«arxiv-2604.11980».IsAlmostPeriodicPoint`,
  `Papers.«arxiv-2604.11980».IsUniformlyAlmostPeriodic`,
  `Papers.«arxiv-2604.11980».IsEquicontinuousPath`,
  `Papers.«arxiv-2604.11980».IsUniformlyContinuousPath`,
  `Papers.«arxiv-2604.11980».isUniformlyContinuousPath_of_finite_range`,
  `Papers.«arxiv-2604.11980».IsUniformlyAlmostPeriodic.isEquicontinuousPath`.
- `Papers.«arxiv-2604.11980».IsUniformlyRigidPath`,
  `Papers.«arxiv-2604.11980».hasGluingOrbitProperty_ofHomeomorphs_pair_id`,
  `Papers.«arxiv-2604.11980».IsRecurrentPoint`,
  `Papers.«arxiv-2604.11980».exists_not_isRecurrentPoint`,
  `Papers.«arxiv-2604.11980».exists_dense_totalOrbit`,
  `Papers.«arxiv-2604.11980».transPoints`, `Papers.«arxiv-2604.11980».transPathPoints`,
  `Papers.«arxiv-2604.11980».dist_pathComp_constPath_le_of_transPathPoints`,
  `Papers.«arxiv-2604.11980».exists_dist_pathComp_constPath_gt_of_not_isUniformlyRigidPath`.

## Source correspondence

Corresponds to Section 5 (`MeanIFS_Submeter.tex`, lines 507–630) of `arXiv:2604.11980`:
Definition 5.1 (lines 509–521), Definition 5.2 (lines 523–537), Definition 5.3 (lines 541–546),
Remark 5.4 (lines 548–550), Theorem 5.5 (lines 554–570), Definition 5.6 (lines 572–574),
Example 5.7 (lines 576–577), Lemma 5.8 (lines 585–597), Lemma 5.9 (lines 599–604),
Lemma 5.10 (`\label{Tec1}`, lines 610–617), and Lemma 5.11 (lines 621–629).
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology

/-! ## Section 1: Orbit Sequences, Gaps, `ε`-Tracing, and Gluing Orbit Property -/

section GluingOrbitDefinitions

/-- A finite or infinite orbit sequence `{(x_j, σ_j, m_j)}` in a function system `𝔙`, indexed
0-based (`j = 0, 1, …`). When `len` is finite, the last block duration is allowed to be `⊤`. -/
structure OrbitSequence {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X) where
  /-- Number of orbit segments (`N ∈ ℕ∞`, positive). -/
  len : ℕ∞
  /-- Positivity of the sequence length. -/
  len_pos : 0 < len
  /-- Initial point `x_j` of the `j`-th segment. -/
  pt : ℕ → X
  /-- Admissible path `σ_j` of the `j`-th segment. -/
  path : ℕ → IFSPath 𝔙
  /-- Admissibility `σ_j ∈ admissiblePaths 𝔙 x_j` for each active segment `j < len`. -/
  admissible : ∀ j : ℕ, (j : ℕ∞) < len → path j ∈ admissiblePaths 𝔙 (pt j)
  /-- Duration `m_j ∈ ℕ∞` of the `j`-th segment. -/
  dur : ℕ → ℕ∞
  /-- Positivity of each active segment duration. -/
  dur_pos : ∀ j : ℕ, (j : ℕ∞) < len → 0 < dur j
  /-- Every segment strictly before the end has finite duration `dur j ≠ ⊤`. -/
  dur_finite_of_lt_last : ∀ j : ℕ, ((j + 1 : ℕ) : ℕ∞) < len → dur j ≠ ⊤

/-- Construct a 2-block orbit sequence `{(y, σ₁, 1), (x, σ₂, ⊤)}` of length `2`. -/
def OrbitSequence.pair {X : Type*} [TopologicalSpace X] {𝔙 : FunctionSystem X}
    {y x : X} {σ₁ σ₂ : IFSPath 𝔙} (h₁ : σ₁ ∈ admissiblePaths 𝔙 y)
    (h₂ : σ₂ ∈ admissiblePaths 𝔙 x) : OrbitSequence 𝔙 where
  len := 2
  len_pos := by decide
  pt := fun j ↦ if j = 0 then y else x
  path := fun j ↦ if j = 0 then σ₁ else σ₂
  admissible := by
    intro j hj
    have hj2 : j < 2 := Nat.cast_lt.mp hj
    interval_cases j <;> simp [h₁, h₂]
  dur := fun j ↦ if j = 0 then 1 else ⊤
  dur_pos := by
    intro j hj
    have hj2 : j < 2 := Nat.cast_lt.mp hj
    interval_cases j <;> simp
  dur_finite_of_lt_last := by
    intro j hj
    have hj1 : j + 1 < 2 := Nat.cast_lt.mp hj
    have hj0 : j = 0 := by omega
    subst hj0; simp

/-- A bounded gap sequence `{t_j}` with `1 ≤ t_j ≤ M` for every `j + 1 < len`. -/
structure GapSequence (M : ℕ) (len : ℕ∞) where
  /-- Gap length `t_j` between segment `j` and segment `j + 1`. -/
  gap : ℕ → ℕ
  /-- Each active gap lies in `{1, …, M}`. -/
  gap_mem : ∀ j : ℕ, ((j + 1 : ℕ) : ℕ∞) < len → 1 ≤ gap j ∧ gap j ≤ M

/-- Recursive start index `s_j` of the `j`-th segment (`s_0 = 0`,
`s_{j+1} = s_j + m_j + t_j - 1`). -/
def orbitSeqStart {X : Type*} [TopologicalSpace X] {𝔙 : FunctionSystem X} {M : ℕ}
    (C : OrbitSequence 𝔙) (G : GapSequence M C.len) : ℕ → ℕ
  | 0 => 0
  | j + 1 => orbitSeqStart C G j + (C.dur j).toNat + G.gap j - 1

/-- Start index of the initial segment `j = 0` is `0`. -/
@[simp, grind =] theorem orbitSeqStart_zero {X : Type*} [TopologicalSpace X]
    {𝔙 : FunctionSystem X} {M : ℕ} (C : OrbitSequence 𝔙) (G : GapSequence M C.len) :
    orbitSeqStart C G 0 = 0 := rfl

/-- Recursive step for `orbitSeqStart` at `j + 1`. -/
@[simp, grind =] theorem orbitSeqStart_succ {X : Type*} [TopologicalSpace X]
    {𝔙 : FunctionSystem X} {M : ℕ} (C : OrbitSequence 𝔙) (G : GapSequence M C.len) (j : ℕ) :
    orbitSeqStart C G (j + 1) = orbitSeqStart C G j + (C.dur j).toNat + G.gap j - 1 := rfl

/-- Closed-form sum `orbitSeqStart C G j = ∑ i ∈ Finset.range j, ((C.dur i).toNat + G.gap i - 1)`
for active segments `(j : ℕ∞) < C.len`. -/
theorem orbitSeqStart_eq_sum {X : Type*} [TopologicalSpace X] {𝔙 : FunctionSystem X} {M : ℕ}
    (C : OrbitSequence 𝔙) (G : GapSequence M C.len) {j : ℕ} (hj : (j : ℕ∞) < C.len) :
    orbitSeqStart C G j = ∑ i ∈ Finset.range j, ((C.dur i).toNat + G.gap i - 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj_lt : (j : ℕ∞) < C.len := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj
    have hg1 : 1 ≤ G.gap j := (G.gap_mem j hj).1
    rw [orbitSeqStart_succ, ih hj_lt, Finset.sum_range_succ]
    omega

/-- For `((j + 1 : ℕ) : ℕ∞) < C.len`, `orbitSeqStart C G j + (C.dur j).toNat ≤
orbitSeqStart C G (j + 1)`. -/
theorem orbitSeqStart_add_dur_le_succ {X : Type*} [TopologicalSpace X] {𝔙 : FunctionSystem X}
    {M : ℕ} (C : OrbitSequence 𝔙) (G : GapSequence M C.len) {j : ℕ}
    (hj : ((j + 1 : ℕ) : ℕ∞) < C.len) :
    orbitSeqStart C G j + (C.dur j).toNat ≤ orbitSeqStart C G (j + 1) := by
  have hg : 1 ≤ G.gap j := (G.gap_mem j hj).1
  rw [orbitSeqStart_succ]; omega

/-- Strict monotonicity of `orbitSeqStart C G` on active indices `(j : ℕ∞) < C.len`. -/
theorem orbitSeqStart_strictMono_of_lt {X : Type*} [TopologicalSpace X] {𝔙 : FunctionSystem X}
    {M : ℕ} (C : OrbitSequence 𝔙) (G : GapSequence M C.len) {i j : ℕ} (hij : i < j)
    (hj : (j : ℕ∞) < C.len) : orbitSeqStart C G i < orbitSeqStart C G j := by
  induction hij with
  | refl =>
    have hfin := C.dur_finite_of_lt_last i hj
    have hpos := (C.dur_pos i (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self i)) hj)).ne'
    have hdur : 1 ≤ (C.dur i).toNat := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hcast := ENat.natCast_toNat hfin
      rw [h0] at hcast
      exact hpos hcast.symm
    exact lt_of_lt_of_le (by omega) (orbitSeqStart_add_dur_le_succ C G hj)
  | @step m hm ih =>
    have hm_lt : (m : ℕ∞) < C.len := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hj
    have hfin := C.dur_finite_of_lt_last m hj
    have hpos := (C.dur_pos m hm_lt).ne'
    have hdur : 1 ≤ (C.dur m).toNat := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hcast := ENat.natCast_toNat hfin
      rw [h0] at hcast
      exact hpos hcast.symm
    exact lt_trans (ih hm_lt) (lt_of_lt_of_le (by omega) (orbitSeqStart_add_dur_le_succ C G hj))

/-- Predicate that `(C, G)` is `ε`-traced by `p = (z, σ) ∈ orbitSpace 𝔙`. -/
def IsEpsTraced {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (ε : ℝ) {M : ℕ}
    (C : OrbitSequence 𝔙) (G : GapSequence M C.len) (p : X × IFSPath 𝔙) : Prop :=
  p ∈ orbitSpace 𝔙 ∧
    ∀ j : ℕ, (j : ℕ∞) < C.len → ∀ l : ℕ, (l : ℕ∞) < C.dur j →
      dist (pathComp p.2 (orbitSeqStart C G j + l) p.1) (pathComp (C.path j) l (C.pt j)) < ε

/-- Definitional unfolding of `IsEpsTraced`. -/
theorem isEpsTraced_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (ε : ℝ) {M : ℕ}
    (C : OrbitSequence 𝔙) (G : GapSequence M C.len) (p : X × IFSPath 𝔙) :
    IsEpsTraced 𝔙 ε C G p =
      (p ∈ orbitSpace 𝔙 ∧
        ∀ j : ℕ, (j : ℕ∞) < C.len → ∀ l : ℕ, (l : ℕ∞) < C.dur j →
          dist (pathComp p.2 (orbitSeqStart C G j + l) p.1)
            (pathComp (C.path j) l (C.pt j)) < ε) := rfl

/-- Unfolding equivalence for `IsEpsTraced`. -/
@[simp, grind =] theorem isEpsTraced_iff {X : Type*} [PseudoMetricSpace X] {𝔙 : FunctionSystem X}
    {ε : ℝ} {M : ℕ} {C : OrbitSequence 𝔙} {G : GapSequence M C.len} {p : X × IFSPath 𝔙} :
    IsEpsTraced 𝔙 ε C G p ↔
      p ∈ orbitSpace 𝔙 ∧
        ∀ j : ℕ, (j : ℕ∞) < C.len → ∀ l : ℕ, (l : ℕ∞) < C.dur j →
          dist (pathComp p.2 (orbitSeqStart C G j + l) p.1)
            (pathComp (C.path j) l (C.pt j)) < ε := Iff.rfl

/-- The gluing orbit property for a generalized function system `𝔙`. -/
def HasGluingOrbitProperty {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, 0 < M ∧
    ∀ C : OrbitSequence 𝔙, ∃ (G : GapSequence M C.len) (p : X × IFSPath 𝔙),
      IsEpsTraced 𝔙 ε C G p

/-- Definitional unfolding of `HasGluingOrbitProperty`. -/
theorem hasGluingOrbitProperty_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) :
    HasGluingOrbitProperty 𝔙 =
      (∀ ε > 0, ∃ M : ℕ, 0 < M ∧
        ∀ C : OrbitSequence 𝔙, ∃ (G : GapSequence M C.len) (p : X × IFSPath 𝔙),
          IsEpsTraced 𝔙 ε C G p) := rfl

/-- Unfolding equivalence for `HasGluingOrbitProperty`. -/
@[simp, grind =] theorem hasGluingOrbitProperty_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} :
    HasGluingOrbitProperty 𝔙 ↔
      ∀ ε > 0, ∃ M : ℕ, 0 < M ∧
        ∀ C : OrbitSequence 𝔙, ∃ (G : GapSequence M C.len) (p : X × IFSPath 𝔙),
          IsEpsTraced 𝔙 ε C G p := Iff.rfl

end GluingOrbitDefinitions

/-! ## Section 2: Syndetic Sets, Return Times, Almost Periodicity, and Equicontinuity -/

section SyndeticAndEquicontinuity

/-- A subset `A ⊆ ℕ` is syndetic if it intersects every block `[n, n + L - 1]` of bounded length
`L > 0`. -/
def IsSyndetic (A : Set ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, ∃ k ∈ A, n ≤ k ∧ k ≤ n + L - 1

/-- Definitional unfolding of `IsSyndetic`. -/
theorem isSyndetic_def (A : Set ℕ) :
    IsSyndetic A = (∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, ∃ k ∈ A, n ≤ k ∧ k ≤ n + L - 1) := rfl

/-- Unfolding equivalence for `IsSyndetic`. -/
@[simp, grind =] theorem isSyndetic_iff {A : Set ℕ} :
    IsSyndetic A ↔ ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, ∃ k ∈ A, n ≤ k ∧ k ≤ n + L - 1 := Iff.rfl

/-- Upward closure of `IsSyndetic` under subset inclusion. -/
theorem IsSyndetic.mono {A B : Set ℕ} (hA : IsSyndetic A) (hsub : A ⊆ B) : IsSyndetic B := by
  obtain ⟨L, hL, h⟩ := hA
  exact ⟨L, hL, fun n ↦ let ⟨k, hkA, hnk, hkL⟩ := h n; ⟨k, hsub hkA, hnk, hkL⟩⟩

/-- Positive return times `R(x, σ, ε) = {n ≥ 1 | dist (pathComp σ n x) x < ε}`. -/
def returnTimes {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (x : X)
    (σ : IFSPath 𝔙) (ε : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ dist (pathComp σ n x) x < ε}

/-- Definitional unfolding of `returnTimes`. -/
theorem returnTimes_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (x : X)
    (σ : IFSPath 𝔙) (ε : ℝ) :
    returnTimes 𝔙 x σ ε = {n : ℕ | 1 ≤ n ∧ dist (pathComp σ n x) x < ε} := rfl

/-- Membership characterization for `returnTimes 𝔙 x σ ε`. -/
@[simp, grind =] theorem mem_returnTimes_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {x : X} {σ : IFSPath 𝔙} {ε : ℝ} {n : ℕ} :
    n ∈ returnTimes 𝔙 x σ ε ↔ 1 ≤ n ∧ dist (pathComp σ n x) x < ε := Iff.rfl

/-- Uniform return times `R(ε) = ⋂_{x ∈ X} ⋂_{σ ∈ admissiblePaths 𝔙 x} R(x, σ, ε)`. -/
def uniformReturnTimes {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (ε : ℝ) : Set ℕ :=
  ⋂ x : X, ⋂ σ ∈ admissiblePaths 𝔙 x, returnTimes 𝔙 x σ ε

/-- Definitional unfolding of `uniformReturnTimes`. -/
theorem uniformReturnTimes_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (ε : ℝ) :
    uniformReturnTimes 𝔙 ε = ⋂ x : X, ⋂ σ ∈ admissiblePaths 𝔙 x, returnTimes 𝔙 x σ ε := rfl

/-- Membership characterization for `uniformReturnTimes 𝔙 ε`. -/
@[simp, grind =] theorem mem_uniformReturnTimes_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {ε : ℝ} {n : ℕ} :
    n ∈ uniformReturnTimes 𝔙 ε ↔
      ∀ x : X, ∀ σ ∈ admissiblePaths 𝔙 x, 1 ≤ n ∧ dist (pathComp σ n x) x < ε := by
  simp [uniformReturnTimes]

/-- `uniformReturnTimes 𝔙 ε` is contained in `returnTimes 𝔙 x σ ε` for any
`σ ∈ admissiblePaths 𝔙 x`. -/
theorem uniformReturnTimes_subset_returnTimes {X : Type*} [PseudoMetricSpace X]
    (𝔙 : FunctionSystem X) {x : X} {σ : IFSPath 𝔙} (hσ : σ ∈ admissiblePaths 𝔙 x) (ε : ℝ) :
    uniformReturnTimes 𝔙 ε ⊆ returnTimes 𝔙 x σ ε :=
  fun _ hn ↦ (mem_uniformReturnTimes_iff.mp hn) x σ hσ

/-- Almost periodicity of a point `x : X` under `𝔙`. -/
def IsAlmostPeriodicPoint {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (x : X) : Prop :=
  ∀ σ ∈ admissiblePaths 𝔙 x, ∀ ε > 0, IsSyndetic (returnTimes 𝔙 x σ ε)

/-- Definitional unfolding of `IsAlmostPeriodicPoint`. -/
theorem isAlmostPeriodicPoint_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (x : X) :
    IsAlmostPeriodicPoint 𝔙 x =
      (∀ σ ∈ admissiblePaths 𝔙 x, ∀ ε > 0, IsSyndetic (returnTimes 𝔙 x σ ε)) := rfl

/-- Unfolding equivalence for `IsAlmostPeriodicPoint`. -/
@[simp, grind =] theorem isAlmostPeriodicPoint_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {x : X} :
    IsAlmostPeriodicPoint 𝔙 x ↔
      ∀ σ ∈ admissiblePaths 𝔙 x, ∀ ε > 0, IsSyndetic (returnTimes 𝔙 x σ ε) := Iff.rfl

/-- Uniform almost periodicity of `(X, 𝔙)`: `uniformReturnTimes 𝔙 ε` is syndetic for every
`ε > 0`. -/
def IsUniformlyAlmostPeriodic {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) : Prop :=
  ∀ ε > 0, IsSyndetic (uniformReturnTimes 𝔙 ε)

/-- Definitional unfolding of `IsUniformlyAlmostPeriodic`. -/
theorem isUniformlyAlmostPeriodic_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) :
    IsUniformlyAlmostPeriodic 𝔙 = (∀ ε > 0, IsSyndetic (uniformReturnTimes 𝔙 ε)) := rfl

/-- Unfolding equivalence for `IsUniformlyAlmostPeriodic`. -/
@[simp, grind =] theorem isUniformlyAlmostPeriodic_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} :
    IsUniformlyAlmostPeriodic 𝔙 ↔ ∀ ε > 0, IsSyndetic (uniformReturnTimes 𝔙 ε) := Iff.rfl

/-- Every point of a uniformly almost periodic system is almost periodic. -/
theorem IsUniformlyAlmostPeriodic.isAlmostPeriodicPoint {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} (huap : IsUniformlyAlmostPeriodic 𝔙) (x : X) :
    IsAlmostPeriodicPoint 𝔙 x :=
  fun _ hσ ε hε ↦ (huap ε hε).mono (uniformReturnTimes_subset_returnTimes 𝔙 hσ ε)

/-- Equicontinuity of a path `σ` on its admissible domain `admissibleDomain 𝔙 σ`. -/
def IsEquicontinuousPath {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ admissibleDomain 𝔙 σ, ∀ y ∈ admissibleDomain 𝔙 σ,
    dist x y < δ → ∀ n : ℕ, dist (pathComp σ n x) (pathComp σ n y) < ε

/-- Definitional unfolding of `IsEquicontinuousPath`. -/
theorem isEquicontinuousPath_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) :
    IsEquicontinuousPath 𝔙 σ =
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ admissibleDomain 𝔙 σ, ∀ y ∈ admissibleDomain 𝔙 σ,
        dist x y < δ → ∀ n : ℕ, dist (pathComp σ n x) (pathComp σ n y) < ε) := rfl

/-- Unfolding equivalence for `IsEquicontinuousPath`. -/
@[simp, grind =] theorem isEquicontinuousPath_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} :
    IsEquicontinuousPath 𝔙 σ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ admissibleDomain 𝔙 σ, ∀ y ∈ admissibleDomain 𝔙 σ,
        dist x y < δ → ∀ n : ℕ, dist (pathComp σ n x) (pathComp σ n y) < ε := Iff.rfl

end SyndeticAndEquicontinuity

/-! ## Section 3: Uniform Continuity, Remark 5.4, and Theorem 5.5 -/

section UniformContinuityAndTheorem55

/-- Uniform continuity of a path `σ` across shifted segments of bounded length `1 ≤ j ≤ k`. -/
def IsUniformlyContinuousPath {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ (n j : ℕ), 1 ≤ j → j ≤ k →
    ∀ x ∈ admissibleDomain 𝔙 (shiftPath σ n), ∀ y ∈ admissibleDomain 𝔙 (shiftPath σ n),
      dist x y < δ → dist (pathCompRange σ n (n + j) x) (pathCompRange σ n (n + j) y) < ε

/-- Definitional unfolding of `IsUniformlyContinuousPath`. -/
theorem isUniformlyContinuousPath_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) :
    IsUniformlyContinuousPath 𝔙 σ =
      (∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ (n j : ℕ), 1 ≤ j → j ≤ k →
        ∀ x ∈ admissibleDomain 𝔙 (shiftPath σ n), ∀ y ∈ admissibleDomain 𝔙 (shiftPath σ n),
          dist x y < δ → dist (pathCompRange σ n (n + j) x) (pathCompRange σ n (n + j) y) < ε) :=
  rfl

/-- Unfolding equivalence for `IsUniformlyContinuousPath`. -/
@[simp, grind =] theorem isUniformlyContinuousPath_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} :
    IsUniformlyContinuousPath 𝔙 σ ↔
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ (n j : ℕ), 1 ≤ j → j ≤ k →
        ∀ x ∈ admissibleDomain 𝔙 (shiftPath σ n), ∀ y ∈ admissibleDomain 𝔙 (shiftPath σ n),
          dist x y < δ → dist (pathCompRange σ n (n + j) x) (pathCompRange σ n (n + j) y) < ε :=
  Iff.rfl

private lemma exists_uniform_delta_of_finite_set {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {𝔙 : FunctionSystem X} {F : Set ↥𝔙} (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ w ∈ F, ∀ a ∈ w.1.source, ∀ b ∈ w.1.source,
      dist a b < η → dist (w.1 a) (w.1 b) < ε := by
  classical
  have hsingle : ∀ w : ↥𝔙, ∃ η > 0, ∀ a ∈ w.1.source, ∀ b ∈ w.1.source,
      dist a b < η → dist (w.1 a) (w.1 b) < ε := fun w ↦ by
    have huc : UniformContinuousOn w.1 w.1.source :=
      (𝔙.isCompact_source w.2).uniformContinuousOn_of_continuous w.1.continuousOn
    exact Metric.uniformContinuousOn_iff.mp huc ε hε
  choose η hη_pos hη using hsingle
  rcases hF.toFinset.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
    have : w ∈ hF.toFinset := hF.mem_toFinset.mpr hw
    rw [hempty] at this; exact absurd this (Finset.notMem_empty w)
  · refine ⟨hF.toFinset.inf' hne η, (Finset.lt_inf'_iff hne).mpr fun w _ ↦ hη_pos w, ?_⟩
    intro w hw a ha b hb hab
    exact hη w a ha b hb (lt_of_lt_of_le hab (Finset.inf'_le η (hF.mem_toFinset.mpr hw)))

private lemma exists_delta_pathComp_of_finite_range {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {𝔙 : FunctionSystem X} {F : Set ↥𝔙} (hF : F.Finite) (j : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ : IFSPath 𝔙, Set.range τ ⊆ F →
      ∀ x ∈ admissibleDomain 𝔙 τ, ∀ y ∈ admissibleDomain 𝔙 τ,
        dist x y < δ → dist (pathComp τ j x) (pathComp τ j y) < ε := by
  induction j generalizing ε with
  | zero => exact ⟨ε, hε, fun _ _ x _ y _ hxy ↦ by simpa using hxy⟩
  | succ j ih =>
    obtain ⟨η, hη_pos, hη⟩ := exists_uniform_delta_of_finite_set hF hε
    obtain ⟨δ, hδ_pos, hδ⟩ := ih hη_pos
    refine ⟨δ, hδ_pos, fun τ hτ x hx y hy hxy ↦ ?_⟩
    have hxj : pathComp τ j x ∈ (τ j).1.source := (hx (j + 1)).2
    have hyj : pathComp τ j y ∈ (τ j).1.source := (hy (j + 1)).2
    exact hη (τ j) (hτ (mem_range_self j)) _ hxj _ hyj (hδ τ hτ x hx y hy hxy)

/-- **Remark 5.4**: On a compact pseudometric space, any path `σ` taking only finitely many
values `Set.range σ` is uniformly continuous. -/
theorem isUniformlyContinuousPath_of_finite_range {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} (hfin : (Set.range σ).Finite) :
    IsUniformlyContinuousPath 𝔙 σ := by
  intro k ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, zero_lt_one, fun _ j hj1 hj0 ↦ by omega⟩
  · choose δ hδ_pos hδ using fun j : ℕ ↦ exists_delta_pathComp_of_finite_range hfin j hε
    have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    refine ⟨(Finset.Icc 1 k).inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδ_pos j, ?_⟩
    intro n j hj1 hjk x hx y hy hxy
    have hmem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
    have hrange : Set.range (shiftPath σ n) ⊆ Set.range σ := by
      rintro _ ⟨i, rfl⟩; exact mem_range_self (n + i)
    rw [pathCompRange_def, Nat.add_sub_cancel_left]
    exact hδ j (shiftPath σ n) hrange x hx y hy
      (lt_of_lt_of_le hxy (Finset.inf'_le δ hmem))

/-- Corollary of **Remark 5.4**: When `𝔙.maps` is finite on a compact space, every path `σ` is
uniformly continuous. -/
theorem isUniformlyContinuousPath_of_finite_maps {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {𝔙 : FunctionSystem X} (hfin : 𝔙.maps.Finite) (σ : IFSPath 𝔙) :
    IsUniformlyContinuousPath 𝔙 σ := by
  have : Finite ↥𝔙 := hfin.to_subtype
  exact isUniformlyContinuousPath_of_finite_range (Set.toFinite _)

/-- **Theorem 5.5**: If `(X, 𝔙)` is uniformly almost periodic and `σ` is uniformly continuous,
then `σ` is equicontinuous. -/
theorem IsUniformlyAlmostPeriodic.isEquicontinuousPath {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} (huap : IsUniformlyAlmostPeriodic 𝔙)
    {σ : IFSPath 𝔙} (huc : IsUniformlyContinuousPath 𝔙 σ) :
    IsEquicontinuousPath 𝔙 σ := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨L, hL, hsyn⟩ := huap (ε / 3) hε3
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc L (ε / 3) hε3
  refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, fun x hx y hy hxy n ↦ ?_⟩
  have hxy_δ₀ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_ε : dist x y < ε := lt_of_lt_of_le hxy (min_le_right _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using hxy_ε
  · by_cases hnL : n ≤ L
    · have h0 : dist (pathCompRange σ 0 (0 + n) x) (pathCompRange σ 0 (0 + n) y) < ε / 3 := by
        refine hδ₀ 0 n hn_pos hnL x ?_ y ?_ hxy_δ₀ <;> simpa using ‹_›
      rw [pathCompRange_def, Nat.add_sub_cancel_left, shiftPath_zero] at h0
      linarith
    · push Not at hnL
      obtain ⟨j, hj_mem, hge, hle⟩ := hsyn (n - L)
      set k := n - j
      have hk1 : 1 ≤ k := by omega
      have hkL : k ≤ L := by omega
      have hkj : k + j = n := by omega
      have hmid : dist (pathComp σ k x) (pathComp σ k y) < ε / 3 := by
        have h0 : dist (pathCompRange σ 0 (0 + k) x) (pathCompRange σ 0 (0 + k) y) < ε / 3 := by
          refine hδ₀ 0 k hk1 hkL x ?_ y ?_ hxy_δ₀ <;> simpa using ‹_›
        rwa [pathCompRange_def, Nat.add_sub_cancel_left, shiftPath_zero] at h0
      have hxk : pathComp σ k x ∈ admissibleDomain 𝔙 (shiftPath σ k) :=
        mapsTo_admissibleDomain 𝔙 σ k hx
      have hyk : pathComp σ k y ∈ admissibleDomain 𝔙 (shiftPath σ k) :=
        mapsTo_admissibleDomain 𝔙 σ k hy
      have hret_x : dist (pathComp (shiftPath σ k) j (pathComp σ k x)) (pathComp σ k x) < ε / 3 :=
        ((mem_uniformReturnTimes_iff.mp hj_mem) (pathComp σ k x) (shiftPath σ k) hxk).2
      have hret_y : dist (pathComp (shiftPath σ k) j (pathComp σ k y)) (pathComp σ k y) < ε / 3 :=
        ((mem_uniformReturnTimes_iff.mp hj_mem) (pathComp σ k y) (shiftPath σ k) hyk).2
      rw [← hkj, pathComp_add_apply, pathComp_add_apply,
        dist_comm (pathComp (shiftPath σ k) j (pathComp σ k y)) (pathComp σ k y)] at *
      linarith [dist_triangle (pathComp (shiftPath σ k) j (pathComp σ k x)) (pathComp σ k x)
          (pathComp (shiftPath σ k) j (pathComp σ k y)),
        dist_triangle (pathComp σ k x) (pathComp σ k y)
          (pathComp (shiftPath σ k) j (pathComp σ k y))]

end UniformContinuityAndTheorem55

/-! ## Section 4: Uniformly Rigid Paths, Example 5.7, Recurrence, and Lemmas 5.8–5.9 -/

section RigidityExampleRecurrenceAndBaire

/-- A path `σ` is uniformly rigid if `pathComp σ (m k)` converges uniformly to `id` on
`admissibleDomain 𝔙 σ` along some sequence `m k → ∞` with `0 < m k`. -/
def IsUniformlyRigidPath {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) : Prop :=
  ∃ m : ℕ → ℕ, (∀ k, 0 < m k) ∧ Tendsto m atTop atTop ∧
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ admissibleDomain 𝔙 σ,
      dist (pathComp σ (m k) x) x < ε

/-- Definitional unfolding of `IsUniformlyRigidPath`. -/
theorem isUniformlyRigidPath_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) :
    IsUniformlyRigidPath 𝔙 σ =
      (∃ m : ℕ → ℕ, (∀ k, 0 < m k) ∧ Tendsto m atTop atTop ∧
        ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ admissibleDomain 𝔙 σ,
          dist (pathComp σ (m k) x) x < ε) := rfl

/-- Unfolding equivalence for `IsUniformlyRigidPath`. -/
@[simp, grind =] theorem isUniformlyRigidPath_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} :
    IsUniformlyRigidPath 𝔙 σ ↔
      ∃ m : ℕ → ℕ, (∀ k, 0 < m k) ∧ Tendsto m atTop atTop ∧
        ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ admissibleDomain 𝔙 σ,
          dist (pathComp σ (m k) x) x < ε := Iff.rfl

private noncomputable def fStepCount {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (σ : IFSPath (FunctionSystem.ofHomeomorphs ({f, Homeomorph.refl X} : Set (X ≃ₜ X)))) :
    ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    by
      classical
      exact if (σ n).1 = f.toPartialHomeomorph then fStepCount f σ n + 1 else fStepCount f σ n

private lemma fStepCount_mono {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (σ : IFSPath (FunctionSystem.ofHomeomorphs ({f, Homeomorph.refl X} : Set (X ≃ₜ X)))) :
    Monotone (fStepCount f σ) := by
  classical
  refine monotone_nat_of_le_succ fun n ↦ ?_
  dsimp [fStepCount]; split_ifs <;> omega

private lemma pathComp_eq_iterate_fStepCount {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (σ : IFSPath (FunctionSystem.ofHomeomorphs ({f, Homeomorph.refl X} : Set (X ≃ₜ X))))
    (n : ℕ) (x : X) : pathComp σ n x = (⇑f)^[fStepCount f σ n] x := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [fStepCount]
    split_ifs with h
    · rw [h, ih, Function.iterate_succ_apply']; rfl
    · obtain ⟨g, hg, hgv⟩ := (σ n).2
      rcases mem_insert_iff.mp hg with rfl | hgid
      · exact absurd hgv.symm h
      · rw [mem_singleton_iff] at hgid; subst hgid
        rw [← hgv, ih]; rfl

/-- **Example 5.7 (Gluing orbit stability)**: If `FunctionSystem.singleton f` has the gluing
orbit property for a homeomorphism `f : X ≃ₜ X`, then so does
`FunctionSystem.ofHomeomorphs {f, Homeomorph.refl X}`. -/
theorem hasGluingOrbitProperty_ofHomeomorphs_pair_id {X : Type*} [PseudoMetricSpace X]
    (f : X ≃ₜ X) (hf : HasGluingOrbitProperty (FunctionSystem.singleton f)) :
    HasGluingOrbitProperty
      (FunctionSystem.ofHomeomorphs ({f, Homeomorph.refl X} : Set (X ≃ₜ X))) := by
  classical
  intro ε hε
  obtain ⟨M, hM, hglue⟩ := hf ε hε
  let 𝔙₂ := FunctionSystem.ofHomeomorphs ({f, Homeomorph.refl X} : Set (X ≃ₜ X))
  let vf : ↥𝔙₂ :=
    ⟨f.toPartialHomeomorph, FunctionSystem.mem_ofHomeomorphs_iff.mpr ⟨f, by simp, rfl⟩⟩
  refine ⟨M + 1, Nat.succ_pos M, fun C : OrbitSequence 𝔙₂ ↦ ?_⟩
  let C' : OrbitSequence (FunctionSystem.singleton f) :=
    { len := C.len
      len_pos := C.len_pos
      pt := C.pt
      path := fun _ ↦ singletonPath f
      admissible := fun _ _ n ↦ by
        induction n with
        | zero => trivial
        | succ n ih => exact ⟨ih, trivial⟩
      dur := fun j ↦
        if ((j + 1 : ℕ) : ℕ∞) < C.len then
          ((fStepCount f (C.path j) (C.dur j).toNat + 1 : ℕ) : ℕ∞)
        else ⊤
      dur_pos := fun j _ ↦ by
        split_ifs
        · exact Nat.cast_pos.mpr (Nat.succ_pos _)
        · exact by simp
      dur_finite_of_lt_last := fun j hj ↦ by rw [ite_eq_left hj]; exact ENat.natCast_ne_top _ }
  obtain ⟨G', p', hp'⟩ := hglue C'
  let G : GapSequence (M + 1) C.len :=
    { gap := fun j ↦ G'.gap j + 1
      gap_mem := fun j hj ↦ by
        obtain ⟨h1, hM'⟩ := G'.gap_mem j hj
        omega }
  let isBlk (t : ℕ) : Prop :=
    ∃ j : ℕ, (j : ℕ∞) < C.len ∧ orbitSeqStart C G j ≤ t ∧
      ((t - orbitSeqStart C G j : ℕ) : ℕ∞) < C.dur j
  let φ : IFSPath 𝔙₂ := fun t ↦
    if ht : isBlk t then C.path (Nat.find ht) (t - orbitSeqStart C G (Nat.find ht)) else vf
  have hblk_uniq : ∀ {t j₁ j₂ : ℕ}, (j₁ : ℕ∞) < C.len → (j₂ : ℕ∞) < C.len →
      orbitSeqStart C G j₁ ≤ t → orbitSeqStart C G j₂ ≤ t →
      ((t - orbitSeqStart C G j₁ : ℕ) : ℕ∞) < C.dur j₁ →
      ((t - orbitSeqStart C G j₂ : ℕ) : ℕ∞) < C.dur j₂ → j₁ = j₂ := by
    intro t j₁ j₂ _ hj₂ hs₁ hs₂ hd₁ hd₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hj1_next : ((j₁ + 1 : ℕ) : ℕ∞) < C.len := lt_of_le_of_lt (Nat.cast_le.mpr h12) hj₂
      have hfin := C.dur_finite_of_lt_last j₁ hj1_next
      have hlt : t - orbitSeqStart C G j₁ < (C.dur j₁).toNat := by
        rw [← ENat.natCast_toNat hfin] at hd₁; exact Nat.cast_lt.mp hd₁
      have hstep := orbitSeqStart_add_dur_le_succ C G hj1_next
      have hs_mono : orbitSeqStart C G (j₁ + 1) ≤ orbitSeqStart C G j₂ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with rfl | hlt'
        · exact le_rfl
        · exact (orbitSeqStart_strictMono_of_lt C G hlt' hj₂).le
      omega
    · have hj2_next : ((j₂ + 1 : ℕ) : ℕ∞) < C.len := lt_of_le_of_lt (Nat.cast_le.mpr h21) ‹_›
      have hfin := C.dur_finite_of_lt_last j₂ hj2_next
      have hlt : t - orbitSeqStart C G j₂ < (C.dur j₂).toNat := by
        rw [← ENat.natCast_toNat hfin] at hd₂; exact Nat.cast_lt.mp hd₂
      have hstep := orbitSeqStart_add_dur_le_succ C G hj2_next
      have hs_mono : orbitSeqStart C G (j₂ + 1) ≤ orbitSeqStart C G j₁ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h21) with rfl | hlt'
        · exact le_rfl
        · exact (orbitSeqStart_strictMono_of_lt C G hlt' ‹_›).le
      omega
  have hφ_blk : ∀ {j l : ℕ}, (j : ℕ∞) < C.len → (l : ℕ∞) < C.dur j →
      φ (orbitSeqStart C G j + l) = C.path j l := by
    intro j l hj hl
    have hex : isBlk (orbitSeqStart C G j + l) :=
      ⟨j, hj, Nat.le_add_right _ _, by simpa using hl⟩
    have hfind : Nat.find hex = j :=
      hblk_uniq (Nat.find_spec hex).1 hj (Nat.find_spec hex).2.1 (Nat.le_add_right _ _)
        (Nat.find_spec hex).2.2 (by simpa using hl)
    simp only [φ, dite_eq_left hex, hfind, Nat.add_sub_cancel_left]
  have hφ_gap : ∀ {j r : ℕ}, ((j + 1 : ℕ) : ℕ∞) < C.len → r < G.gap j - 1 →
      φ (orbitSeqStart C G j + (C.dur j).toNat + r) = vf := by
    intro j r hj hr
    have hnot : ¬ isBlk (orbitSeqStart C G j + (C.dur j).toNat + r) := by
      rintro ⟨j', hj', hs', hd'⟩
      rcases lt_trichotomy j' j with hlt | h_eq | hgt
      · have hj'_next : ((j' + 1 : ℕ) : ℕ∞) < C.len :=
          lt_of_le_of_lt (Nat.cast_le.mpr hlt) (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj)
        have hfin' := C.dur_finite_of_lt_last j' hj'_next
        have hlt' : orbitSeqStart C G j + (C.dur j).toNat + r - orbitSeqStart C G j' <
            (C.dur j').toNat := by
          rw [← ENat.natCast_toNat hfin'] at hd'; exact Nat.cast_lt.mp hd'
        have hstep := orbitSeqStart_add_dur_le_succ C G hj'_next
        have hs_mono : orbitSeqStart C G (j' + 1) ≤ orbitSeqStart C G j := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt''
          · exact le_rfl
          · exact (orbitSeqStart_strictMono_of_lt C G hlt''
              (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj)).le
        omega
      · subst h_eq
        have hfin := C.dur_finite_of_lt_last j' hj
        have hlt' : orbitSeqStart C G j' + (C.dur j').toNat + r - orbitSeqStart C G j' <
            (C.dur j').toNat := by
          rw [← ENat.natCast_toNat hfin] at hd'; exact Nat.cast_lt.mp hd'
        omega
      · have hs_mono : orbitSeqStart C G (j + 1) ≤ orbitSeqStart C G j' := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hlt''
          · exact le_rfl
          · exact (orbitSeqStart_strictMono_of_lt C G hlt'' hj').le
        rw [orbitSeqStart_succ] at hs_mono
        omega
    simp only [φ, dite_eq_right hnot]
  have hcount_blk : ∀ {j l : ℕ}, (j : ℕ∞) < C.len → (l : ℕ∞) ≤ C.dur j →
      fStepCount f φ (orbitSeqStart C G j + l) =
        fStepCount f φ (orbitSeqStart C G j) + fStepCount f (C.path j) l := by
    intro j l hj hl
    induction l with
    | zero => simp [fStepCount]
    | succ l ih =>
      have hl_lt : (l : ℕ∞) < C.dur j := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self l)) hl
      have hstep_φ : fStepCount f φ (orbitSeqStart C G j + l + 1) =
          if (φ (orbitSeqStart C G j + l)).1 = f.toPartialHomeomorph then
            fStepCount f φ (orbitSeqStart C G j + l) + 1
          else fStepCount f φ (orbitSeqStart C G j + l) := rfl
      rw [← add_assoc, hstep_φ, hφ_blk hj hl_lt, ih hl_lt.le]
      dsimp [fStepCount]
      split_ifs <;> omega
  have hcount_gap : ∀ {j r : ℕ}, ((j + 1 : ℕ) : ℕ∞) < C.len → r ≤ G.gap j - 1 →
      fStepCount f φ (orbitSeqStart C G j + (C.dur j).toNat + r) =
        fStepCount f φ (orbitSeqStart C G j + (C.dur j).toNat) + r := by
    intro j r hj hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr_lt : r < G.gap j - 1 := Nat.lt_of_succ_le hr
      have hstep_φ : fStepCount f φ (orbitSeqStart C G j + (C.dur j).toNat + r + 1) =
          if (φ (orbitSeqStart C G j + (C.dur j).toNat + r)).1 = f.toPartialHomeomorph then
            fStepCount f φ (orbitSeqStart C G j + (C.dur j).toNat + r) + 1
          else fStepCount f φ (orbitSeqStart C G j + (C.dur j).toNat + r) := rfl
      rw [← add_assoc, hstep_φ, hφ_gap hj hr_lt, ih hr_lt.le]
      simp [vf]; omega
  have hstart : ∀ j : ℕ, (j : ℕ∞) < C.len →
      fStepCount f φ (orbitSeqStart C G j) = orbitSeqStart C' G' j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj_lt : (j : ℕ∞) < C.len := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj
      have hfin := C.dur_finite_of_lt_last j hj
      have hdur_le : ((C.dur j).toNat : ℕ∞) ≤ C.dur j := by rw [ENat.natCast_toNat hfin]
      rw [orbitSeqStart_succ, show orbitSeqStart C G j + (C.dur j).toNat + G.gap j - 1 =
        orbitSeqStart C G j + (C.dur j).toNat + (G.gap j - 1) by
          have := (G.gap_mem j hj).1; omega,
        hcount_gap hj le_rfl, hcount_blk hj_lt hdur_le, ih hj_lt]
      simp only [orbitSeqStart_succ, C', G, ite_eq_left hj, ENat.toNat_natCast]
      have hg1 := (G'.gap_mem j hj).1
      omega
  refine ⟨G, (p'.1, φ), by simp, fun j hj l hl ↦ ?_⟩
  have hl' : ((fStepCount f (C.path j) l : ℕ) : ℕ∞) < C'.dur j := by
    dsimp [C']; split_ifs with hnext
    · have hfin := C.dur_finite_of_lt_last j hnext
      have hl_nat : l ≤ (C.dur j).toNat := by
        rw [← ENat.natCast_toNat hfin] at hl; exact (Nat.cast_lt.mp hl).le
      exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (fStepCount_mono f (C.path j) hl_nat))
    · exact ENat.natCast_lt_top _
  have htrace := hp'.2 j hj (fStepCount f (C.path j) l) hl'
  have hphi_sub : p'.2 = singletonPath f := Subsingleton.elim _ _
  rw [hphi_sub, pathComp_singleton_apply] at htrace
  simp only [C', pathComp_singleton_apply] at htrace
  rw [pathComp_eq_iterate_fStepCount f φ, hcount_blk hj hl.le, hstart j hj,
    pathComp_eq_iterate_fStepCount f (C.path j)]
  exact htrace

/-- **Example 5.7 (Identity path equicontinuity)**: `singletonPath (Homeomorph.refl X)` is
equicontinuous on every pseudometric space `X`. -/
theorem isEquicontinuousPath_singletonPath_refl (X : Type*) [PseudoMetricSpace X] :
    IsEquicontinuousPath (FunctionSystem.singleton (Homeomorph.refl X))
      (singletonPath (Homeomorph.refl X)) := by
  intro ε hε
  refine ⟨ε, hε, fun x _ y _ hxy n ↦ ?_⟩
  simpa using hxy

/-- **Example 5.7 (Identity path uniform rigidity)**: `singletonPath (Homeomorph.refl X)` is
uniformly rigid on every pseudometric space `X`. -/
theorem isUniformlyRigidPath_singletonPath_refl (X : Type*) [PseudoMetricSpace X] :
    IsUniformlyRigidPath (FunctionSystem.singleton (Homeomorph.refl X))
      (singletonPath (Homeomorph.refl X)) := by
  refine ⟨fun k ↦ k + 1, fun k ↦ Nat.succ_pos k, tendsto_add_atTop_nat 1, fun ε hε ↦ ?_⟩
  refine ⟨0, fun k _ x _ ↦ ?_⟩
  rw [pathComp_singleton_apply]
  simp [hε]

/-- **Example 5.7 (Identity non-minimality)**: When `Nontrivial X` on a metric space `X`, no
point has a dense forward orbit under `Homeomorph.refl X`. -/
theorem not_dense_orbitSet_singletonPath_refl {X : Type*} [MetricSpace X] [Nontrivial X]
    (x : X) :
    ¬ Dense (orbitSet (FunctionSystem.singleton (Homeomorph.refl X)) x
      (singletonPath (Homeomorph.refl X))) := by
  have horb : orbitSet (FunctionSystem.singleton (Homeomorph.refl X)) x
      (singletonPath (Homeomorph.refl X)) = {x} := by
    rw [orbitSet_def]; ext y; simp [eq_comm]
  rw [horb, dense_iff_closure_eq, isClosed_singleton.closure_eq]
  intro h
  obtain ⟨y, hy⟩ := exists_ne x
  have : y ∈ ({x} : Set X) := h ▸ mem_univ y
  exact hy (mem_singleton_iff.mp this)

/-- Recurrence of a point `x : X` under `𝔙`: every admissible path returns arbitrarily close to `x`
at some positive time `n ≥ 1`. -/
def IsRecurrentPoint {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (x : X) : Prop :=
  ∀ σ ∈ admissiblePaths 𝔙 x, ∀ ε > 0, ∃ n ≥ 1, dist (pathComp σ n x) x < ε

/-- Definitional unfolding of `IsRecurrentPoint`. -/
theorem isRecurrentPoint_def {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X) (x : X) :
    IsRecurrentPoint 𝔙 x =
      (∀ σ ∈ admissiblePaths 𝔙 x, ∀ ε > 0, ∃ n ≥ 1, dist (pathComp σ n x) x < ε) := rfl

/-- Unfolding equivalence for `IsRecurrentPoint`. -/
@[simp, grind =] theorem isRecurrentPoint_iff {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {x : X} :
    IsRecurrentPoint 𝔙 x ↔
      ∀ σ ∈ admissiblePaths 𝔙 x, ∀ ε > 0, ∃ n ≥ 1, dist (pathComp σ n x) x < ε := Iff.rfl

/-- **Lemma 5.8**: If `(X, 𝔙)` has the gluing orbit property and some admissible forward orbit
`pathComp σ n x` stays uniformly bounded away from a point `y` having an admissible path, then
`(X, 𝔙)` possesses a non-recurrent point. -/
theorem exists_not_isRecurrentPoint {X : Type*} [MetricSpace X] {𝔙 : FunctionSystem X}
    (hgop : HasGluingOrbitProperty 𝔙)
    (hsep : ∃ x y σ δ, σ ∈ admissiblePaths 𝔙 x ∧ (admissiblePaths 𝔙 y).Nonempty ∧
      0 < δ ∧ ∀ n : ℕ, δ < dist (pathComp σ n x) y) :
    ∃ z : X, ¬ IsRecurrentPoint 𝔙 z := by
  classical
  obtain ⟨x, y, σ, δ, hσ, ⟨σy, hσy⟩, hδ, hdist⟩ := hsep
  have hε : 0 < δ / 3 := by linarith
  obtain ⟨M, hM, hglue⟩ := hgop (δ / 3) hε
  let C : OrbitSequence 𝔙 := OrbitSequence.pair hσy hσ
  let P (t : ℕ) : Prop :=
    1 ≤ t ∧ t ≤ M ∧ ∃ (G : GapSequence M 2) (p : X × IFSPath 𝔙),
      G.gap 0 = t ∧ IsEpsTraced 𝔙 (δ / 3) C G p
  have hexP : ∃ t : ℕ, P t := by
    obtain ⟨G₀, p₀, hp₀⟩ := hglue C
    obtain ⟨h1, hM'⟩ := G₀.gap_mem 0 (by simp [C, OrbitSequence.pair])
    exact ⟨G₀.gap 0, h1, hM', G₀, p₀, rfl, hp₀⟩
  let t₀ := Nat.find hexP
  obtain ⟨ht₀_one, ht₀_le, G, ⟨z, φ⟩, hG0, htrace⟩ := Nat.find_spec hexP
  have hzy : dist z y < δ / 3 := by
    have h0 := htrace.2 0 (by simp [C, OrbitSequence.pair]) 0 (by simp [C, OrbitSequence.pair])
    simpa [C, OrbitSequence.pair] using h0
  have hφ_trace : ∀ n : ℕ, dist (pathComp φ (t₀ + n) z) (pathComp σ n x) < δ / 3 := by
    intro n
    have h1 := htrace.2 1 (by simp [C, OrbitSequence.pair]) n (by simp [C, OrbitSequence.pair])
    simpa [C, OrbitSequence.pair, orbitSeqStart, hG0] using h1
  have hno_fix : ∀ s ∈ Finset.Ico 1 t₀, pathComp φ s z ≠ z := by
    intro s hs hfix
    rw [Finset.mem_Ico] at hs
    have hs_lt : s < t₀ := hs.2
    have ht₀_M : t₀ ≤ M := ht₀_le
    have hst : s < t₀ := hs.2
    let G' : GapSequence M 2 :=
      { gap := fun _ ↦ t₀ - s
        gap_mem := fun j hj ↦ by
          have hj1 : j + 1 < 2 := Nat.cast_lt.mp hj
          have hj0 : j = 0 := by omega
          subst hj0; omega }
    have hadm' : (z, shiftPath φ s) ∈ orbitSpace 𝔙 := by
      have hz_adm : z ∈ admissibleDomain 𝔙 φ := htrace.1
      have hshift := mapsTo_admissibleDomain 𝔙 φ s hz_adm
      rwa [hfix] at hshift
    have htrace' : IsEpsTraced 𝔙 (δ / 3) C G' (z, shiftPath φ s) := by
      refine ⟨hadm', fun j hj l hl ↦ ?_⟩
      have hj2 : j < 2 := Nat.cast_lt.mp hj
      interval_cases j
      · have hl0 : l = 0 := by
          have : (l : ℕ∞) < (1 : ℕ) := hl
          have := Nat.cast_lt.mp this; omega
        subst hl0
        simpa [C, OrbitSequence.pair] using hzy
      · have hcomp : pathComp (shiftPath φ s) ((t₀ - s) + l) z = pathComp φ (t₀ + l) z := by
          calc pathComp (shiftPath φ s) ((t₀ - s) + l) z
              = pathComp (shiftPath φ s) ((t₀ - s) + l) (pathComp φ s z) := by rw [hfix]
            _ = pathComp φ (s + ((t₀ - s) + l)) z := (pathComp_add_apply φ s _ z).symm
            _ = pathComp φ (t₀ + l) z := by
              rw [← Nat.add_assoc, Nat.add_sub_cancel' hs_lt.le]
        simpa [C, OrbitSequence.pair, orbitSeqStart, G', hcomp] using hφ_trace l
    have hP' : P (t₀ - s) :=
      ⟨Nat.sub_pos_of_lt hs.2, le_trans (Nat.sub_le t₀ s) ht₀_le, G', (z, shiftPath φ s), rfl,
        htrace'⟩
    exact Nat.find_min hexP (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.find_spec hexP).1)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hs.1)) hP'
  let lam : ℝ :=
    if hne : (Finset.Ico 1 t₀).Nonempty then
      (Finset.Ico 1 t₀).inf' hne fun s ↦ dist (pathComp φ s z) z
    else 1
  have hlam_pos : 0 < lam := by
    dsimp [lam]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun s hs ↦ dist_pos.mpr (hno_fix s hs)
    · exact zero_lt_one
  refine ⟨z, fun hrec ↦ ?_⟩
  obtain ⟨n, hn1, hlt⟩ := hrec φ htrace.1 (min (δ / 3) lam) (lt_min hε hlam_pos)
  by_cases hnt₀ : t₀ ≤ n
  · set k := n - t₀
    have hnk : t₀ + k = n := by omega
    have h1 := hdist k
    have h2 := hφ_trace k
    have h3 : dist (pathComp φ n z) z < δ / 3 := lt_of_lt_of_le hlt (min_le_left _ _)
    rw [dist_comm (pathComp φ (t₀ + k) z) (pathComp σ k x), hnk] at h2
    linarith [dist_triangle (pathComp σ k x) (pathComp φ n z) y,
      dist_triangle (pathComp φ n z) z y]
  · have hmem : n ∈ Finset.Ico 1 t₀ := Finset.mem_Ico.mpr ⟨hn1, Nat.lt_of_not_ge hnt₀⟩
    have hle_lam : lam ≤ dist (pathComp φ n z) z := by
      dsimp [lam]; rw [dite_eq_left ⟨n, hmem⟩]; exact Finset.inf'_le _ hmem
    have : dist (pathComp φ n z) z < lam := lt_of_lt_of_le hlt (min_le_right _ _)
    linarith

private lemma isOpen_pathComp_source_of_isOpen {X : Type*} [TopologicalSpace X]
    {𝔙 : FunctionSystem X} (hopen : ∀ v ∈ 𝔙, IsOpen v.source) (σ : IFSPath 𝔙) (n : ℕ) :
    IsOpen (pathComp σ n).source := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih =>
    rw [pathComp_succ, partialHomeomorphTrans_source]
    exact (pathComp σ n).continuousOn.isOpen_inter_preimage ih (hopen (σ n).1 (σ n).2)

/-- **Lemma 5.9**: On a nonempty complete separable metric space `X`, if `(X, 𝔙)` has the gluing
orbit property, every map `v ∈ 𝔙` has open domain, and the set `Prod.fst '' orbitSpace 𝔙` of
admissible starting points is open and dense in `X`, then there exists `p : X` whose total
forward orbit `⋃ σ ∈ admissiblePaths 𝔙 p, orbitSet 𝔙 p σ` is dense in `X`. -/
theorem exists_dense_totalOrbit {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] {𝔙 : FunctionSystem X}
    (hgop : HasGluingOrbitProperty 𝔙) (hopen : ∀ v ∈ 𝔙, IsOpen v.source)
    (hopen_adm : IsOpen (Prod.fst '' orbitSpace 𝔙))
    (hdense_adm : Dense (Prod.fst '' orbitSpace 𝔙)) :
    ∃ p : X, Dense (⋃ σ ∈ admissiblePaths 𝔙 p, orbitSet 𝔙 p σ) := by
  let B := TopologicalSpace.countableBasis X
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis X
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis X
  have hB_ne : B.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨U, hU, _⟩ := mem_sUnion.mp (hB_basis.sUnion_eq ▸ mem_univ x₀)
    exact ⟨U, hU⟩
  obtain ⟨U, hU_range⟩ := hB_count.exists_eq_range hB_ne
  have hU_mem : ∀ k : ℕ, U k ∈ B := fun k ↦ hU_range ▸ mem_range_self k
  have hU_open : ∀ k : ℕ, IsOpen (U k) :=
    fun k ↦ TopologicalSpace.isOpen_of_mem_countableBasis (hU_mem k)
  have hU_ne : ∀ k : ℕ, (U k).Nonempty :=
    fun k ↦ TopologicalSpace.nonempty_of_mem_countableBasis (hU_mem k)
  let A (k : ℕ) : Set X :=
    {x : X | ∃ σ ∈ admissiblePaths 𝔙 x, ∃ n : ℕ, pathComp σ n x ∈ U k}
  have hA_open : ∀ k : ℕ, IsOpen (A k) := by
    intro k
    have heq : A k = ⋃ (σ : IFSPath 𝔙) (n : ℕ),
        (pathComp σ n).source ∩ (pathComp σ n) ⁻¹' (U k ∩ (Prod.fst '' orbitSpace 𝔙)) := by
      ext x
      simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_image,
        mem_orbitSpace_iff, Prod.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨σ, hσ, n, hxn⟩ ↦ ⟨σ, n, hσ n, hxn, shiftPath σ n,
        mapsTo_admissibleDomain 𝔙 σ n hσ⟩, ?_⟩
      rintro ⟨σ, n, hxsrc, hxn, τ, hτ⟩
      let σ' : IFSPath 𝔙 := fun i ↦ if i < n then σ i else τ (i - n)
      have hprefix : ∀ m ≤ n, x ∈ (pathComp σ' m).source ∧ pathComp σ' m x = pathComp σ m x := by
        intro m hm
        induction m with
        | zero => exact ⟨trivial, rfl⟩
        | succ m ih =>
          have hmn : m < n := Nat.lt_of_succ_le hm
          obtain ⟨hsrc_m, heq_m⟩ := ih hmn.le
          have hσ'm : σ' m = σ m := ite_eq_left hmn
          refine ⟨⟨hsrc_m, ?_⟩, ?_⟩
          · change pathComp σ' m x ∈ (σ' m).1.source
            rw [heq_m, hσ'm]; exact (pathComp_source_anti σ hm hxsrc).2
          · rw [pathComp_succ_apply, heq_m, hσ'm]; rfl
      refine ⟨σ', fun m ↦ ?_, n, by rw [(hprefix n le_rfl).2]; exact hxn⟩
      rcases le_or_gt m n with hmn | hnm
      · exact (hprefix m hmn).1
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hnm
        have hshift_eq : shiftPath σ' (n + 1) = shiftPath τ 1 := by
          funext i
          apply Subtype.ext
          simp only [shiftPath_apply]
          dsimp [σ']
          have hnot : ¬ (n + 1 + i < n) := by omega
          rw [ite_eq_right hnot]
          exact congrArg (fun k ↦ (τ k).1) (show n + 1 + i - n = 1 + i by omega)
        rw [show n + r + 1 = n + (r + 1) by omega, pathComp_add, partialHomeomorphTrans_source]
        refine ⟨(hprefix n le_rfl).1, ?_⟩
        change pathComp σ' n x ∈ (pathComp (shiftPath σ' n) (r + 1)).source
        rw [(hprefix n le_rfl).2]
        have hr1 : pathComp σ n x ∈ (pathComp τ (r + 1)).source := hτ (r + 1)
        rw [show r + 1 = 1 + r by omega, pathComp_add, partialHomeomorphTrans_source] at hr1
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have hσ'n : σ' n = τ 0 := by simp [σ']
          rw [pathComp_one, shiftPath_apply, Nat.add_zero, hσ'n]
          have h1 := hτ 1; rwa [pathComp_one] at h1
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hr_pos
          rw [show (0 + s + 1) + 1 = 1 + (s + 1) by omega, pathComp_add,
            partialHomeomorphTrans_source, shiftPath_add, hshift_eq]
          have h1 : pathComp σ n x ∈ (pathComp τ 1).source := hτ 1
          have hσ'n : σ' n = τ 0 := by simp [σ']
          have h1_src : pathComp σ n x ∈ (pathComp (shiftPath σ' n) 1).source := by
            rw [pathComp_one, shiftPath_apply, Nat.add_zero, hσ'n]
            rwa [pathComp_one] at h1
          have h1_eq : pathComp (shiftPath σ' n) 1 (pathComp σ n x) =
              pathComp τ 1 (pathComp σ n x) := by
            rw [pathComp_one, shiftPath_apply, Nat.add_zero, hσ'n, pathComp_one]
          refine ⟨h1_src, ?_⟩
          rw [mem_preimage, h1_eq]
          have hrem := hτ (1 + (s + 1))
          rw [pathComp_add, partialHomeomorphTrans_source] at hrem
          exact hrem.2
    rw [heq]
    refine isOpen_iUnion fun σ ↦ isOpen_iUnion fun n ↦ ?_
    exact (pathComp σ n).continuousOn.isOpen_inter_preimage
      (isOpen_pathComp_source_of_isOpen hopen σ n) ((hU_open k).inter hopen_adm)
  have hA_dense : ∀ k : ℕ, Dense (A k) := by
    intro k
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨yk, hyk_U, hyk_adm⟩ :=
      hdense_adm.inter_open_nonempty (U k) (hU_open k) (hU_ne k)
    obtain ⟨⟨yk', σk⟩, hσk_mem, rfl⟩ := hyk_adm
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (hU_open k) yk' hyk_U
    set ε := min (r / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
    obtain ⟨x', hx'_ball, hx'_adm⟩ :=
      hdense_adm.inter_open_nonempty (Metric.ball x ε) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hε_pos)
    obtain ⟨⟨x'', σ'⟩, hσ'_mem, rfl⟩ := hx'_adm
    obtain ⟨M, hM, hglue⟩ := hgop ε hε_pos
    let C : OrbitSequence 𝔙 := OrbitSequence.pair hσ'_mem hσk_mem
    obtain ⟨G, ⟨z, φ⟩, htrace⟩ := hglue C
    have hzx' : dist z x'' < ε := by
      have h0 := htrace.2 0 (by simp [C, OrbitSequence.pair]) 0 (by simp [C, OrbitSequence.pair])
      simpa [C, OrbitSequence.pair, orbitSeqStart] using h0
    have hφyk : dist (pathComp φ (G.gap 0) z) yk' < ε := by
      have h1 := htrace.2 1 (by simp [C, OrbitSequence.pair]) 0 (by simp [C, OrbitSequence.pair])
      simpa [C, OrbitSequence.pair, orbitSeqStart] using h1
    have hφ_mem : pathComp φ (G.gap 0) z ∈ U k :=
      hδ_ball (Metric.mem_ball.mpr
        (lt_trans hφyk (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))))
    have hzx_lt : dist z x < r := by
      rw [Metric.mem_ball] at hx'_ball
      have hε_r : ε ≤ r / 2 := min_le_left _ _
      linarith [dist_triangle z x'' x]
    exact ⟨z, Metric.mem_ball.mpr hzx_lt, show z ∈ A k from ⟨φ, htrace.1, G.gap 0, hφ_mem⟩⟩
  have hinter_dense : Dense (⋂ k : ℕ, A k) := dense_iInter_of_isOpen_nat hA_open hA_dense
  obtain ⟨p, hp⟩ := hinter_dense.nonempty
  refine ⟨p, (TopologicalSpace.IsTopologicalBasis.dense_iff hB_basis).mpr fun V hVB _ ↦ ?_⟩
  rw [hU_range] at hVB
  obtain ⟨k, rfl⟩ := hVB
  obtain ⟨σ, hσ, n, hpn⟩ := mem_iInter.mp hp k
  exact ⟨pathComp σ n p, hpn, Set.mem_biUnion hσ ⟨n, rfl⟩⟩

/-- **Corollary of Lemma 5.9**: When every point of a nonempty compact metric space `X` admits at
least one path (`∀ x : X, (admissiblePaths 𝔙 x).Nonempty`) and every map in `𝔙` has open domain,
the gluing orbit property implies the existence of a point with dense total forward orbit. -/
theorem exists_dense_totalOrbit_of_nonempty_admissiblePaths {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {𝔙 : FunctionSystem X}
    (hgop : HasGluingOrbitProperty 𝔙) (hopen : ∀ v ∈ 𝔙, IsOpen v.source)
    (hadm : ∀ x : X, (admissiblePaths 𝔙 x).Nonempty) :
    ∃ p : X, Dense (⋃ σ ∈ admissiblePaths 𝔙 p, orbitSet 𝔙 p σ) := by
  have huniv : Prod.fst '' orbitSpace 𝔙 = Set.univ := by
    ext x; simp only [mem_image, mem_orbitSpace_iff, Prod.exists, exists_and_right,
      exists_eq_right, mem_univ, iff_true]; exact hadm x
  exact exists_dense_totalOrbit hgop hopen (huniv ▸ isOpen_univ) (huniv ▸ dense_univ)

/-- Singleton partial homeomorphism on `unitInterval` fixing `0` with `source = {0}`. -/
def unitIntervalZeroPartialHomeomorph : PartialHomeomorph unitInterval unitInterval where
  toFun _ := 0
  invFun _ := 0
  source := {0}
  target := {0}
  map_source' _ hx := by simp
  map_target' _ hx := by simp
  left_inv' _ hx := (mem_singleton_iff.mp hx).symm
  right_inv' _ hx := (mem_singleton_iff.mp hx).symm
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

/-- Generalized function system on `unitInterval` consisting solely of
`unitIntervalZeroPartialHomeomorph`. -/
def unitIntervalSingleZeroSystem : FunctionSystem unitInterval where
  maps := {unitIntervalZeroPartialHomeomorph}
  isClosed_source := by rintro _ rfl; exact isClosed_singleton

private lemma pathComp_unitIntervalSingleZeroSystem_zero
    (σ : IFSPath unitIntervalSingleZeroSystem) (n : ℕ) : pathComp σ n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathComp_succ_apply, ih, mem_singleton_iff.mp (σ n).2]; rfl

/-- `unitIntervalSingleZeroSystem` is a generalized IFS satisfying the gluing orbit property,
because its admissible state-path space `orbitSpace` is a singleton. -/
theorem hasGluingOrbitProperty_unitIntervalSingleZeroSystem :
    HasGluingOrbitProperty unitIntervalSingleZeroSystem := by
  let v₀ := unitIntervalZeroPartialHomeomorph
  have hv₀ : v₀ ∈ unitIntervalSingleZeroSystem := mem_singleton v₀
  have hsub : ∀ {x : unitInterval} {σ : IFSPath unitIntervalSingleZeroSystem},
      σ ∈ admissiblePaths unitIntervalSingleZeroSystem x → x = 0 := by
    intro x σ hσ
    have hx1 : x ∈ (pathComp σ 1).source := hσ 1
    rw [pathComp_one, mem_singleton_iff.mp (σ 0).2] at hx1
    exact mem_singleton_iff.mp hx1
  intro ε hε
  refine ⟨1, zero_lt_one, fun C ↦ ?_⟩
  let G : GapSequence 1 C.len := ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨G, (0, constPath hv₀), fun n ↦ ?_, fun j hj l hl ↦ ?_⟩
  · induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨ih, ?_⟩
      change pathComp (constPath hv₀) n 0 ∈ (constPath hv₀ n).1.source
      rw [pathComp_unitIntervalSingleZeroSystem_zero, constPath_apply]
      exact mem_singleton 0
  · have hpt : C.pt j = 0 := hsub (C.admissible j hj)
    rw [pathComp_unitIntervalSingleZeroSystem_zero, hpt,
      pathComp_unitIntervalSingleZeroSystem_zero, dist_self]
    exact hε

/-- **Counterexample to unguarded Lemma 5.9**: With closed-domain partial maps,
`unitIntervalSingleZeroSystem` has the gluing orbit property, yet no point `p : unitInterval` has a
dense total forward orbit in `unitInterval`. -/
theorem not_exists_dense_totalOrbit_unitIntervalSingleZeroSystem :
    ¬ ∃ p : unitInterval, Dense (⋃ σ ∈ admissiblePaths unitIntervalSingleZeroSystem p,
      orbitSet unitIntervalSingleZeroSystem p σ) := by
  rintro ⟨p, hdense⟩
  have hsub : (⋃ σ ∈ admissiblePaths unitIntervalSingleZeroSystem p,
      orbitSet unitIntervalSingleZeroSystem p σ) ⊆ {0} := by
    rintro y ⟨_, ⟨σ, rfl⟩, _, ⟨hσ, rfl⟩, n, rfl⟩
    have hp0 : p = 0 := by
      have hp1 : p ∈ (pathComp σ 1).source := hσ 1
      rw [pathComp_one, mem_singleton_iff.mp (σ 0).2] at hp1
      exact mem_singleton_iff.mp hp1
    rw [hp0, mem_singleton_iff]
    exact pathComp_unitIntervalSingleZeroSystem_zero σ n
  have h1 : (1 : unitInterval) ∈ ({0} : Set unitInterval) := by
    rw [← isClosed_singleton.closure_eq]
    exact closure_mono hsub (hdense 1)
  exact zero_ne_one (mem_singleton_iff.mp h1).symm

end RigidityExampleRecurrenceAndBaire

/-! ## Section 5: Transitivity, Sharp Lemmas 5.10–5.11, and 3-Element Counterexample -/

section TransitivityAndSharpLemmas

/-- Transitive points `Tran(X, 𝔙)`: points `p` admitting some `σ ∈ admissiblePaths 𝔙 p` with
dense forward orbit `orbitSet 𝔙 p σ`. -/
def transPoints {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X) : Set X :=
  {p : X | ∃ σ ∈ admissiblePaths 𝔙 p, Dense (orbitSet 𝔙 p σ)}

/-- Definitional unfolding of `transPoints`. -/
theorem transPoints_def {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X) :
    transPoints 𝔙 = {p : X | ∃ σ ∈ admissiblePaths 𝔙 p, Dense (orbitSet 𝔙 p σ)} := rfl

/-- Membership characterization for `transPoints 𝔙`. -/
@[simp, grind =] theorem mem_transPoints_iff {X : Type*} [TopologicalSpace X]
    {𝔙 : FunctionSystem X} {p : X} :
    p ∈ transPoints 𝔙 ↔ ∃ σ ∈ admissiblePaths 𝔙 p, Dense (orbitSet 𝔙 p σ) := Iff.rfl

/-- Path-transitive points `Tran(X, 𝔙, σ)`: points `p ∈ admissibleDomain 𝔙 σ` whose forward
orbit along `σ` is dense in `X`. -/
def transPathPoints {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) : Set X :=
  {p : X | p ∈ admissibleDomain 𝔙 σ ∧ Dense (orbitSet 𝔙 p σ)}

/-- Definitional unfolding of `transPathPoints`. -/
theorem transPathPoints_def {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) :
    transPathPoints 𝔙 σ = {p : X | p ∈ admissibleDomain 𝔙 σ ∧ Dense (orbitSet 𝔙 p σ)} := rfl

/-- Membership characterization for `transPathPoints 𝔙 σ`. -/
@[simp, grind =] theorem mem_transPathPoints_iff {X : Type*} [TopologicalSpace X]
    {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {p : X} :
    p ∈ transPathPoints 𝔙 σ ↔ p ∈ admissibleDomain 𝔙 σ ∧ Dense (orbitSet 𝔙 p σ) := Iff.rfl

/-- Inclusion `transPathPoints 𝔙 σ ⊆ transPoints 𝔙`. -/
theorem transPathPoints_subset_transPoints {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    transPathPoints 𝔙 σ ⊆ transPoints 𝔙 :=
  fun _ hp ↦ ⟨σ, hp.1, hp.2⟩

/-- **Sharp Lemma 5.10 (`\label{Tec1}`)**: Along a constant path `σ = constPath hv`, if
`p ∈ transPathPoints 𝔙 (constPath hv)` satisfies
`dist (pathComp (constPath hv) n p) (pathComp (constPath hv) (n + m) p) ≤ γ` for all `n : ℕ`,
then `dist x (pathComp (constPath hv) m x) ≤ γ` for every `x ∈ admissibleDomain 𝔙 (constPath hv)`.
-/
theorem dist_pathComp_constPath_le_of_transPathPoints {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) {γ : ℝ} {p : X}
    (hp : p ∈ transPathPoints 𝔙 (constPath hv)) (m : ℕ)
    (hstep : ∀ n : ℕ,
      dist (pathComp (constPath hv) n p) (pathComp (constPath hv) (n + m) p) ≤ γ) :
    ∀ x ∈ admissibleDomain 𝔙 (constPath hv), dist x (pathComp (constPath hv) m x) ≤ γ := by
  intro x hx
  have hcl : x ∈ closure (orbitSet 𝔙 p (constPath hv)) := hp.2 x
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose n hn using fun k : ℕ ↦ mem_orbitSet_iff.mp (hu_mem k)
  have hn_lim : Tendsto (fun k ↦ pathComp (constPath hv) (n k) p) atTop (𝓝 x) := by
    simpa only [hn] using hu_lim
  have hcont : ContinuousWithinAt (pathComp (constPath hv) m)
      (admissibleDomain 𝔙 (constPath hv)) x :=
    continuousOn_pathComp_admissibleDomain 𝔙 (constPath hv) m x hx
  have hn_dom : ∀ k : ℕ, pathComp (constPath hv) (n k) p ∈ admissibleDomain 𝔙 (constPath hv) := by
    intro k
    simpa only [shiftPath_constPath] using mapsTo_admissibleDomain 𝔙 (constPath hv) (n k) hp.1
  have hm_lim : Tendsto (fun k ↦ pathComp (constPath hv) (n k + m) p) atTop
      (𝓝 (pathComp (constPath hv) m x)) := by
    have hcomp : Tendsto (fun k ↦ pathComp (constPath hv) m (pathComp (constPath hv) (n k) p))
        atTop (𝓝 (pathComp (constPath hv) m x)) :=
      hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hn_lim
        (Eventually.of_forall hn_dom))
    refine hcomp.congr fun k ↦ ?_
    rw [pathComp_add_apply, shiftPath_constPath]
  exact le_of_tendsto_of_tendsto' (hn_lim.dist hm_lim) tendsto_const_nhds fun k ↦ hstep (n k)

/-- **Sharp Lemma 5.11**: If a constant path `constPath hv` is not uniformly rigid and
`transPathPoints 𝔙 (constPath hv)` is nonempty, then there exists `γ > 0` such that for every
`p ∈ transPathPoints 𝔙 (constPath hv)` and every `m ≥ 1`, there is `n : ℕ` with
`γ < dist (pathComp (constPath hv) n p) (pathComp (constPath hv) (n + m) p)`. -/
theorem exists_dist_pathComp_constPath_gt_of_not_isUniformlyRigidPath {X : Type*}
    [PseudoMetricSpace X] {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X} (hv : v ∈ 𝔙)
    (hnrig : ¬ IsUniformlyRigidPath 𝔙 (constPath hv))
    (_htran : (transPathPoints 𝔙 (constPath hv)).Nonempty) :
    ∃ γ > 0, ∀ p ∈ transPathPoints 𝔙 (constPath hv), ∀ m ≥ 1,
      ∃ n : ℕ, γ < dist (pathComp (constPath hv) n p) (pathComp (constPath hv) (n + m) p) := by
  by_contra! h
  have hstep_seq : ∀ k : ℕ, ∃ m ≥ 1, ∀ x ∈ admissibleDomain 𝔙 (constPath hv),
      dist (pathComp (constPath hv) m x) x ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hεk : 0 < 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨p, hp, m, hm1, hle⟩ := h (1 / ((k : ℝ) + 1) ^ 2) hεk
    refine ⟨m, hm1, fun x hx ↦ ?_⟩
    rw [dist_comm]
    exact dist_pathComp_constPath_le_of_transPathPoints hv hp m hle x hx
  choose m hm_pos hm_le using hstep_seq
  refine hnrig ⟨fun k ↦ (k + 1) * m k, fun k ↦ Nat.mul_pos (Nat.succ_pos k) (hm_pos k), ?_, ?_⟩
  · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    have := hm_pos k; dsimp; nlinarith
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk x hx ↦ ?_⟩
    have hiter : ∀ r : ℕ,
        dist (pathComp (constPath hv) (r * m k) x) x ≤ (r : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hrm : pathComp (constPath hv) (r * m k) x ∈ admissibleDomain 𝔙 (constPath hv) := by
          simpa only [shiftPath_constPath] using
            mapsTo_admissibleDomain 𝔙 (constPath hv) (r * m k) hx
        calc dist (pathComp (constPath hv) ((r + 1) * m k) x) x
            = dist (pathComp (constPath hv) (m k) (pathComp (constPath hv) (r * m k) x)) x := by
              rw [Nat.succ_mul, pathComp_add_apply, shiftPath_constPath]
          _ ≤ dist (pathComp (constPath hv) (m k) (pathComp (constPath hv) (r * m k) x))
                (pathComp (constPath hv) (r * m k) x) +
              dist (pathComp (constPath hv) (r * m k) x) x := dist_triangle _ _ _
          _ ≤ 1 / ((k : ℝ) + 1) ^ 2 + (r : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) :=
              add_le_add (hm_le k _ hrm) ih
          _ = ((r + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by push_cast; ring
    have hbound : dist (pathComp (constPath hv) ((k + 1) * m k) x) x ≤ 1 / ((k : ℝ) + 1) := by
      calc dist (pathComp (constPath hv) ((k + 1) * m k) x) x
          ≤ ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := hiter (k + 1)
        _ = 1 / ((k : ℝ) + 1) := by push_cast; field_simp
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have hK_lt : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      nlinarith
    exact lt_of_le_of_lt hbound h1

/-- Discrete `0-1` metric space on `Fin 3` compatible with its discrete topology. -/
@[instance_reducible]
def fin3DiscreteMetricSpace : MetricSpace (Fin 3) :=
  MetricSpace.ofDistTopology (fun a b : Fin 3 ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by by_contra hne; rw [ite_eq_right hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)

/-- Two-permutation IFS on `Fin 3` generated by the 3-cycle `τ = (0 1 2)` and transposition
`ρ = (0 1)`. -/
def fin3TwoPermSystem : FunctionSystem (Fin 3) :=
  FunctionSystem.ofHomeomorphs
    {(finRotate 3).toHomeomorphOfDiscrete, (Equiv.swap (0 : Fin 3) 1).toHomeomorphOfDiscrete}

/-- Non-constant path `σ = (ρ, τ, τ, …)` in `fin3TwoPermSystem` starting with `ρ = (0 1)` and
continuing with `τ = (0 1 2)`. -/
def fin3TwoPermPath : IFSPath fin3TwoPermSystem := fun n ↦
  if n = 0 then
    ⟨(Equiv.swap (0 : Fin 3) 1).toHomeomorphOfDiscrete.toPartialHomeomorph,
      FunctionSystem.mem_ofHomeomorphs_iff.mpr
        ⟨(Equiv.swap (0 : Fin 3) 1).toHomeomorphOfDiscrete, by simp, rfl⟩⟩
  else
    ⟨(finRotate 3).toHomeomorphOfDiscrete.toPartialHomeomorph,
      FunctionSystem.mem_ofHomeomorphs_iff.mpr
        ⟨(finRotate 3).toHomeomorphOfDiscrete, by simp, rfl⟩⟩

private lemma pathComp_fin3TwoPermPath (n : ℕ) (x : Fin 3) :
    pathComp fin3TwoPermPath n x =
      if n = 0 then x else ((finRotate 3) ^ (n - 1)) (Equiv.swap (0 : Fin 3) 1 x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [fin3TwoPermPath]; rfl
    · have hne : n ≠ 0 := hn.ne'
      change (fin3TwoPermPath n).1 (pathComp fin3TwoPermPath n x) = _
      rw [ih, ite_eq_right hne]
      dsimp only [fin3TwoPermPath]
      rw [ite_eq_right hne, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      change (finRotate 3) ((finRotate 3 ^ (n - 1)) (Equiv.swap (0 : Fin 3) 1 x)) =
        (finRotate 3 ^ n) (Equiv.swap (0 : Fin 3) 1 x)
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hn]

/-- `0 : Fin 3` is a path-transitive point for `fin3TwoPermPath` (`0 ∈ transPathPoints`), and its
orbit under `fin3TwoPermPath` is strictly `3`-periodic. -/
theorem zero_mem_transPathPoints_fin3TwoPermPath :
    (0 : Fin 3) ∈ transPathPoints fin3TwoPermSystem fin3TwoPermPath ∧
      ∀ n : ℕ, pathComp fin3TwoPermPath (n + 3) 0 = pathComp fin3TwoPermPath n 0 := by
  have hval : ∀ n : ℕ, pathComp fin3TwoPermPath n 0 = ⟨n % 3, Nat.mod_lt n (by decide)⟩ := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      rw [pathComp_fin3TwoPermPath, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      have hswap : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left 0 1
      rw [hswap]
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
        match hrem : (m + 1) % 3, Nat.mod_lt (m + 1) (by decide : 0 < 3) with
        | 0, _ =>
          have h1 : (m + 2) % 3 = 1 := by omega
          simp [h1]
        | 1, _ =>
          have h2 : (m + 2) % 3 = 2 := by omega
          simp [h2]
        | 2, _ =>
          have h0 : (m + 2) % 3 = 0 := by omega
          simp [h0]
  refine ⟨⟨fun n ↦ ?_, ?_⟩, fun n ↦ by rw [hval, hval]; simp⟩
  · induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨ih, ?_⟩
      change pathComp fin3TwoPermPath n 0 ∈ (fin3TwoPermPath n).1.source
      dsimp only [fin3TwoPermPath]
      split_ifs <;> trivial
  have hsurj : Function.Surjective (fun n : ℕ ↦ pathComp fin3TwoPermPath n 0) := by
    intro y
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, hval 1⟩
    · exact ⟨2, hval 2⟩
  rw [orbitSet_def, hsurj.range_eq]
  exact dense_univ

/-- `fin3TwoPermPath` is not uniformly rigid, because at every `k ≥ 1` at least one point of
`Fin 3` is moved by `pathComp fin3TwoPermPath k`. -/
theorem not_isUniformlyRigidPath_fin3TwoPermPath :
    let _ : MetricSpace (Fin 3) := fin3DiscreteMetricSpace
    ¬ IsUniformlyRigidPath fin3TwoPermSystem fin3TwoPermPath := by
  let _ : MetricSpace (Fin 3) := fin3DiscreteMetricSpace
  have hdist : ∀ a b : Fin 3, dist a b = if a = b then 0 else 1 := fun _ _ ↦ rfl
  intro _ hrig
  let m := hrig.choose
  have hm_pos : ∀ k : ℕ, 1 ≤ m k := hrig.choose_spec.1
  have hlim := hrig.choose_spec.2.2
  let K := (hlim (1 / 2) (by norm_num)).choose
  have hK := (hlim (1 / 2) (by norm_num)).choose_spec
  have hmk : 1 ≤ m K := hm_pos K
  have hne_exists : ∃ x : Fin 3, pathComp fin3TwoPermPath (m K) x ≠ x := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmk)
    rw [hr]
    have hpow : ∀ s : ℕ, ((finRotate 3) ^ s) = ((finRotate 3) ^ (s % 3)) := by
      intro s
      have h3 : (finRotate 3) ^ 3 = 1 := by decide
      conv_lhs => rw [← Nat.mod_add_div s 3]
      rw [pow_add, pow_mul, h3, one_pow, mul_one]
    have hmod : r % 3 < 3 := Nat.mod_lt r (by decide)
    interval_cases hrm : r % 3
    · refine ⟨0, ?_⟩
      rw [pathComp_fin3TwoPermPath, ite_eq_right (Nat.succ_ne_zero r), Nat.succ_sub_one,
        hpow, hrm]
      decide
    · refine ⟨0, ?_⟩
      rw [pathComp_fin3TwoPermPath, ite_eq_right (Nat.succ_ne_zero r), Nat.succ_sub_one,
        hpow, hrm]
      decide
    · refine ⟨1, ?_⟩
      rw [pathComp_fin3TwoPermPath, ite_eq_right (Nat.succ_ne_zero r), Nat.succ_sub_one,
        hpow, hrm]
      decide
  obtain ⟨x, hx⟩ := hne_exists
  have hlt := hK K le_rfl x (fun n ↦ by
    induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨ih, ?_⟩
      change pathComp fin3TwoPermPath n x ∈ (fin3TwoPermPath n).1.source
      dsimp only [fin3TwoPermPath]
      split_ifs <;> trivial)
  have hdist1 : dist (pathComp fin3TwoPermPath (m K) x) x = 1 := by
    rw [hdist, ite_eq_right hx]
  linarith

/-- **Counterexample refuting non-constant Lemmas 5.10 and 5.11**: On `Fin 3`, for
`σ = fin3TwoPermPath`, `0 ∈ transPathPoints` satisfies
`dist (pathComp σ n 0) (pathComp σ (n + 3) 0) = 0` for all `n`, yet
`dist 2 (pathComp σ 3 2) = 1 > 1 / 2` (refuting Lemma 5.10) and `σ` is not uniformly rigid
(refuting Lemma 5.11). -/
theorem refute_nonconstant_lemma_5_10_5_11_fin3 :
    let _ : MetricSpace (Fin 3) := fin3DiscreteMetricSpace
    (0 : Fin 3) ∈ transPathPoints fin3TwoPermSystem fin3TwoPermPath ∧
      ¬ IsUniformlyRigidPath fin3TwoPermSystem fin3TwoPermPath ∧
      (∀ n : ℕ, dist (pathComp fin3TwoPermPath n 0) (pathComp fin3TwoPermPath (n + 3) 0) = 0) ∧
      dist (2 : Fin 3) (pathComp fin3TwoPermPath 3 2) = 1 := by
  let _ : MetricSpace (Fin 3) := fin3DiscreteMetricSpace
  refine ⟨zero_mem_transPathPoints_fin3TwoPermPath.1, not_isUniformlyRigidPath_fin3TwoPermPath,
    fun n ↦ by rw [zero_mem_transPathPoints_fin3TwoPermPath.2 n, dist_self], ?_⟩
  have h3 : pathComp fin3TwoPermPath 3 2 = 1 := by
    rw [pathComp_fin3TwoPermPath, ite_eq_right (by decide)]
    decide
  rw [h3]
  exact ite_eq_right (by decide)

end TransitivityAndSharpLemmas

end Papers.arxiv_2604_11980
